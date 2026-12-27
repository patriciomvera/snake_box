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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131407411994831) (lf 286725) (lf 286725)) (node (lf 2751766563) (lf 1785991) (lf 2751766563) (lf 2751766563)) (lf 106115557187757) (lf 66526963769369)) (node (node (lf 647185) (lf 1153060608667254972) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 14631108648) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 140202833862863)) (node (node (lf 100615582834835) (lf 3162395) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 17047437438) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 10805813397) (lf 3211631) (lf 10805813397) (lf 10805813397)) (lf 8120639543) (lf 12396576851988690042896) (lf 15638012073))) (node (node (node (lf 873787397950718084) (lf 16040730801) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 10201735192) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 9150593986187843141784)) (node (node (lf 927837191354318982) (lf 141304359002337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 128655075131446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026932878448541828) (lf 53332690051161)) (node (node (lf 3246879176145877778452) (lf 3162411) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12953460911) (lf 136355146301546) (lf 12953460911) (lf 12953460911)) (lf 129207314800843) (lf 61029942616103)) (node (node (lf 10805829787) (lf 10201636888) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 5973368853) (lf 130857723322538))) (node (node (node (lf 1237127) (lf 811091) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 15033573472) (lf 127005338443943) (lf 127005338443943)) (lf 2398355985748246003744) (lf 68725987057693)) (node (node (lf 5570224147) (lf 17248821441) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 117660629778496) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 141302345490593)) (node (node (lf 7969822186296669536392) (lf 3309887) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094058533) (lf 14832738507) (lf 127558852591782)) (node (node (lf 87046200935750735069642768) (lf 15033475168) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1116998273120665752) (lf 396364601467912214) (lf 16980484331))) (node (node (node (lf 368669) (lf 1153058409375531192) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 105563317338136) (lf 57727649128485) (lf 57727649128485)) (lf 9445602263833815416992) (lf 69825498701911)) (node (node (lf 86321931657363) (lf 3178765) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 138551887888456) (lf 15906250925) (lf 15906250925)) (lf 44535120437257) (lf 6913040483)) (node (node (lf 120409073868947) (lf 3342673) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 7449731143) (lf 15638257893)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 4362575931) (lf 8120901719) (lf 61030076833839)))) (node (node (node (node (lf 286739) (lf 140203773452495) (lf 286739) (lf 286739)) (node (lf 3020234789) (lf 15301927012) (lf 3020234789) (lf 3020234789)) (lf 139100906021021) (lf 123709622509721)) (node (node (lf 647199) (lf 8523726910) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 128654135607336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5167980613) (lf 122610245099679)) (node (node (lf 118209782161559) (lf 3178785) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 486444291670442020)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (lf 31339772715033) (lf 14027448521) (lf 61030211084387))) (node (node (node (lf 303109) (lf 17248919729) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 12215001142) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 121510733373595)) (node (node (lf 401425) (lf 141304358969537) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 105565599039546) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 436900847076180048)) (node (node (lf 101715631349911) (lf 3309867) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953460905) (lf 139654620758136) (lf 12953460905) (lf 12953460905)) (lf 1679437) (lf 495453140528414790)) (node (node (lf 14966579355) (lf 12214902838) (lf 14966579355) (lf 14966579355)) (lf 136902151184567) (lf 5973254165) (lf 1941613))) (node (node (node (lf 40134926082057) (lf 2072825) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 15436226662) (lf 127005875298467) (lf 127005875298467)) (lf 292766964886405152) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 126456722931776) (lf 4094042157) (lf 4094042157)) (lf 118211393151171) (lf 141302345474257)) (node (node (lf 32437539397651) (lf 3342661) (lf 32437539397651) (lf 32437539397651)) (lf 4094107669) (lf 15906513101) (lf 66527500755045)) (node (node (lf 123705863954589) (lf 15436128358) (lf 123705863954589) (lf 123705863954589)) (lf 279256166205636650) (lf 122610110881943) (lf 130307900350637))) (node (node (node (lf 1286289) (lf 8389492796) (lf 1286289) (lf 1286289)) (node (lf 3837174991453258285064) (lf 123155503644696) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5570601027) (lf 69825364418639)) (node (node (lf 30238247673875) (lf 3293453) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 125358687682646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 3837319128084159954952) (lf 7181492323)) (node (node (lf 4093878299) (lf 3277151) (lf 4093878299) (lf 4093878299)) (lf 279253966913847318) (lf 14966989007) (lf 15638257865)) (node (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 4094124061) (lf 53332287348761) (lf 69826438291503)))) (node (node (node (node (lf 1335429) (lf 17248936173) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 15704580202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135012671898730668) (lf 136904298930377)) (node (node (lf 1433745) (lf 140754603065566) (lf 1433745) (lf 1433745)) (node (lf 25841543503907) (lf 102266795671606) (lf 25841543503907) (lf 25841543503907)) (lf 97926681079912863791333380) (lf 140202699579551)) (node (node (lf 6715326495144419672198) (lf 3293473) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 128658162139236) (lf 35737416622121) (lf 35737416622121)) (lf 113813212455107) (lf 15638241445)) (node (node (lf 4228128799) (lf 1105925) (lf 4228128799) (lf 4228128799)) (lf 4362543129) (lf 15101206733) (lf 495455339820105802))) (node (node (node (lf 1351813) (lf 15638077617) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 12886089792) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 122060556427418)) (node (node (lf 1450129) (lf 17249050873) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 123157785346106) (lf 129204361715875) (lf 129204361715875)) (lf 47834057990211) (lf 436899747296051232)) (node (node (lf 119309428007063) (lf 3227961) (lf 119309428007063) (lf 119309428007063)) (lf 417827) (lf 5436448837) (lf 495452590436827174)) (node (node (lf 35736342749209) (lf 12885991488) (lf 35736342749209) (lf 35736342749209)) (lf 106115288604825) (lf 48384015106068) (lf 68726792478797))) (node (node (node (lf 110512261243017) (lf 2039929) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 16644186232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115557105825) (lf 139103053766813)) (node (node (lf 1677893651) (lf 3260675) (lf 1677893651) (lf 1677893651)) (node (lf 7315365933) (lf 139650862661696) (lf 7315365933) (lf 7315365933)) (lf 7896134315035445444742) (lf 123709622460577)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (lf 30789681315860) (lf 8707854109071898132676) (lf 66527500754985)) (node (node (lf 106113677893785) (lf 16644087928) (lf 106113677893785) (lf 106113677893785)) (lf 279255615845777434) (lf 999917878962077846) (lf 15906676941))) (node (node (node (lf 1417349) (lf 17249050861) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 136349643374616) (lf 101716168335525) (lf 101716168335525)) (lf 6644359235) (lf 12913288357382309134366)) (node (node (lf 47832447000599) (lf 3244303) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 138552827412566) (lf 7449485359) (lf 7449485359)) (lf 110514274869385) (lf 7181459491)) (node (node (lf 6241394717) (lf 3309923) (lf 6241394717) (lf 6241394717)) (lf 12349530262) (lf 16040714443) (lf 128108608430249)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 4362575917) (lf 6510288969) (lf 16040943823)))) (node (node (node (node (lf 1597575) (lf 16040927441) (lf 1597575) (lf 1597575)) (node (lf 774711505958748292) (lf 16912539772) (lf 774711505958748292) (lf 774711505958748292)) (lf 35738356244535) (lf 1117015867454570696)) (node (node (lf 1695879) (lf 140754603065566) (lf 1695879) (lf 1695879)) (node (lf 58827026554915) (lf 14631223350) (lf 58827026554915) (lf 58827026554915)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 18143619768341) (lf 3162407) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 128658296356966) (lf 106114751783085) (lf 106114751783085)) (lf 129206375243971) (lf 15369543845)) (node (node (lf 6375596059) (lf 1187845) (lf 6375596059) (lf 6375596059)) (lf 8120639513) (lf 680003) (lf 495454789460115498))) (node (node (node (lf 188423) (lf 1071986469257216176) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 96114251527134608856825886) (lf 6510321741)) (node (node (lf 1812111379) (lf 141304224555201) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 136351925076026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217785703672605851654) (lf 123710025212065)) (node (node (lf 119309428072601) (lf 3309885) (lf 119309428072601) (lf 119309428072601)) (lf 3691405331) (lf 7315497029) (lf 131407143297191)) (node (node (lf 53328528777241) (lf 14362386518) (lf 53328528777241) (lf 53328528777241)) (lf 864792845495894168) (lf 47834326425623) (lf 13429720636300764741676))) (node (node (node (lf 237585) (lf 16712016089) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 17046839422) (lf 22542605918217) (lf 22542605918217)) (lf 1153027620096901296) (lf 1135028616763637916)) (node (node (lf 1946361877) (lf 3350935) (lf 1946361877) (lf 1946361877)) (node (lf 12684992683) (lf 125357748158536) (lf 12684992683) (lf 12684992683)) (lf 8486466157489704943750) (lf 9445746397716005191840)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (lf 34638441930775) (lf 7449747535) (lf 57731139051561)) (node (node (lf 7084274890716363292816) (lf 17046741118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103366643761306) (lf 122060220711062) (lf 9298226494919463764140))) (node (node (node (lf 1679533) (lf 141304224522429) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 102265856147496) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 84023517438318590189256710) (lf 3162391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 15436824678) (lf 4228243495) (lf 4228243495)) (lf 128107668906181) (lf 59930162520133)) (node (node (lf 10805813403) (lf 3195245) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 11476983971) (lf 13422878792) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 5973286937) (lf 16040911023))))) (node (node (node (node (node (lf 548869) (lf 131407411994799) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 15033171975) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 66526426767385)) (node (node (lf 385031) (lf 2089087) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5167947843) (lf 140202833862815)) (node (node (lf 118207768879251) (lf 3195163) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 486445941139456068)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (lf 35737953558569) (lf 12396644407632502292496) (lf 136904835670185))) (node (node (node (lf 1089541) (lf 17248919785) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 11274616849) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 1117015867454455960)) (node (node (lf 1187857) (lf 141304359002305) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 136351656640566) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1026932878649892996) (lf 53332690051153)) (node (node (lf 3246879172297385738248) (lf 3195179) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 106114751766697) (lf 138554169589866) (lf 106114751766697) (lf 106114751766697)) (lf 129207314768067) (lf 61029808365639)) (node (node (lf 10805829783) (lf 11274616837) (lf 10805829783) (lf 10805829783)) (lf 94300641436780481776779288) (lf 6241804357) (lf 1071986469458493610))) (node (node (node (lf 1368199) (lf 811059) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 15301640209) (lf 127005875314855) (lf 127005875314855)) (lf 292768064666533936) (lf 8389369933)) (node (node (lf 5570256915) (lf 9482770506747171569856) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 14631305280) (lf 4094009387) (lf 4094009387)) (lf 118211393167559) (lf 123709890961617)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094058517) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 87046201075363972919820304) (lf 15301640197) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1531963) (lf 423386749323493398) (lf 15906726093))) (node (node (node (lf 630813) (lf 2072701) (lf 630813) (lf 630813)) (node (lf 2066251531580122365960) (lf 109961363914776) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1597507) (lf 53332690001951)) (node (node (lf 85771907383428) (lf 3195149) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992677) (lf 139651399532616) (lf 12684992677) (lf 12684992677)) (lf 3837319128084159971396) (lf 7181475939)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945638) (lf 7449862223) (lf 128108608659657)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 5973401625) (lf 69826438324303)))) (node (node (node (node (lf 548899) (lf 140203773452463) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 15435874311) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472877) (lf 136903762043081)) (node (node (lf 647215) (lf 8523595838) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 136350717116456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 118208171532435) (lf 3211553) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 138553498501216) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 486445941139210276)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (lf 66524279136297) (lf 15101206735) (lf 61030211084331))) (node (node (node (lf 565253) (lf 15906513073) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 122610245001371)) (node (node (lf 663569) (lf 17249067233) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 109963645616186) (lf 129204227498147) (lf 129204227498147)) (lf 47834058006599) (lf 436900847076180000)) (node (node (lf 119307817394327) (lf 3178801) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 139654889193596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5167996997) (lf 495453140528414758)) (node (node (lf 14966579351) (lf 12482723845) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 6241689621) (lf 68726792478821))) (node (node (node (lf 79790579942186610048679940) (lf 2040037) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 15704342545) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171377) (lf 139103322218715)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 128655746220096) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 123709890896033)) (node (node (lf 1270031589472165906) (lf 3162439) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 4093943829) (lf 14832738501) (lf 57731273498697)) (node (node (lf 106113677910169) (lf 15704342533) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205636634) (lf 119311441649815) (lf 139104127639757))) (node (node (node (lf 1417361) (lf 8389361724) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325256) (lf 125354526933016) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6644342851) (lf 69825364418591)) (node (node (lf 47830433718291) (lf 3326221) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (lf 114912455614661) (lf 6913024067)) (node (node (lf 6241361947) (lf 3293535) (lf 6241361947) (lf 6241361947)) (lf 279253416822489110) (lf 16040730831) (lf 15638257833)) (node (node (lf 2886000675) (lf 12214255623) (lf 2886000675) (lf 2886000675)) (lf 8389107771) (lf 66526426882121) (lf 13503516619794991923246)))) (node (node (node (node (lf 1597573) (lf 16040960209) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 16643981319) (lf 95119098552483) (lf 95119098552483)) (lf 1135012671898730652) (lf 123709622395033)) (node (node (lf 1695889) (lf 17181958382) (lf 1695889) (lf 1695889)) (node (lf 58827026571307) (lf 105565330604086) (lf 58827026571307) (lf 58827026571307)) (lf 112713432342723) (lf 9371954918371161194702)) (node (node (lf 7895918115861830975622) (lf 3195173) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 136354743648356) (lf 35737416605737) (lf 35737416605737)) (lf 120410416455883) (lf 15906676933)) (node (node (lf 6375612447) (lf 1089543) (lf 6375612447) (lf 6375612447)) (lf 8120705081) (lf 15101206729) (lf 495455339820105770))) (node (node (node (lf 1613957) (lf 17248690353) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 13422362641) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 120960977551514)) (node (node (lf 1712273) (lf 141304224751809) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 123710025212121)) (node (node (lf 101715094446217) (lf 3277113) (lf 101715094446217) (lf 101715094446217)) (lf 417811) (lf 6241787981) (lf 131407277777095)) (node (node (lf 53328528793625) (lf 13422362629) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184553) (lf 50583441014804) (lf 68726792478765))) (node (node (node (lf 6198790635083801870468) (lf 17249018089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 16912449553) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728433) (lf 139103322218701)) (node (node (lf 1677893651) (lf 3285391) (lf 1677893651) (lf 1677893651)) (node (lf 3984766962290204688420) (lf 117661166649416) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 8486430125394151096454) (lf 141302345441441)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (lf 32988704571412) (lf 1695823) (lf 57731273269289)) (node (node (lf 123705863938201) (lf 16912449541) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 122060287959190) (lf 15906676909))) (node (node (node (lf 1679493) (lf 17249050845) (lf 1679493) (lf 1679493)) (node (lf 101716705222823) (lf 138548666662936) (lf 101716705222823) (lf 101716705222823)) (lf 3615931174303144902723) (lf 123710025195735)) (node (node (lf 47832446984211) (lf 3260687) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 139652339056726) (lf 3154468903) (lf 3154468903)) (lf 119311039013063) (lf 106993846205060452603936802)) (node (node (lf 4093878293) (lf 3260777) (lf 4093878293) (lf 4093878293)) (lf 101167352037526) (lf 14966972615) (lf 16712016101)) (node (node (lf 3615787041520735256611) (lf 12885426183) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4362575901) (lf 8120967257) (lf 16040943791)))) (node (node (node (node (lf 1335443) (lf 16040927409) (lf 1335443) (lf 1335443)) (node (lf 1026913085091496068) (lf 17046683655) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 35738356244511) (lf 1008925627905540248)) (node (node (lf 1433759) (lf 17114710238) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (lf 918844288368394372) (lf 9371954918370892693662)) (node (node (lf 18143619768329) (lf 3211559) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 4228112407) (lf 1089553) (lf 4228112407) (lf 4228112407)) (lf 35737953443865) (lf 679955) (lf 130307900137643))) (node (node (node (lf 319495) (lf 1153052362329948336) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 1785873) (lf 100616656707747) (lf 100616656707747)) (lf 1581121) (lf 8389402717)) (node (node (lf 5570207763) (lf 17249018081) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 138550948364346) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217821735768159698950) (lf 141302345490649)) (node (node (lf 6789122479188201341064) (lf 3162431) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 7315628109) (lf 130857454854342)) (node (node (lf 53330676293661) (lf 1785861) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120780456) (lf 52232641372183) (lf 13429788191944845393964))) (node (node (node (lf 368657) (lf 16712016057) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 92369177608216) (lf 26940786663433) (lf 26940786663433)) (lf 1153027620096901280) (lf 1135030266232406172)) (node (node (lf 1946361877) (lf 3178761) (lf 1946361877) (lf 1946361877)) (node (lf 15906218155) (lf 126457259802696) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 9445746397716005126304)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (lf 34638307680295) (lf 6375989323) (lf 66527500509225)) (node (node (lf 8264866511433774596240) (lf 139271) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103366643761306) (lf 1777753) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 16980484317) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 105564391079976) (lf 101716705222821) (lf 101716705222821)) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 84023517546408279848181766) (lf 3211543) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7449468967) (lf 15705260138) (lf 7449468967) (lf 7449468967)) (lf 128106595131529) (lf 59930162520101)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 1712209) (lf 128108474212521)) (node (node (lf 93469629776035) (lf 14362001415) (lf 93469629776035) (lf 93469629776035)) (lf 8389107757) (lf 8120901657) (lf 17114718415))))) (node (node (node (node (node (lf 155655) (lf 140203773485263) (lf 155655) (lf 155655)) (node (lf 3020202019) (lf 15033491552) (lf 3020202019) (lf 3020202019)) (lf 139101174472891) (lf 123709622509769)) (node (node (lf 647175) (lf 69826438225983) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505150531) (lf 122610245099727)) (node (node (lf 100615985504407) (lf 3244315) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 126458870415456) (lf 16040468655) (lf 16040468655)) (lf 8560262138234951729288) (lf 486445941139456036)) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (lf 35737953558553) (lf 114912858317001) (lf 9150634525732254580904))) (node (node (node (lf 73733) (lf 15906709713) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 11275477032) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956079) (lf 122610379350219)) (node (node (lf 139273) (lf 17249067257) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 138550679928886) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 53332690051105)) (node (node (lf 3246879176145877778440) (lf 3244331) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 11879686313) (lf 139653681234026) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 61029808365607)) (node (node (lf 14966595743) (lf 11275378728) (lf 14966595743) (lf 14966595743)) (lf 106115288719529) (lf 6241804309) (lf 129758144315562))) (node (node (node (lf 1630343) (lf 679987) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 15302008932) (lf 100617059360931) (lf 100617059360931)) (lf 292768064666533920) (lf 8389369885)) (node (node (lf 3025491222364862709779) (lf 3162371) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234859) (lf 123158187999296) (lf 7315234859) (lf 7315234859)) (lf 127007486189767) (lf 141302345474265)) (node (node (lf 7969822190145161560200) (lf 3178821) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3422855189) (lf 14027432133) (lf 130857387475110)) (node (node (lf 88521357631641) (lf 15301910628) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399019) (lf 423386199232135190) (lf 15906726061))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 3837174995301750325284) (lf 117657945423896) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4765294659) (lf 69825498701903)) (node (node (lf 85772108734596) (lf 3244301) (lf 85772108734596) (lf 85772108734596)) (node (lf 15906218149) (lf 14631485526) (lf 15906218149) (lf 15906218149)) (lf 3837319124235667931144) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 3162463) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945622) (lf 14027448523) (lf 128108608659625)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 53332287348809) (lf 69826438324271)))) (node (node (node (node (lf 9518817198302440767492) (lf 9372022478413690945710) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6778331173) (lf 15436144742) (lf 6778331173) (lf 6778331173)) (lf 139101174472861) (lf 119311441666201)) (node (node (lf 9961593105864873607174) (lf 69826371108926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 138549740404776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6778593349) (lf 140202699612319)) (node (node (lf 118209782145171) (lf 3244321) (lf 118209782145171) (lf 118209782145171)) (node (lf 1071953480082866342) (lf 139653010145376) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1486230763086635074) (lf 15906709733)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 66524279136281) (lf 123709085556937) (lf 59930565173291))) (node (node (node (lf 1122437) (lf 17248886993) (lf 1122437) (lf 1122437)) (node (lf 30239724199971) (lf 12483436602) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705591) (lf 122060556427466)) (node (node (lf 1187977) (lf 17249067201) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 117660227125306) (lf 129205167038635) (lf 129205167038635)) (lf 56630151028807) (lf 436900847076114464)) (node (node (lf 101715094462601) (lf 3211569) (lf 101715094462601) (lf 101715094462601)) (lf 450611) (lf 6241755211) (lf 468430992672604198)) (node (node (lf 999887088878043286) (lf 12483338298) (lf 999887088878043286) (lf 999887088878043286)) (lf 136901614297257) (lf 50583441129540) (lf 59930565189709))) (node (node (node (lf 79791760533807327459983364) (lf 2072805) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 15704662122) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 123709890977949)) (node (node (lf 84672462880915) (lf 3227907) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 136352327729216) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 141302345474209)) (node (node (lf 1270046982769180699) (lf 3211591) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 32989107339300) (lf 15906480325) (lf 57731273498665)) (node (node (lf 123705863954585) (lf 15704563818) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205571098) (lf 122609976533143) (lf 139104127639725))) (node (node (node (lf 1679505) (lf 68726725247036) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750308872) (lf 126454038577176) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5033746499) (lf 12913153249393488019486)) (node (node (lf 30238650343447) (lf 3162383) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 128657222615126) (lf 3288719399) (lf 3288719399)) (lf 119310502125765) (lf 6913024035)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 13893198023) (lf 136904835915977)) (node (node (lf 3422871587) (lf 12214919222) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 48934106505241) (lf 16040943847)))) (node (node (node (node (lf 1204359) (lf 16040960177) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 136904298930329)) (node (node (lf 1302663) (lf 17181958366) (lf 1302663) (lf 1302663)) (node (lf 58826892337187) (lf 109963377180726) (lf 58826892337187) (lf 58826892337187)) (lf 125907571876035) (lf 8265145767599913156766)) (node (node (lf 7896026205551422750854) (lf 3227941) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11215841098488869093392) (lf 138553766936676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509478091) (lf 15906676901)) (node (node (lf 2080595991) (lf 1106053) (lf 2080595991) (lf 2080595991)) (lf 3825541145) (lf 8265082710607389065360) (lf 495455339819909162))) (node (node (node (lf 1105927) (lf 1153052362330144976) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 13422960712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 122060489179290)) (node (node (lf 1204243) (lf 17249050849) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 126456320278586) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 123710025212113)) (node (node (lf 119309428007061) (lf 3178813) (lf 119309428007061) (lf 119309428007061)) (lf 3959873587) (lf 7315529805) (lf 131407277777063)) (node (node (lf 53330676293663) (lf 13422862408) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184537) (lf 1761367) (lf 68726792429645))) (node (node (node (lf 7379382255801213173892) (lf 17249018073) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 16912621692) (lf 1384489) (lf 1384489)) (lf 141300197695665) (lf 139103322218653)) (node (node (lf 1946329107) (lf 3293443) (lf 1946329107) (lf 1946329107)) (node (lf 11879686315) (lf 14631370824) (lf 11879686315) (lf 11879686315)) (lf 8486466154191170060422) (lf 9445746397716005191888)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (lf 32989107224596) (lf 5436465223) (lf 66527500738633)) (node (node (lf 123708011454621) (lf 16912523388) (lf 123708011454621) (lf 123708011454621)) (lf 12617998506) (lf 118761685827734) (lf 16980484301))) (node (node (node (lf 1417373) (lf 17249050813) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 139648178307096) (lf 97318121824393) (lf 97318121824393)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 47832447049751) (lf 3293455) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 15034171488) (lf 4228243499) (lf 4228243499)) (lf 128107668906183) (lf 1876069)) (node (node (lf 6241361941) (lf 3342697) (lf 6241361941) (lf 6241361941)) (lf 101167352037526) (lf 16040714439) (lf 15638241481)) (node (node (lf 11208532131) (lf 12886007872) (lf 11208532131) (lf 11208532131)) (lf 8389140541) (lf 6510288921) (lf 17114718439)))) (node (node (node (node (lf 1597587) (lf 17248936145) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 17046757502) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823350956091) (lf 1117015867454570648)) (node (node (lf 1695903) (lf 141304359002361) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 125356540198966) (lf 58827831861283) (lf 58827831861283)) (lf 8412634141899923931268) (lf 9371950412022486253726)) (node (node (lf 48930482233367) (lf 3227943) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783081) (lf 138553901154406) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 1892455)) (node (node (lf 6375596055) (lf 1187973) (lf 6375596055) (lf 6375596055)) (lf 66524816023593) (lf 5839151171) (lf 131407411765419))) (node (node (node (lf 581639) (lf 1153052362061512880) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 1786001) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 6510321693)) (node (node (lf 1812127763) (lf 17249018049) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 7969714099905612644488) (lf 3244351) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 14027432139) (lf 130857454854310)) (node (node (lf 53330676293657) (lf 1785989) (lf 53330676293657) (lf 53330676293657)) (lf 1116998273120780440) (lf 423386749323591750) (lf 13429788191944442740780))) (node (node (node (lf 630801) (lf 16711884985) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (lf 1153027620096835744) (lf 1826911)) (node (node (lf 204821) (lf 3211529) (lf 204821) (lf 204821)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 57729796874311) (lf 9445746397715736690848)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680279) (lf 7449731147) (lf 13282196222757367775272)) (node (node (lf 8265006124671624773776) (lf 1187847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12550750362) (lf 6510288983) (lf 69826438324327))) (node (node (node (lf 253969) (lf 16980484285) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 109962437656616) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 140202833862871)) (node (node (lf 84023517546408279781031942) (lf 3227927) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 16644784248) (lf 7449600047) (lf 7449600047)) (lf 128107668971721) (lf 55531981545509)) (node (node (lf 12684861595) (lf 3342701) (lf 12684861595) (lf 12684861595)) (lf 3825655849) (lf 53331750412361) (lf 16712016073)) (node (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 8389107741) (lf 66526963769417) (lf 17114718383))))) (node (node (node (node (node (lf 286727) (lf 140203773485231) (lf 286727) (lf 286727)) (node (lf 6778298403) (lf 15301640199) (lf 6778298403) (lf 6778298403)) (lf 139100906021037) (lf 136904298930391)) (node (node (lf 385055) (lf 8523726942) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6778560579) (lf 140202699612375)) (node (node (lf 118208171548823) (lf 3277083) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 128657893703776) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769480) (lf 468429893160960036)) (node (node (lf 12684861589) (lf 3342703) (lf 12684861589) (lf 12684861589)) (lf 66524816023607) (lf 123709085573321) (lf 1925227))) (node (node (node (lf 172037) (lf 15906709681) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956063) (lf 122610379350171)) (node (node (lf 270353) (lf 141304358969569) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 139650191573046) (lf 129204361732267) (lf 129204361732267)) (lf 47833655337027) (lf 53332689952801)) (node (node (lf 3246879176145877762056) (lf 3260715) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 12953460909) (lf 138555109113976) (lf 12953460909) (lf 12953460909)) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 10671579287) (lf 12214255621) (lf 10671579287) (lf 10671579287)) (lf 106115288719513) (lf 5570600981) (lf 130857655943338))) (node (node (node (lf 1122313) (lf 6577340466) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 15435874321) (lf 127005338427555) (lf 127005338427555)) (lf 292768064398032928) (lf 12839492374438441746460)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 125357211287616) (lf 3288703013) (lf 3288703013)) (lf 127008023060679) (lf 123709890961569)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (lf 4094107685) (lf 14832771277) (lf 1908841)) (node (node (lf 106113677910173) (lf 15435874309) (lf 106113677910173) (lf 106113677910173)) (lf 34638576115755) (lf 122610110881991) (lf 130307900350669))) (node (node (node (lf 9887797121271134814212) (lf 8389492828) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837138962656239321096) (lf 14630977560) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 123159664394326) (lf 15906349229) (lf 15906349229)) (lf 3837319128084159971336) (lf 6778806307)) (node (node (lf 1286173) (lf 3211615) (lf 1286173) (lf 1286173)) (lf 252231819058266134) (lf 14027448519) (lf 16712016103)) (node (node (lf 3422855203) (lf 11274616839) (lf 3422855203) (lf 3422855203)) (lf 4094124077) (lf 66526963769431) (lf 69826438291535)))) (node (node (node (node (lf 1204357) (lf 16040960233) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 15704342535) (lf 6778363941) (lf 6778363941)) (lf 864795044787617948) (lf 136903762043033)) (node (node (lf 1302673) (lf 69826371108926) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 6778626117) (lf 140202699579599)) (node (node (lf 118209782210711) (lf 3277089) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 1486246156383649867) (lf 15638241477)) (node (node (lf 2214846487) (lf 57349) (lf 2214846487) (lf 2214846487)) (lf 4362543145) (lf 14027432137) (lf 61030076801067))) (node (node (node (lf 1220741) (lf 17248886961) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 12885426193) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 999920078253801626)) (node (node (lf 1319057) (lf 141304358772929) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 14631256122) (lf 102816082649251) (lf 102816082649251)) (lf 56630687899719) (lf 436900846807679008)) (node (node (lf 119307280507017) (lf 3309873) (lf 119307280507017) (lf 119307280507017)) (lf 483379) (lf 7315497035) (lf 495453140528185382)) (node (node (lf 1318945) (lf 12885426181) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 50583441129492) (lf 59930565189677))) (node (node (node (lf 79791760605864921497911300) (lf 16913465572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 16643981329) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728441) (lf 139103053766861)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 138551351017536) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 141302345441489)) (node (node (lf 87421711769747) (lf 3227975) (lf 87421711769747) (lf 87421711769747)) (lf 32989107339284) (lf 15906611405) (lf 66527500755017)) (node (node (lf 123708011454623) (lf 16643981317) (lf 123708011454623) (lf 123708011454623)) (lf 270248416591036442) (lf 122060287959238) (lf 16980484325))) (node (node (node (lf 1286277) (lf 68726725247036) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 128653061865496) (lf 97318121824421) (lf 97318121824421)) (lf 5570617411) (lf 12913288357932668928030)) (node (node (lf 47830836387863) (lf 3211535) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 7181459523)) (node (node (lf 4093911069) (lf 3342687) (lf 4093911069) (lf 4093911069)) (lf 12349530278) (lf 14966972619) (lf 136904835915945)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 66526426882073) (lf 17114718443)))) (node (node (node (node (lf 1335431) (lf 17248936169) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (lf 1135012671898615964) (lf 136903761928345)) (node (node (lf 1433735) (lf 140754603065566) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 117659958689846) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 9371954918371161194654)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681342992) (lf 139653278580836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 4228112411) (lf 139269) (lf 4228112411) (lf 4228112411)) (lf 8120639529) (lf 712787) (lf 486447590205374506))) (node (node (node (lf 73735) (lf 1153052362330144944) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 14362001425) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96111964126363120197550110) (lf 1810525)) (node (node (lf 1543675923) (lf 17249050817) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 141302345490653)) (node (node (lf 101715631349897) (lf 3277117) (lf 101715631349897) (lf 101715631349897)) (lf 3691405347) (lf 6241755205) (lf 128108608413863)) (node (node (lf 35736342732825) (lf 14362001413) (lf 35736342732825) (lf 35736342732825)) (lf 136901614182553) (lf 52232641470535) (lf 68726792429613))) (node (node (node (lf 7379454313395251101828) (lf 17249018041) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 17046683665) (lf 26940786663461) (lf 26940786663461)) (lf 869298094524989600) (lf 1008927827197264028)) (node (node (lf 172051) (lf 3326211) (lf 172051) (lf 172051)) (node (lf 11611234469) (lf 123158724870216) (lf 11611234469) (lf 11611234469)) (lf 8486466157489772093574) (lf 8302034753247350751392)) (node (node (lf 120407060603027) (lf 3244363) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 6376005711) (lf 66527500738601)) (node (node (lf 123708011454617) (lf 17046683653) (lf 123708011454617) (lf 123708011454617)) (lf 12617998490) (lf 999917878962077846) (lf 16980484269))) (node (node (node (lf 1679517) (lf 141304224653533) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 100066832859176) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 140202833862875)) (node (node (lf 84022336846697872777953286) (lf 3326223) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 15302606948) (lf 7449468971) (lf 7449468971)) (lf 128107132035269) (lf 57731139264549)) (node (node (lf 6241624093) (lf 3178861) (lf 6241624093) (lf 6241624093)) (lf 12282282134) (lf 16040845519) (lf 15638241449)) (node (node (lf 11476967587) (lf 13422362631) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 8120901705) (lf 16040911055)))) (node (node (node (node (lf 1597603) (lf 17248936113) (lf 1597603) (lf 1597603)) (node (lf 1026915284316102788) (lf 10200743953) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356211759) (lf 1117012018962432152)) (node (node (lf 1695919) (lf 17249067261) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 126456051843126) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026930679425286276) (lf 1843297)) (node (node (lf 18143619751945) (lf 3309863) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702697) (lf 139653412798566) (lf 11879702697) (lf 11879702697)) (lf 129206509461699) (lf 57731273482279)) (node (node (lf 6375858207) (lf 10200743941) (lf 6375858207) (lf 6375858207)) (lf 66524816023577) (lf 5839151123) (lf 130857723322570))) (node (node (node (lf 1122439) (lf 1153051262549885104) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 15033171985) (lf 100617059377319) (lf 100617059377319)) (lf 35738356162593) (lf 68725987057741)) (node (node (lf 3422740499) (lf 141303956119745) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 109964048269376) (lf 3288703019) (lf 3288703019)) (lf 118210990497987) (lf 123710025113761)) (node (node (lf 7969822190145161576596) (lf 3277119) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825623061) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 87045020344130017658339344) (lf 15033171973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1116994424628641944) (lf 423386749323591702) (lf 15906726117))) (node (node (node (lf 630789) (lf 141303956185305) (lf 630789) (lf 630789)) (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (lf 1153027619828400288) (lf 53332690001999)) (node (node (lf 237589) (lf 3227913) (lf 237589) (lf 237589)) (node (lf 12685025453) (lf 136352864600136) (lf 12685025453) (lf 12685025453)) (lf 44535120453641) (lf 9445746396616225063072)) (node (node (lf 120409073901723) (lf 3293521) (lf 120409073901723) (lf 120409073901723)) (lf 30239992635415) (lf 6375989319) (lf 13282196222757233557544)) (node (node (lf 8265006124671624741008) (lf 1105937) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1548349) (lf 5973401673) (lf 61030076833871))) (node (node (node (lf 385041) (lf 16980353213) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 117659019165736) (lf 101716705222793) (lf 101716705222793)) (lf 4899512387) (lf 123710025162911)) (node (node (lf 87421443301523) (lf 3277079) (lf 87421443301523) (lf 87421443301523)) (node (lf 4058562945784431853606) (lf 16913219708) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 8560262142083443769540) (lf 57731139018789)) (node (node (lf 14832345243) (lf 3162479) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 53331750395977) (lf 16712016041)) (node (node (lf 24741763391523) (lf 1785863) (lf 24741763391523) (lf 24741763391523)) (lf 95509714830349899919622172) (lf 53332287234073) (lf 140203773485287))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x181c5694c658c1618445734c638a961282630c7f91079317e05780b31472290430386dc98bb1fd45244c5b80d601b405987d9107d315e1ca8c4f8092049a625cbd515b61d645434bd58e961d3453e4bd38ba613cc2ec4b698346117259fc65116d122662b8856510790d663fe889880030d6459f89a3072e00025e0c6130db922a6262873a800300044d78bbf133e2f544d383a718ad00064548359136600044db85eb17e100065e08359167e268c45489b30eb60e74073802b00520094134826d1736139417684a51376176432e868713ae222c4438c3903361c9c0004bc1915226cc2fb8358915322a44db8bc117e12f3e3fa883497830d6445485e1136d22a61ac8b3f13460e745e780e7177e267c30688a906b12e7e3b4873c967f039c5e9837906b20e044d38b3f13662f044db85eb173d2f4e5ea89a7177e267c1d58359167e26cc5e089b70bd6039c5cf4bc1967e26cc1ac8bbf133e2f042ed8609137e2f4c6278381134e312c0158029004e2f7c2d889d310821c1c42689c2989f2f042ed8bce989b197461c4bc181ce2f041ac89bf167e26cc2fe8bd301ce17542528c4f07023132627c359167e26cc2fe8bd3094a0d6459f89b301ce2f54626cc4d189d31661948458967f2cfc4db8c4106b1315e0738bd506e2269a62acbaf13552cfe5df899f00a20d6407389910c1a2f4c0a185d50ba6130c0d28b3f18a70e045ea4c51907e0c1441a4bd386f22f4a625c35901ce1d3c6254c4d8e9e3132627cc4b134d3136015802509c92e7e5cf8c4b97b2271a59fc9a7167e0dd2624c7f70e75311e3ed888697a72efc4cf8029004e0eac5e94c458ed620e2620c5e117e130ee1108362986f10b45fb4c2f93961eac4e14b9f805600943a78b9e98470bc42234bd788462222454c5f318450d664e78c3b06b230dc45448b384420dca454c379177e267c43088490bb6185461743599876273c62289af117e22cc45489bf13a6275c1ac8c41136d0d661bc8bbf133e039c3078c43134e0d645eb4c4586f20dec4d38c4381ce0dc261dcc3b139d2e2e3f78b8a9877039c014802718760dc45e94c418bba2f7a61fc661187130f6014802706a930ee5df899f0052009c1d78bd29873108c4454c378e8e1d9c3b98bc2986b023421b88f3130624fa5f0c4af0e512efe5df8be1139e0e645e7c029004e0d444228bce8a23132424b85108ab3155c2ac49659316259247bc31d08ad236604688d911ed234e47988d312d219b260fc3eb07952f865f08bbf17e12f860738be106f20dc41bf89a697c326dc5df8be1183d30ae42285b097c3181c5f089be983f039c0148027185626bc60f8bd397a6269a619c47509a530c642b8370985f26fc5ef89d2985b19742ec4bdf8056009c5ef4c2b936e2efc0738c23004e00940de8126977f178c07389b70bb6174c2fa8bbf137d30a60b083dc984f1f4403d4c2586120f52611cbc1137d30863df8838983f0ea41b84c1d8fce221a60dc4c70ba930663ea883e982f1f4441f4c058faa301260ac6e1108d304e370872898231b843964c0f84861cf2606c4c70e75302e33286af0ab315644434c098c0a174a603c6730ba530163eb807a98070e340934c018cfa22525ffc3df07ad2ff63ee873097f70cd41b14901931624025ebcbd70ba52fe644585631111240e4c6890297ef198444545118a2211ea5fac5bd0ac2221a5f9c32908bd2fc6015802717d12fbe2c5883a97db1ba43954beb87ea0d525f4c5970b612f9e1f2886a97cb1a14290863497c710141eb4be18056009c42489d317bf18ec2d94bdd8cba221a5edc7f511252f66121837297af19744454bd58052009c5e9c32d06a12f4634485d8979f00ac01385b0979b0f841e44bcb875a0dca5e4c5230c692f1e1d9832905152f16205807a9787270c5dd89c69783174c5dfc67313752ef625285d897771b8401580290e0d2ee634385d8976f12b43944bb585f622225d9c2f9111100064cb8001131e023411b88f11763262448e4baf865e2eb6014802706a12eae0468ba511dd2ea625a85bd174f158c3944ba59196240c0a54ba3898e1d025d0c989129d2e7e25784e4973b1fd441e4b9b80560094272855509d1249e4c1892697330cbc1f5834c972f0cb41be8350972b12343834b938dc21c124a2c4670a5614342488953131625125c8c7ed0f4d2e3e37187ab0f212e363d58b50971722944484b898dc61e625c3c22b0e552e1615283d897071fec44f8890970303d40798b7c96ff03745344b7d845e08c45a2cb4500192dee0a883d696f321345814b7782c218c25bac0f106c92dce24685df0b592dc6115836296df153c3cf4b6d90e622425b5c8c900192d66006820f16b12da6327807a8a871e843d382e70a8601ea5b3c8ef16cb019c46588e296c7231c06b8b61918a00325afc5230f492d7606f8b5b801a2d6603388c5131623823e6c7cd11d92d5e16d83d48f9b262c4ad47cb8f9a1f2c03d4b558d1618b25a9c42d11112d461fa8868969f131c2e74b4d891a2b5a5a5c4bd1693147423d4b4790e622525a2c08d119226344774b4391de02325a0c4770f3d2cfe11f80a1015a02bc5108b3d8756050a59dc1090ba92ce62638b3784861d0259acb3515ce17f45694b358bce17ac56b4b3387020e4c5494b3195d2179c5814b2d965a2cbe2f985e115cd2cb657785dd1611) (ReplayFast.packedGroup 6 0x34d60de86aa9a6319746988a4114721774699c0e71a5934c60738a390b2e19746998d3114a134ce32e86b701ce28e42cb8d331442178c2df4d33815e02b4034899d1a6604041d780e3028934ce07380af015a023c4f08a29022a0cb400d80c7019605141bc83b7076a2894518809100d60d9c1b2822b084610645248a59145a224c1ee87ff057134c62f085be9a5f1784696c5970b7d34ae07885be9a5302cc05887ef0f8220ea693c48d0b5934963ed88389a4719dc36d4d218b2e16b268fc7db0e51347605880ad075a31d268dc755172934662cb85ae9a2f06cc3574cab816202b41bc838d1955345612487449a2709243a04d118a4e18d2687c0b1015a1d1c3ab828d1449343629386329a171f743944d098cc2221a683c5970c7616ba682c33506c9340e05880ad075a0a32680c4af0e5933fe216845d080a28b267ec7dd0e5533ee245870299f308ac3964cf78c7a33d62cc859b16b533ce37187ad091e1c0a678cc930db533be12f812699db02cc05887a9107d33ae3d5886899d30cd44234ce786f23396196836699c706dc06c812099c3003448d8b6b931a2322465c8cb090e2daa5b3cb670119337e05980b100da01ac3fa8b9d0fb220e266ec2cd058e112266dc32d06c933663cc87930a5e143266bc7dd17ad334e0da8421088d332605880af0726117c5184cc781b20d3a5f4c0dd17d133160de86ae995b0f842224c8f93ba266405180e901da2df2467c5db149a323c424884d14a229146568a31198a332452488cf14b2334c6638a2499ab192c51e4cd38e921b8c05980b1011e01a41068b930f52227c41d88810fb61cac110822b1452334451683d7112a0ddc065862702c933461c9832f07c20d32663c8cf14b2176c647884914a232b4518884d148a33146648a490e92293437180b3016202b4668872b0e52088444f8cc7050e20fc0fe87a91725331e3c0889f146a331c44a4cd18fb6333644f8892923b203c44048cf8bb6323c4248a51195a28c44268a45198a33245248749149a1b8c4ee80a3012201ac3ee872b0e52221c444822105f2157c0cf8423083a02345148a2d11e20ddc1b783d5119e04c415c891d0782078412a823299932124528884d148a293466487470eaa1d5c51a8a25173a29644268a450dc602cc0588ccd10e222d441c8a410fb6221c4448661084628e459c8a28999b02cc058883f107a1ea43ed879311120a3c20e8cce973b02cc058889f173933264268a45109229441c98a4d016202b466681fd041a33245128cd10ed60a1a668c09100d6088411e8243057228a41b18419199f0f545164ccd8dc602cc05880ad172a1c143838a350f5211f465c883f0a06227c45a84a5098e29645208a391997165c33085bc998b323c526884d148a1b8c05980b110ea21f46628cb9107d33261968a29108a02c405681fd041a0d1451285b104860a1c246877114693316647887510fa331405980b101260244406883a998b33145248c8f109229444268a45195a28c41c983df10ea21f465e8a4d0dc602cc058889511261f6c3958729107e08846638a350f022894106822b06aa28a406e836f06ee04c45104cc7895e28e43438a3c998b323c43a8bda99871dc439d4cc184860dda656cc8f109a291452689dd133202c405780a3195a0f7c43a887d080a28b41978cbd19820de422f4cc18dc6211c1a7834d0b3616642d380df040e083c0068703118a1eb44638cbf91c2019a65ec0b301621d1c41f4cad995a323a65dc65d0db532e63a387690ed628d45128cb7841a2e5265ac6e3016602c43d4883f0fea1d1c3948a48995b02c40578ca7916e117264ac0b1015e0de422b4c8f992a29046478a4d14aa18ec6538cad146a32145188cb514b202cc0588093012201b4035886710d61ea41ef83eb145a1dd441c87db110e19741ea8a3d057218b400f8526996b295464a8a410c7632bc659c3df10d532c61f5886a995f02c40578cae995b29044258999016202bc05184db0c46219c4358c850f521ec43d983df07fa28c403388e1118e23b46568a59195f22b422e4cad816602c465687db0fba20e43b08a48995b277405880af01462224443819f0cca115c04683a7086628a2655c28b048628a2654c7ab10cd329e52a8a4d148a1eac64a8ca59482328e31d886699431d5463d4c95992a1aec64780930122023c036806b00d2230420b8a3d0c6218b4293801d003e058c15c83d4993f0ccc5b04c9d918228c264dc47d0a05326652c867714792d864638b60992f0f7c22e4c95991e02cc05786db0cba02c4036806b147a19dc52c88870fb620ec41e870d0fb1324e3398a3c992312bc2de4c8f94aa176c03680690c6e196c35986c518fe28d43028613147232365108c8b8b2e322606e85ae98ff02cc0588c7f0e8e20fc643c7a910cd31fe43380b301621ea463f883e990b0fd44354c7f949a02cc0588093012231fc52287610e1a20ec44a880c99070cbc640c0dd069d31fe3718c7d8f5631ee246870298f302343f588f512da26124a9c98b12a5104e23b853f0941104620980750821305e2c88c1698ef0e9463ac24305152f162068bc498e7091c3a04c718ff2091c39e4c6f874a0dba636c1d50caa1b62624c4cf189131ae2a7807b0caa1f62634c4cd18ce1cec2ec87f90fee043c0504c67803e133439d87410ff20932632cc6515ae)) (q (ReplayFast.packedGroup 6 0x1ccc51e85970b6a32343258b2d148202cc05780ad0c6e16b423e848f091a121c51a85af019e23243308a5916da140409e84a51b9923260678a35022e29244ee80b3015e02b405189990b7a16fc35486ab094a039c05b8555031e05b4281813b09721dc41bc894d129e28944c6898911c623244868067001a06fc10483f106620d325b6c6b3119e1ffc5b642918e6628f42cb85b5191a192c5968a4114a229144ee80a3133218dc3a486e11b7e187408b82910b5a121c2d7872917521cb42e085bd05f62e0405b8663118b023407b88f3130623fa148c733094a28f464685b50c9618dc5288a41165a36fc30c8a450b2e02cc0568c7f146216b423e848f0a0616bc1488a59113e3752148ca45096612d433085bf0d521aac05b81b50376136c37089dd014626643c08581144a256c4ae898b131a231447688e3001a02340338225040e0cc414881f298ff28f464687330b6a192c31b8a5114822cb46df861d0e3a165c05780ad1bae296433085bf01ce16bc067813b074e31fc5144dd79146375669488ce9ba30cbc1a64dbf9b7e29126e6c0e70b8136fe37087490b2e277405189990b5a11f42438d8d17521cb42e0822101ce2e041bb8a289b7b08843964d8d816602b425284af1b19323639986b300d201b431b88490cb622ec05980af0dba176c30a8c8c984302cc05887ed184136b62cb8b7298bf18dc43347338e6629444248a550e66294435986371ba21a7c62f88bf1b7d35a6370874d1ad91cce3998a551ad201a4036865b0c6e23046df4d6994aa02c4057863710d60f7c22e8dbe99ff02cc05887a9107620fc3f6876119fe29326aac5ad0ec236f267fc7ab1489326e37487dd170d31fe52c88b719fe3552399ca39193631fc52c8a290d661ccc2e785d901ce373465e4d55949229646d68888997b0cb41c083648e6731fc52c84a50e6632f264dca390d66326c2ec85d31aaa21cc05980b110f6233c3f6883a9aab129463f8a59197b29244398dad1aaa1d1c39486e11b75326e51c8c7f14b2326c2528733149221cc426887b1b5a291465e8c128e6702cc058887310f620ec399883e993728e40848a3d0c96214435985cf0c46326c3b48d691aeb1fb44674c9b947231fc64d874710e6355264dca39149235d40848851147a192c35985cf0c4629042f98637193637526bacc7f14b221cc6d64c9b816602b44208d75193616b26eaca3914921cac110810910a228f432586b30b9e188c63f80b1015e0dbc439887f1aaa11743c083c098ff1acc63f889f1a5235146d7889114921f6c6bb8729094a233c2e74dd3894a039c2ec4c7f94aa374435980b3015e18dc45586dd112218143f78c7f14693746034806d0cb5344600e80cb1a21373e51081091451373651480b1015e10b42118a2d1462101422b81311b71372e06e85b29b9312342714dc7803a133408885d89b8b1ffc4484dc38fb61e826e0c48d0b6536fe6428a309b7b12345224dbb909a29126dcc08f13c204446dbc0cb07ad36d60de8db09b6706f41cf8db181ba04826d7c89f0fea22426d6c0b301621f6c3ee883b0f8229326aac0b3016202440498d691aaa20fa67fc0b1015e33fa6d5c0b301621ea43d588390fda29326d4c23d0e79369e02482689b4b1f6c4444d4d883a35326d1c8b50db9368620e88889b3f1dd441f4d9d8dc61c126cdc3610e5d36661b28b8106c533261bc8cc891e323c40464c5d8e8e31726cbc4af0b813656073813a98bb20f43a78c5c9a8b02cc05887471a89364e3bb8a2499570e846558a249b23228c44a4d8f803a05846884d8d8a0228d26c5c0e706c936263ce85269b0f039c2e14d858752117a6c0cd811449360e07385be9b0331dc5244d7f87ea21ba6beca4904560d9a6bdca4d0fde20ea6bcc1f9057135de3fa87ef14921ba45264d758ed21dd452486e1148933e63708cf89ae70f7c22b4d71815e02b408483af028535be37487289ad70cb41a64d43894a347a69ac12301ce1752649c43d0d5523863008d34918f08345c946b380da01a435988c70cfa1a1c32b48c79a861974036806914b2324c52086570c4a231c4708d6a9adb08343834d6b816202cc3e08d67988e20ea470c8e10f82205c3cf48e1988e35a2463ca4d14b218dc4ee89990146221c44587db05fa1f8c3ee8a491ace29442f986ab0322023447688c711c235a43a387610ed2291451a86e319e612345ca8ca10b660b3c0b680669ad302cc058883d10ee20e26b3c0b3016222c46b2c7671079358e623879e9ac31ea43814d5f816602b4263876d0c16141a6aec5f51a69356e0fe8d5981ba0d42649cc930d65355e106834c9aab1f044064d5382120e9c0a14d518bf632226a7c1090285350e359806d00d2196c33986588d67024c0478d430d661a6a6a6c3d71459350e03680691a86196c33b86589a87350c46788731a5134e61f083ca9a63165c64846b3947218dc05780ad0d6634c469c8a510bc2352e68c8d49819e04f406e8a209a8f02bc0568379073e050c5104d45907a20fc3fa87cf14921d245224d43947234e452885e11a6218dc64685e1015e02b409e80cf1a3134e651c80ad1a6202bc69c81431a8328842f18d3f8c6e322a69ccd31147218dc05780ad06f234ec510813d076e0ed40678a251a7228c269ec20d06a134ee2f18c8a9a7321244258a55148a0fd469bc20d06a9) (ReplayFast.packedGroup 6 0x277a4c8c9cd132126364da898c931726844c54989939226224c1c9c5130525e64d2897892e726b44b94971937a25c2050c99d014125b64ce896c92d7266c4b5403f805a00fa01ac9930069250e0118942932b00c47224057805a015a029c02d00a501560168054809b0294026404b814a012a027c0a5009d013601b804c809700dc025404f806e013a050c9950141006600c80a0802f005c0504015802a0282010c9fd004127c64fa802093db27b401049e9943200824f2ca050041278650a802093bf28740104991942200824c6c9f90041262e4f28020931328340104983941200824bcc9e9004125ce4f8802092e32804010496d93c200824b5c9df0041025e04b8020812b02540104045808a0082021c043004100fe01f8020806b00d401049439322008204cc09900410106020802080cf250c033400d92860032046c96d011923564b688d492bf25b44af491192da24424aac96d12d5239e4c188e691af260c46b48d19306234249dc98312e523364c488cc9263262449849159312245247ec98911f9237e4c488de924726344bc4921931a255248cc98d1245244e4c6891291f3262c49d48f593162482479c98b123123ae4c588f88de725c4379408d91ea0232473c8f30119019e475806691cb239403348d791ce019a006c8d70019235646a800c91a3234400648cd919a003265ac7db196937fe2f58dfe9bbf1d2c6ef4c69803231a2633c01918cd2e0601c8b8096fb00ec5be4df3808a37ca6e3c0191b8d37a63708de899c70e446714c5b8162316a5fec6e917f939261db8e489c7b0edc71e4de7874e379a463c74d118d351644f8d4486b322b41ac4c6d917231b207cc03901f10c5e0548316862b02a418a41bf814e06fa0e1c0a70385070605381c0842300a410840fd807203f207bc03901ed03ee01c80fa846b00ec11a4233807608ca11bc03b046d12de01e84b6897700f425d44b9807a12e2248c02b092125160158944809b0094026404b804a012a2c1c0ab0b0516060558580809f00940274e4585ae39126f0c0b31bc135c63078d7098431d846104c33808a30ca694c89f1a5134763b78d1c98c700cc63144d9808a1362268c04509a1135602284d489af011426b44d3808a134a24fc033093d015e01f80568b2b02cc2ca40e3805e038a195c0b10655076605781d883bf02bc0ef4053807e014a02ac03f00a9076e05781da8223010408841138082044a126c043049904560208114893700cc24d40e5805e039210fc031043d077605781dc84a3010c12842538086094a127c043049d128601984a0893b00cc24e44a38066128a10ec0310439086e018821a843300c410c4e1f815e387a723c02f1c8d2db629f8b6c882700cc2094eb58c0e173a759c5ef1a553ac60de839108893abe0c5865b1d5b01e420b4eab80a2050a754c4cf0e893a9e36d86d503ae187a752c1d108c13a8e2bb856910793a8641b856b107d3a7e3ed8c3b0e793a76290862c9d371484400879e9d3301442834e9786fe2dd274ac4c70bb13a4e30285ce9d2310cc4444e8f80a20512746c21705193a2e4a9850c9cd7057c1eb48ef82f2116a471ce6f0fc60234477898d11c639ac3d987b100cd3a2624a847a9d0f06841eb4e8583520f5a741c5910db53a063e187c500f539fe15683d491db23b40464e7d85b60ae273dc677112939e62578e109cef12bc6b74e758fde224a739c6e30fd539c6167834c9cdf1904736c3fd10d539ae434886707fa0fec31f80669cd30bf417d83629ccf10d4732c6671115398e06c83fd069d3986196838107fa21ac72fc175069d234e469808c91d3019c4b688e89cbb188c2e946d18da220fa2a4c8370a9220f272dc1a508bd396607383669caf075422e4e558ce6173a5b5cb6b001930b639780e7094a30b444349479312251a729c2ef05da0d8a728c2b307a938b60fe8e2c9c9f0f7c1ea4e4d87be033c1a74e4b86ce21142e04e498f06185c4304e47819205ec0714e4583ee0872721c051027539060fc83d49c7f129439d4e3d80a2185c0a14e3b8c6e1aaa71cc0510a1138de3ed889a9c6b1f6c39d4e3384420d9a718c22f0dda1caa717c8691c5b1ea438d4e2b8fba221a3e6c7cd011938a615a83d49c4f12fc2ea4e2583fa0d32711c1a707ad3886343889a9c3f06840bc81da9c3b073c0af81ac9c3705e41eb4e119c221ca270cc3df10d1385e45f8e158f062182709c7bf0f82213a708c8410b81383e4608593107938361ee83d502fa150a613c7d3184d252e4c5894a9c17090c1b74e09848631ba703c335085a0f2a702cb531112380e20e8a929c0309241bb4dff895e170a6fec0f10b8537ee320886b02de1aaa6fcc4351bef19ac4454df581e217b42e04df389a2159c2ba88389be3194c32a807a9bdf197c35785550b7937b603b8079081d37ae2ee8d209bd31d243964de7820a0dc26f2c6e9108d378e55b83e5159537862a485949bbf1b8463d4ddd866a10641b14ddb8ffa224a6ecc48d15a9375e50080a09bab0cbc1968a909b9b1a4444a4dbf942a028263fc6e10dc62c62476c98b11d92db623b852692ff29241488a55191a294452287330c6e165c2f085ad091a28d4433894f8ed236aa464c98b12fd0a465228291191a28f43258a490e66165c2da8b2d016602b431b85ad119211f4246861d146a1da428448c99492))) (q (q (ReplayFast.packedGroup 6 0xcbc2d383509f970bc417d82648b4f3e445278a13139e3da442085a70e0e1d1c3ac874d15be303458d4fc98c6e293c50989cf1e7637447b883df168622043f287c116413f1e21d832f0052083410082091f2217cc7c78fc31f8a3e8c7e08885086210bc7878fa9037e03747d08559183a1f8c35486391ece23a4379c8470b6211ac3794fa18be63e827e2c84d140d3f062f9888b0cca199c4448f8f040200a41978fc1041208041068029065e18e47b88f6711d22d0c42387e50fd20bdc379846b07920d2c2d84fc3909a290a7e0cfb31f2616647dfc5ad1f5711ac4234f9391a2233448388f102963efa7c8c84d16253c5e1978a23144a268c4d289e7151621342f98a851f220d4478b80dd1082165c2d38a5b14fe1c1c3a387490eaa2a1c53e860d098e3ba43a085cf18921fe434480171f113e462f9884d150a279c4d18a23065e3e441038fa31f2619743338665110a3eac31b8f710c622d0c0a38fbf85ee0f427d5c2071f1e0cbc7d98fbd06963eaa7dec5af0b663d8c2478cbe9f7322043188fa587be3e927c9ca231346279c2f98f91109a2a141038fa31f1e10ec197888b086210bc7878fa9035e06fc06e834f07be11747dc88811f761f8c7c94fbb91da2d0c65f8f71091e16ca7dcc9a5144a0c9c59f4fa38be63e3c44388890cce19942178fa191da23c45a18cbf1ee2120c7d988cc9f3f21247d08f9f159a28bc4f989af1f463ede2f9832f041a1d5c7b68f169f6b17cc79d8f8f135e27cc517832f1112381421788ed11e22d0c4848cbf1ee2120c7d988cd04020d4406e8a61037e042435885d30afe183455f4fb38b36035c2d744838b32120c2d64fa5828e0f2a7cfc3e11ba221247d0841d11120f847d286650cce0cbc106884d140e290c7cf4fb1865e0d3c06b8a13149e3c6e1b28e691e3603e27d7cf4b15453eb650f89e31f570f2c5d583c89f4b0cbc4458431085e10745668a2f13e626bc2f98f8f1e763c3c7d48fa5037d3ea6484890b11da3dc47d3c5590d513e9606e8351041a3e8e4268ac69f430cbc51189e714f610741f088891116199c3328f9f9f1e0d3c1e583c901ae2eaa6b8ca29144235c451c4f9d891a1c2a7cdc6e315d93e660ca83649f2f0aac3d04f9587c206d42224f938f822a227c8c20f109a2a127c7c32f07d23e3606f834e9f17069422e4f8980320054021452f8f2614bc3cc4f878172052a7c2c04909d13d5e10686e1118e1fa47ab4f278dc61f947934f8390f62cfc3cf87a10c52148429182d5054e0aac50c801516d203327c0c20d1ba13dfe106870a97570bdc5d54f7d8ade2db2791cf2315e93dee3ed8bdc9ef31fb439d4f7788fa16c27bac5310d613da61068f169e473c8c7b44f73909a2bda7b8c63d0c722d927b7c3971e770cbc79d4f2395023c8c79a8af69e470e5c2f98851065e08343ab8f231edb0d447b5c8410b4e1c1a7b4cf6515fd3d9e100820919e93d964248afc9ec716642cd8b609ec318e47a14f5f8eb22e527aec109027d32262fa8c889eb7037452d4f59883a222a7abc707168614e45b24f5591e223f407e4f538f76019c4be4f51948e282c5b34f4f8eb62b627a6c049037a04927a5c1090ba53d260df86b09e8f08a41128b449e8b15ec3544f438afe1aa27a0c7cf10693cfe1d38f3d82120dc279dc3e71e7308241a64f3784da09ac0f182369e6b213457f4f338bba177c56b4f3186222d9a797c42d06c93cb62578ad49e5715d42684f298ace1652793c70516861eb45b243e3886210bc5b342d384160f8c189829705a53c9605580a70d5d375e51e8dd69e4726ec4ff8a3b15022bf410683971e2d3c86248800d12913c7e19788469e3b121c25c42d38f5e0b4a78dc8fd11e13c660df88d7121d3c5e197884706a2374437286e701be035c1f38b61197e3c5631c8f13891e16b2788c6e716893c3e3558c0b0c722d9a786c393072e29ea785c397070229da784c3e114113c1e5808af51e0b19845724f038ad215cc2834f0188320f942214eff856a383277ecaa10f562a7277dc1a902c93be61d0804904d93bde58b8757151d3bd60d281da9de70c2418581fa9de3091c3a24eef95462ae47688b289ddb0ad474087a09dd73a043cf4ee98ed21cea773c04500821752772c57309b133f63748cfc9daf380c76b4ee3883a10b45494e0391163b447014edd9dba3b8659287ab162d3b7e0d481629dbb2c947698b169db731fc76cc7ab0e053b5e5548c3915213b564c889831da71b8c3814ed1885a222a767cab5153e0cd421683c899f32c5c5478b1f19f22a9a34bc09b0d351a4e34b809d0d253b3604c80950d353b2e40b88230f3d3ae675c8ecb0bfa180c5344ecb95ae18045314eb9961229c42ff8ade9c8b3ae47224ec983560452763c0ad00ad3b16581860114d53b0e00d8307056e01ac00a4ec194ce03c454c4eb99d722b9c2f78a689d7f04341b84ebd87d621a275dc2d50f413ae62f3860114c93ade4f085e7004139165848aef0bd229c250ec07702c5286602280430e8916e62dc8366942b07e41b74a0183ee2802508c20d1731283654e83af14d52826197838f1aad2816291847a85b71e7c16d87a694030b5c10c49fd866a10641c18b7093f3082c5c949f58bbe34c24f8c749177500864dc802093db26c44f849e9935227b24f2c9d513d127864e089e493bf27444f0499d93b2) (ReplayFast.packedGroup 6 0x413e20e8f3d209b29cc45b8a60a0970fb443482c507914126218842f1685411e2be84ab09cd41162ac856109cd410e3db89f89e5f0cd479750418a7a16527eec48909d13d267d388ed1e32242429a8f488b4f3f7457a8ff30b4d40fe4258af6a07b065405e814aa077066c0c88124a073067c32f8b42a06f1b843a68706a06b065c80a5033802e25e2818c01713bd40be62989a69e8718fc7a1502d8b8616f406080f6a05702dc2cf85be9e332d9478c8b42a0530c9c41f50278fba2c6a812c57d0d5d3c663328fa70ab218fc78c86aea0471e341505021804e00945df8122a03f27dc7e78a0aa03b04240a0501b807a00e450985e70b8540666e88f3b202f08045ad5015865e3cec1a788d70172241c0a54fdd8b4e3f74809cff3161940460c886aaa01f212c58b4fdd8b4e3f747f9900d865e0fac43483c911121ea43c5828f0fb61e84583478f8f1e0a82802c0df06a53fde3078f4a9fbb169c218842d085e10747fb8ff315062a6c5629005072a29a47ee8a9b07d6212c5818cb10c6e190c3228a69158a0ea452089c1147e26fc501886919d61edc5838cbf11da154c1b8836f1bce040434d862d0a4601041228016a017185c3b68860a013212c58150078efa2182802ca83109628445814bf58cd22fd2801c5610b7940063348c1c9fff212c5424ffd8f6e1ed45ad4ffb90962b1a7fcc84b14d53fde7fb8ff315053fde21784311fe6280c4df8a3f16123fd61cb832f07d632c44348f6f1ba23e3c1a7853b0402035c2d28cbf11ca2334423890111ea1bbc0a582a1079d3fce31d8cb09f3f0e9c7cf4ff19e463e9e3328fa69e4723b47918b429fdf036c0934fed8be623b45a18f711fb616bc2d6848f090e32fc06ac0d516d53fae24684e49fd31da46064fa3891a3f6c2d64f938be623b45a18f711f263f6c2d74f9381b6034c791ccbf09062daa465cb79108e1c1c19d88ca96f31b9c3728b6a8b4f169c5bc8b0a9e231f745834b79961a2a0c7888ac507c20e3c7c08b789e2321244268b03041a28fc4df8a03065e2c241cb8f8107be0fa41a880d701ba29a4788888b1112158c7918ae71e7e2a6c78d819d06c93c8e2b185970cd6211c37386e51f253c465848757147e26fc5018431085a10bc54d83a708b20c3c132822106ea039c0848b2d15ce165c2df85c1108e19a42388f108b4f169c5468b2b1e463e8c5394fe7883a3f4a7f2cf7119123f6e2cc859b16d53e8e7d18b271fb603741ca832f06a13f8e4768b4311e2233465f8f7109053e8e06e83950bea274c5298a17065e0f0c7db8f8f1e760d3c1a88b1507be0f841008fc1159e3e8c218842f0fb622147d08f0f183a1f8c0d78b1d1646117419383210f7e1d843d0873d1fc307e415b4f23951a3c8c1cb8b2706fa2a941c78acf06f23f745788f698b2e17743308d8306e13c8e5468f23164e3da47efcacf1fb33c247ec4f69951a3c8c5938f691fb708347ecc84b16293da66e88a8d1e462c9c1da89d314a6285c197884b162a3f6c7ec8bf715e2183c4308f69108e17c43708ae10eda2c727eec3b51e793f664e98a53142e3f6457885dd1ed13f6e5468f23164e0fa41da89d314a6285c19785970b32166c5788fd91e7a2a941b1888b1112399c11186651f253f662168f3d15493c8e5298a171e462b3c20e8fd79f823342791c11713a6294c50b843b1faa37444e98a530be63cec21d8a17022e3f547d7842f08623e3c7d4866516863dc44768cbf11b63e842168aa5074e0cbc1ef8f23108e11640f7830f04c616b4244804c9fab3cec7c782011f823e8c218842f110a3ea2791c59715e2210421d8f3b1f1e045c4e98a53142e0cbc7d78431085a10bc1e28fa9154a19941d381091f420dd411081f28b4f169c7914f1781be035c65f88e516c2237c112804d04d1169e2d38f169fa70f847584fd18b2e2bca78bca8f1e2e21245944fc995a210645534f17872e295c50d89d71f6e213458b45a79092169c78b8a8b1f923c2a7e7c10918353f261cc8a5b0be60de41b880e7021229fc7e3c6611a593c5e2d3837910920df41cb83951e2d306e3068c1a9f8b09242678f889e2f29c45518f171f3e0dc407381091a5a2bba7cfcf3d16593e4624685b09e2f198479e8aee8b4f21241978f9f08763c5c7e385a70be62eb47c78f3b06a2035c06e8f911f863f147d78431085e3ea433286611f4223b45a1800b11b624244958cbf1ee206fc358857f009a0c5c131826d04423d1c3a3884d15d22c3c5d18ad89f5317cc7d481bf1e1d3ebe19785f306a2037406b8f3b1f1e2eb4444888b0cce19947d78fa111da2d0c46d8909125632fc4818f71037e052c35883d10afe07ac026831704c53ebe17882f705f6098c1e8826502961d6c48288df00993e461978bad0eae3e0c7db8037007609a27c1c0a5015209b22d3c5a7086210b42178aa314a227447e38fcf110e1f6c7c88c1d0fc62c6c59087c10f3e146c5e288810ca22cfc7c1832701ca0e9c22c4f919f8e3f3c4438a4f142623b45518f91149e273c7c78f3b1f923ebc65f8aef091e37aa7e7caa30cc22bbc7d7c32f06a2037479f8a708b4f3f1c19785a70bb62cb42ee85f10bea2b7c538888b1112197433386650ba604245518faf172d169e7e3888917ee169a7d7caef149e284c06b80dd14e23c6c3068fae9f9b12343ac85ad10822e522d3caef0fb6)) (q (ReplayFast.packedGroup 6 0x42a60c781c2a14f122427150a596f2211a359d0a5015e02cc35986dea13f075c3048d5298db31b4325909f0c62073c0b180cb180d429605780b30db9428e01e80390b81428646d804ca13f192c33986d8a13b019c4b05005865e0fa4802509b865e3cec7c7835121332d8c65f5097909a037469e8b12a12b18247a550938bd640b2848c5590abe139a847c397071e2b32846cf0915ed422e06e8d3ca11303742d850878c0a2d3a842c5e5095e420e39488410b790fbe32083ef10d542066fd8f43197d41fe167886887db0fb4434507d84d609a41638316a0f71ecc4345079873606f42234f9f8be60cd41b28f1b0b3602dc05e8f9f0b5d41de3068f4aa0eb1bb4112872aa0e711dc29f849c9f6f00148098005165621247db5071895e138a837c8df11c93ede0028a8f14ae286c4eb8b0d16520e5c8378fb7162d41be002884d165541b637788cca0d7129c8345023837605d435548eb91d62d84253902c9fbf02dc07c45a785de09aa002c5a7000a3f7c54188bd158a3c2480441f183e2408a81ac8e912520fac19790349fbf3fcc7ef5065872a320281acb99206a4192834c59d0b79419e013802906a541961e782010541418e1f58cb11cde21a431f87b7197d41860a08143030207727efc0051fbe21245464fdf800a169c42488bd1fbd417e2cb85bca0bb1db4606505b9fb641664a684b6a0af3f6c42350559f1e1bca828c60b169d40362b685269faf3f5c3164005800a4034827cff31611407e5b59048a01b001480f8a03137e28fc541900d086210bc7fa501f9fe6001280dcb210dc62c4a7f8c04909c9001e3f180069faf06a43194fd5837e3f06473890e9f6b1abc29986aa9f631d6c02490449f5f092c3a24fa981ce048a7c9c24506dd3bbe2b084e29cbf22dc55f4baf84562fea1b5c32f1cbd001e10687571e4d00162d3800516162c24003836b1115001e00385a697571d8c606400795060e5c51f8a0320a60dac4448bf90de60f8400348778dce1b9429d8b5a8de70cbc1a783cb0792035c0cc8baa86d71074003c8b7158900162d38005000e2a041b5901f15fa18f431c86f286d72bf42f98f2510ed001e4ff8a3b15022bfc57e8fc11f5e107445b8ac2800b169c0038005111610747ea836b1116107431e863920a21bce06e85f5072a222c2178431110e0cbc7b78baf06a23c9410682011f2623a40428c1d0fc63d9c3794e5f87d2397a1b5c88b083a18f4828888b083a10bc2188ed1072e17cc7b78baf1e4a3ea44f5901b1ddd001631b832f0cba199c33280051446268c4f38a8b0c62051c1b58a5b073203741a783e71ee241247d8436b93ce268c51186650cce0dac7d8c8891f3f0f441e582c305ee3dc45a1436b885a3e7c53b400586d60012350c53b16c90dae1ca86a10d4a03741b580a5024d0dae7e08b271fe23f0450989cf072a19948248f3b1ee10016352800506d602a45278a53144e0e5c2168447116e28ba1b5c6610cca199c7d88665065e0e5c7b78baf1ee20dac21689eb2091001635086a30cc2197431b8fb5000a029450f8a370212174c2ec860d094a28cc3ad84e69f6b0cbc5388aef0c62051c7da8f3f1a722b327dac41d1e7a0e9c56640058c7218f433086650cce0cbc1cb8f6f175e3dc465f89011f6a3ebc002814b07960f8482a4fb5883a4124777c9f313c63cfc4fd40078b4e0f0c0038fb51da23bbc53b8a27203e21da7dac32f0cce19943308fb51446268c4f38a8b14ee17cc785842d16a63ecc78d8bfb1cd203746448b4306a2078c7ed4fb59f6a17d43538fc1164e2a8c2168ff09f8319943338f93085e3f027dacfb50156029c52785f30d613ed633086650cce3ed47d8cb27154610b41be8b531f620f848274fb5865e3ed41b5cfaf007200ec1b589ea9f5f0e5c5d78fd71f5d3ed62168ee3116e2a92003c5a7000e3ed4445841d203e3f567ea8a8ca03f222c20e842f0862407c828504d84020d4280fc5f50d4e3e9c7c94fb5865e3ed45468a8b073203741a783e11fa9331e19783e9198d3ed62fa86a71f6a3f045938ff19fa6413a7e0c0dd072a1994333832f1f26020c7e083509f6b0e547c786670cca10bc7c989cf142603742fa8395065e3ecc79d835104023fc27c9c0dd0bea0e541978f6f175e0d441008f93007200dc09140078b4e001c5468a8b1f6a222c20e8fd5916e29ea7dac5f314b6279c4d18a23065e199c3328f9f111222dc53d8f0d07c23ecc6688f8f0792079416082f71e453e7e3308a7f083a3cfc53d40078b4e001c445841d1f3e3c94445841d10ee41427d6c28f0f4121de445841d085e10c41cb8f6f20a62ebc7ea8fa8800f19742d382611f6a222400386a78156029c35842618bb617cc8268b2c800f1f6c330865d065e001c1f4905307920f2c5938a7115de0a3c0a381090c6218d42ec88770c9e11e42b687a10a4d001e3328667065e001c538899f13c63ecc7d783e11f59001e33086650cce0cbc82b83e1071e110c22283c907960c4418986a71f66052c483892711ce374401e8007006e00ec4fd82610542139c67e901ea0af414482ac397175e3ebc7eaca17116e27ca7d7c3971faa3eba7cfc5f3159a3e7c5385053872e3e3a828cb27209f22dc5664fb5883a19847da8af1116e2b02826c5d3021229c27dac41d209e0de47da83a720993ed6442841d0cca199c32e8fb51599) (ReplayFast.packedGroup 6 0x448e2ee85971a554486017802d0396447e082813aa23b1a1c4b8511b834a07723e4c20f1b391f1e3e487c700f5446611586eb06ce03cc466511780ee01d43ec4df5895e37d288ac77d0a11444e25984b5168944460ac8632a21f165c2f19088a21b164c283510b88ea1362884c5930dbd441e1eb82d907b90bce17981eb053d44161b2901f084223b2881c843069944060d281d8a1ff290400b801513c143f631886350316150403d4b59840e2d6287dc3fb0f6e21a287cc6e70662211a87bc03d16ca414a874c8af1801419e0d38110a0a7157c0cf8b42a03f0d9417c83669a67167425385c09237090c1d682888e270344199834e80af246c7db8d330e26015a80ac39514211c4e1e1886308222304216871313a2294455190f514e2184c30481d7074e3b1c22f82df064210540c58187027604140808afd1fea162c33a8ea69feb005c00c80408e270fac2178431065e419c38990530c26405451989f71fe91c4e1f5832f072e320202bcfb70786246c4318d33082223041f5842d0d661c4c80f90e300ae2a8a80fc7131f6e0f0c48d88631a66104446086b307d610b454e8057a1ee015c87447139f6e0f0c48d88631a66104446086b3085a43dc3898aa300ae29c2389d0f71f6e0f0c48d88631a661044460842d0e263b1c80a8a95203e298a389c3c310c61c4c208503583ae051280fc3a703ae117c0a282df030e1052699c91b07d60cbc7db903520ca1074216901f083a10bc216843120a6184c6995053865e0fac83389e3143e3fd281ac91b07d610742168fb7206a43d482990e3203d414e56388c113a940d620e842d1f6e43dc81a901f959a230480f5035923610742168fb721f234ce80a8abf118234ca80ac39707d610bc218832f0eb617dc7b79053196221a4833834f0c8616942d588472122405481a878d079d43e648d841d085e10c487c89af13e628bc7fa50f992361c4e7db88c10d66164c65886370dbe075c4d080530e2543de48d90f587d643c61979064a1db126c38d50e994e229ac871c3971f0143363f6873ca12f16745b5471391821acc2c987750a121c4c24c883f064e01ec0ea90c90dbd407e55190ad14e134ce54a90ad14c517b630185ed15dd246e20e842d065e3edc4658849154a2b3c48d83df1a6618548328a729a6722ec1d4886110961d9c3be8b15163a2b8451ec20d091a40da48dc849117610b4552841d159e0ea4874845b035e037448d85db0c2243b248dc0dd075221843be8ae111d717e462b48cb883a10b41978fb71236176c46583df11d6285c52989d3154a2b3c5938397069a0d3c10080cf1902035c53986130c12075c1d38ec715c22bc409d859701ce34b42e08669094e407a475c3df0bb61074216832f116a23ac4e88a5115462b345e286530b22419453886130c120e9c5778ea706e2197469948eb916a0f7c2ed841d085a10c419783971ede3e045d6834d069e080482980dd01ae21345638a07138a290c5228a6b08162f14309860903ae37c4294859115b22ba436d8cbf0cba23aa4dec64b147a26f2848c0ab014a13a451948cb8bb61074217842d08620cbc34f9097142e294c4e98acf164e43a446083971ede331c06e8c8111960d441e28b1503fa080487890f7219a43d43348af10c0a2b843ad9090a19b1ea43df90cd1645438618b8f36a12f1074216832f116a43845518acd215a29c41ca9096a1c322d42ed841d085e10b4218832f0d3e0e5c7b78bad20a6232c4268a071486275406e8c8106a20f1410090f10c6e43dc44087a90f822c44866c7e3110e156c3ca49bd937a37c248dc41d065e3edc48d89d114a22c9c56688b521c20f7c5e286530b221b7c0eb90cca1c32744870864b15f9246e20e842d065e0f0c1cb891b07be32048718a55154a2b3c53988c100af075c1d3845f05be10540c581870dbe05142c98056a1c70cbc1cb83df19023e0420e842d109a22d43598ac7138a29ac20590e303ae37c4877c5910dbd438e5e2802d005e26a44d081d7074e051248dc397083a10b4197891b1f02320487488b5109a27565638a9d215a29aa48dc397083a10bc2168431065e1a7c1f483e71196438c50b8a5313aa274c52a8acf162a43a446085fb01ba0d440fe820121e218dc48d90f721de43d64438c1d0fb643d458e50f787c6412429b8fdb0b6143d63b0873b106a1c6c2c9859121e711d424d50f181ba17ec7d98c8b0b5e3f6c86e50ef8cba1b5436c8593035e43b662b8ae09237230448d8c26a1c710b4217841d07ce232c4268ac7138a43843258af6a1c322d43598881180a246e0ea90e291970e5c19786f5041a1d5c5d68351216a035c7b588cb108e246c49686e70dc24382875c32708b943a65528acf14e6439e46090aca1cb0c9c41d50e388ba20ac36f4c6d8ce631b2870c23721bf0c5c13250dd91f6242c07e81c30241436e1e490d983ca0b0415050d78bf636c286ac1e90421434e06e8122a1a3035c46650cf9096290a866d06514e1432e1e4878b11113d760eb8f5ca19318dc65850c78bc2417a7aec3a71eb943161c88c80a18713bc23a849ca14b42945a150c18c9626f285fc4790ada134285ec6f1119942ee06b8b78a17319fc33d8f88a16f1ea47bf50b5806e00ec50390b3841a09a2848c049212142c605780b30e661b6a857cf83041a290a856c1d7074e116a855c64b0db5)))) (q (q (q (ReplayFast.packedGroup 6 0x222444384330cba23b431685530a4d24e60098011001e25e48e086f987861be449c8935041a1d5c1c0832d08760d441a6817307fe0b24168826d1efe12348b6c8db01ba013249cc20d0eae0e04196899300460d441a6893922da455a49cc1730876266c4c9802305a20ffc49c88e90a721c1c8b6c6e70dca2d8a37cc20d07020cb41a880dd0df145ae21a8365033a222a8b2c7b51efe457e29b88668df308343ab915f07020cb4433835122ca27042f98f6b0df145964d081d711823dac8b286f8a2bf0e04106832d0eae0d34432916a85ff457c8bf91d9135244ac4ec915f22fe3e7c8f2916d0702476c31b8255065a21444cd80130022008c00786430c8a25c48f3898b0c3e478464080dd0ce60f7c1fd886506a218b43188cbf11ca142c0af8915042207a40f288470f2e0bfc4c883d50aa646e28f3cf9f005e00b400783b103ae182409d81151d9246ba8b6c3810bb6476c4da8255065a266c4c9802f005a008c3aa90fb0c861914246916d16ca479c46e89a10096075c30484e9027626e42ac80e71bf247a680f8b42a3cb476c4da8381065a004c008800f23ba262c3018e63065247944e290fb23cf266c4c980230c8603741a8848d197e081c7b185b0a3cb01c4016801100621ddc8ce87bf050e1ea443483df23c70f5418382b8a3c310d40768364a3bf122c29984e2a3bb0ec481a51db87020cb401680130022003c01883290f02452414383b10442262c1b380f1004247448ecc63b13814746019802d0b261814284517fa2be44ac4ec89a9006600b40098011001e00c4194917f138247644c687810b260a1c707850306161ce4129517f80260044007917f0bfa18044c689a10f0247428bfc381065a266c4c9802310d6219c7378e671f4e0fec3d4919d138a1ed48bf51d987020cb42fb886b10ce1ea48ce89c522c21d548b7834b1ed5467601980310eee1c6a8afc25513520e041968f9f078644ac4ec843b0026004400789e5080a46744c588b70bf603748bb915f0c6e192c4e08c810b5e16cc1a88e671f4e0b3417f893512b60ffc031816f0d62475e09384e10b01457e06e85fb1336264c00980110046003c440884d0f521f044e289cd0dc6211c2cb802122be32843e4870519e60d3c1038fdb1ec623748eb8cbea2bf00cc01680130022003c3a387550e92457c4c642ff9336264c0118f6311da078c0f284331ca639a417f51d7809e05bc09351d581ba17ec4cd80231aa216c40bb8537239f0ffc46b8936a38321344e2519d87623e7c82bc40518b322dc62c4f9f935244ac4ec802f005a004c008800f135a0cd421691c1239e277c82b838113423e7c4e081d7233a26941d88d8b0275467600780110026279442689c520ae26844ec89df07023e7c4e081d7117210b419a899b1326008c3ab820d22ca0d441b283631ed6039c1118847233a1b944da909b091a3f348e9c53b0e154596019802f005a004c008800f0bb617842fb813d004226342c991650a0147461d891489f3f10b44cd899300462fdc732888917f23e7a82bc0130022003c4ef89e513b221344e280dd071a10b419a899b1326008c1a88ed111122fe41b2836303c6067473480e916862de482b51cf801e004400991c1239b21244f251cb876a40d28e4c0130022003c30386150c2226e44c589b5238b123488751c1935a44ac4d491c113b247141f5842d1336264c65888891da2471e5fc836b0de540d6017802d20694716017802d06f20dfc1c089a113a2470e30a9034a38326b47f989c0a25744ac8dfc8ad112546f62ae91bb88ce14328dcc2b3014146de4518892a36b198c80851b381ea16fa8d8cff313c946b60af91ad0c6946be0af8630a35b1e741ee51ab809e048a8a2c15f12e144ae8a2912b235322b444a51a7865a37928d2c40507a9468e42689e4a343212c4e84f958026004400786370c5a25c220dc41b1f29451e0738109228d39962188e64a33f0e64640519d805e00b40eb86130279466e2f08d18a33314c42998d20a32f4654222817102da34628cac17702e634628c9c665110d46461038fdaa31f1e844c8518d901602828c5c23f06e946263049187980e25c28c2c4191359460e10783f1069946061678b66a2ff2d948becb4322f710cc7348888a2b73e9c443888b1336264c011888505fa37ec8ad86aaa2f30acc3d05177801e00440098970a2eb2fe4469411d835e039c017802d0bb6047409e89a0a2e7108c1b151718b761764010516f8df2219a8b6c3791336264c00980110046003c1d8898b21f6037465f8351040e3d8c42386fd0b6145ae7bf820d22d316ac1a851678eae36728b2c5cd0db9458e3f68fe88df3211c37c85aca2c30d4438085b2a2bf27247f484c71026140a8aec58103721ac28adc19116cd36761068d9ca29300b40189148a2b3164c28451578eae45561068704a237446c44a5153a26a00828a8c88b17f21bca8a7c0e7035e04ea8a6c1af0889452e481903ca2930ca414651479a5e26e28a2c7fd0ff60282895c0130022003c89551438e761d043fc824ca2831b943738b60a27f166c2cc8b58a27b19746c889d8a277004c008800f0ece1dfc89cc9891ad225e289bc22b04c944d6017802d203944ce3db86e50dce2d6a898c5970bc634aa897c7c10f3d44b62ee8c8aa2571a344b851298e5a03bc7a3512781be4496247848716b5) (ReplayFast.packedGroup 6 0x10f44d0822d0c2a0bfc038806f1fba279420b843d134226a417f89b108460fd48c0c37b005e00b47fe914da29a04f27eec84904593f0620f822706c51bde1fa8442845b26a42da869f087a268419682ff13620dec0098011001e277c37b8613136a08b44ec8fdd1f1a468c8c0841f1ca6111c0e0890b121a237c7e051a3865a0dec21080f506c9460617f89b113520dec19680130022003c4ef85e10b6a10f44d086f70c2608b44ec8fdd1f1a26d42cb899b1326460446e8b43095616f42e0855701e6138c273848d091211fc02589c523820d341fa91a2a383266c4c98023202f082480b518185fe26c44d4837b065a004c008800f13be17842da843d13421bdc309822d13b23f747c689b50b2e266c4c980231f82236c46f88ed095616f42e0855701e6138c244847f11ca2dac1f8820506993e361f98f8c9f8317842cb899b00260044011800f1f820fd41f889e516ca12242d880d7069621dc8e04fdd936a004c3a3874f13921fd439d84d10d0222ac4484fc18bc20d3c1a680d71336264c0118fc116d60804102804b1fb93f064cd802308fe129c69084e309ca14cc8f5804a8bd3264c011836103c617a2116c43d13421bdc30989b50026004400789df0bc2165c4d4869f065a0bfc4d8837b1336264c2118365232e03d48ef822d088a110c0e08e531f8108b64d485970bc20bfc4d8837b23be003c00880130846465c196836501ea46044f280f31336264c01183f1045a2d0c5b284890b620d2c42689c50eaa2de45ca51df8cd212ac2de422d85fe26c41f8800f0022004c4d4837b0bc2108c8cb832d06ca03d48c089e501e60d8c21e899b1326008c7298e69045a111c44681c10b762424485884d16c22d944e284830eaa477a8c0c2ff136226a4211832d06f6266c4c9802307ea22245a88c85069a2fe4734864323013f765b291991fb947ce0d7813c995b0dec20c8caca30b0c24050880505713ff64d485b5065a0bfc4d8837b0026004400780e7022a069c1b284191d3b0f5c4b946f78026004400789a90b6a10f44d0832d05fe26c41bd807100de00bc01686f7138a21344f2841707ea3a7409e80e7022a069c1b283d723093a7621e89a105fe26c44d4837b00e201bc0098011001e06bc0e684450832108c4b989d907ae0f540b286771136225418486cd05723a7405046f785fe10f44d085b51ffa0eec0098011001e277c8f986f6a3eb1b9446646f78bc226a419682ff13620dec37b834d06a20fc41f980d710ee456424689b490ef266c4c980231a421c2c43b8706a3e7004c008800f0eaa47c68ac898c8def26a419685970dee211a8acc033005a1e048ac51ef91ae258c32346f7840e083c2f082550b2e10f44cd8993006600b400980110046003c37e86e10dca1bdc2d889c901be035c5b58b6111ba32fc025919909d226343b891589ffb00bc016800f028205140d18114887b26a419682ff13620dec0098011001e10f48d089e48bd334cc5b5443d85fe26c44d4837b002600440078ffd13be17a44e091ef01ba17ec8f88423087a276409088a101e2300401051f1909a27144d4832d01ba0bfc4d8837b002600440078ffd13be17a44e08351041a26942fd8117077a00b4018836506c6039c078822100420a241418747061e111c08d89710ce6301c2ec8605094a3fac4da5175a2ea222a8f7c32d190117a60098011001e3ff44ef89a905fe045c1de832d13620dec01680310c0206f42f48363088e0884187828312f2096c6c4c0dd024d17a617f89b11352107c4cd89930842004c008800f1ffa277c6c488e10c0206f4358855711ce25a421185e90ce136260078011002626a417f89b1083225cc21189d90842107c196837b1336264c01180730c6e17a464086390c7a00841ef83f112e22d9434383d5168618b444d85531b1117a64d480f10bd20bfc4d881bd06f636c28f6c3f121ed479e09081af0db146861fa8c809ffb0bfc4d8800f0022004c42489e507ea26a4196837b190137062fc8dc085ff004c008800f05fe27447fe91cca2e3181c2e94ffd9ffa271417f91a09ffb0bfc4e889a922e226841da91e5136a3ff489589a4a39718548e54ffd891a0cb44cd899300460df41068759172a34f47bf86e70dca037c06b8ffca3cb0ed430b917f917a401a8b8c9a905fe27447cf89a5076644ae3bf91489f3f03741068b969dab3f6c5a14939849a1cf237cc7ab1da90bfe7cf89a900e200cc0098011001e00c417f89790df2271449c89e522e21d1c3ad87510e3626344e487a90f7e44ac3fc82b91c9e21a2895c03100661c6c3df8f9f225601bc009801100e6003c39d873d1756131412683030a4e026c1838e0f0d360f7432d862d02c945c64d4912b13b23e7c0098011001e0bfc4bc86f9138a24e44f28381065a266c4c98033004600c48b5917f0e3647944c4822b06ce0d8c67e8433132245c43ed87e70f422d0c1478775136a17dc8f386ed0dd62dac06b8fb306a2190c32291eb84122d928f3c9930046211c7ed820103e545c607380130022003c443872f0cba12948b851e5806226a489589d91f3e004c008800f05fe25e437c89c5006624e44f2917f0ec21c6a8edc3df0c6e21aa8bfc32d070245ac4cd899300260044011800f0f52219c43486370c8619141fd8cbf12e21efc4e6917f1cd247663f188eca2ff266c4c9801300e6)) (q (ReplayFast.packedGroup 6 0xf0274ec9b5005e00b44dc861f0c32165c25781d71b2a1702729c11d074a1ddc8a44e378bb6004c008800f13723adc2f791dd13410bb617c82ec9bdf07b40f1834c85db0bb42214daf8672166c4234cbb8aaa160a61dc1bd11c226a635885570b01244e2468ca1108216c244ec4af0b0117a6315879e85ff06bc65d4257890e16b2116c62b0f45047608e89b9045a270412b89d905fe26c461f89a88973108c258c32d06f630ea21ec7270b79095e17f822d001e004c008825712e612c425c843d134200bc01685e9027a217409d45e98962003c08e89b905fe01c40378ec91ffa227444a44b980e201bc0ee81a1231a446a258c00f0026004412b82ff136208b44e089df135204744dc85e706f612c44898daf065a266c4c980230b2e3e346f783671a5a170425c90391d3a451406b8d210bd212248f6834c9bdf04744dc8597001e004c008825712e60bfc4d8822d1382277c4d485e706f612c44898daf234610f44d0832d1336264c037802f005a008c07380f306c204f471b81af03ba06846f786ab07ae2d0c1ef911d1ee1244e4d4822d087a268419682ff13620dec037802f005a0d940738913027936be4d4843d13420cb417f89b106f600bc016841f1ca6407c22380e723e512c64d4811d137208b44e080130022003c4ef82ff13620dec21e89a1065a12c412a83bb1b5e3f0417f89b113520dec196811d137208b44e085e719c23e348d1800f0026004412b89731336264c0118b431f423dc45b28009044646641b183671c6e1aa26d7c5970bce00bc016865f1bde453c6974ce187e23ce2258c11d045a18644d489b91382004c008800f13be179c17f89b106f60cb44d284b1083e394c1b1844304623382258c9a505fe26c44d4837b065a04744dc822d1382004c008800f13be179c7c68619234647ec1b2836301e647f425881e3045e0d34670c9c907ea2794670865d1b5d33862cb85bd094a46c2258c5970bce266c4c980231f42197c2de91130962338411a51fd87e20d34163c2c7088547ee08e822d0c32136c17f89b113520dec19689b91382004c008800f13be179c2cb91a304ae25cc4cd8993004612e407983611c6e16f425291b11312444c2cb86ed108d46c64e08033005a004c008800f0ee2140c2bd86a90c7627944b88daf0d1a1a2c40480a1230309043a14e378bce266c4c9807100260044007865d0b7640e44b891451a4238dc4e4889b1012202c3ff815f05720f7271bc993004638dc376846b16d538de71b873089730bfc4d889a906f60cb408e89b9045a27042f38f8d0b2e468c4cd899300460d9c69685c12072197c48188f1029a2e8406291451a4211945be84b8a28b266c01186a51ee20fc488eccdd06993a762f3899b00460d3c8fe8d18818b035c0624913835e07740d08e9c881f0fcc0dd844484af095c17f807100de0f0c20789b107c226a420c811d137210f48c089a084af08b44e080130022003c12b88492361095e17f89b113520dec1f08dd1023a26e420c8bfb03c608848d1832d1f1a08b44e085dd0b2e266c4c9802d00260044011800f0062277c30c8443061e0b1c72982571f42269432f82870b7a1dc425a8988823b0bfc4d889a9023a26b420c83e1195a06bc489411d80260044007911d228a447417f89b1135201c403783d707be105c08e842313b21a448c2411d85fe10f4116911d136226a41bd832d13820d3c06b834d031a16d44cd80231d3a0d9422181af01f20b1c08e8f7111f53a7617f89b113520dec0098011001e111465683df1d39447617f89b1135244744ec8423045a01bc0ee843d13420cb41bd802f005a0d94073813d05fe26c44d48423045a27042da843d06f6399c4448bf923f60bfc4d889a906f60cb47348423045a270421e899b1326008c78d8b4301ae3dc41f8834ea3fb0fc47b851fb8b6a0cb44cd89930bb63ecc7338889229b2fe478d511d80260044007911d229946361eb889d913a105a8c4c915042145368a69185913e22527d1c55f0e51244e2da822d138210f44d4832d05fe26c41bd899b00460d941a6834f088a110c08e82c7016e06d47b888fb01f1047611689c105fe26c44d4837b088a06d422185b5087a26841968993005e00b401180e7023a04f409d860f0c1a0eec4da82551f6603e447d834d06c6244c16381e31f4608428a6c2ff045a27044d880130022003c4f28fdd8c7632126c5c32d06f60d92116c07100de0bfc7ee8417229a27640078013002208b4010867d087a26848c491851b152026404918ca30b0bfc4d889a900e2004c008800f083225cc1ea918511354626304802f005a0734083813c9b17003c0098011045a008417f89b1087a268430489a9065a0dec4b88d8b180d453617f89b1001e00440098fdd13ca0fd421e89a1045a008430489a9065a0dec017802d08460d94073914c9fbb0bfc4d889a91fba2764211832d06f6362c8c451f9860e1e828c4c43d1342003c0098011045a462401051f785661e9a7eec00f0026004411680210cfa228444a422d845a21247ee51eb85660f727eec22d1fba276445382ff00e201bc0098011001e279420b91eb05fe26c44d4806f00260044007841912e622541eb86771df547ae17f89b107ea08b47ee89d9114e003c21e89a10b6a18544d4837b005e00b422281af027a3b2464286370db13f760098011001e) (ReplayFast.packedGroup 6 0x26d42418073138a004c008800f2452274445e8861091a44ac4e091cb0c0e48b64c58be9137144ae03989c5090612340078011002621244f2912b12f2463431d85ad00e62714008800f002621142cb908b004248044d05229890648a48a489a4a45326d48c68073138a1d542469228a4571f74444522980e6271410680130022003c7bf8707206e1ea437189c913221fb47bc873d094a08842718265244f15ec901c30f1071446e24086e50e0d401e4c98023066636d61988b6091670c3c22144838906004c008800f11660084803898d23a227044d8918d023a36d41b850078906004c008800f200e277c4d8918d00e6271408e802d00621d5424691c9134a0a2412189890dc232845ca8207041e484c06e911b134122ce008800f002600c4241900713be01cc4e289b1231a04740168597240626d43aa91c9134a0a241218989095e22ca901d0070b2e120c08e9203094a489662185c0a407004c008800f13be16d408e8033005e00b428185050b26162430e9203138204ec0738105228e3f1c050865d13b2488e3fe889a916701cc4e2811d0b8237a407388b2a44320cc146521f8b1620d290ecfc7137136d608e80130022003c07381091b6a262a90dc1bd0241485e43487ab1399483e2ac8582890746340098011001e1d1c03989c51362264c011920f134a1e043b589b5131212343708703172a0b3c103921301ae037406f92170a6a14ec24184e916c2486646d804aa42f266c4c9802316ca32fc46e921596c2012c25484e4a427266c4c980230b6216cc4228f630a7648467c68cbea41f1d1c03989c51336264c00980110046003c10691c9131a1da44c488c7206e123c24391cd06660cc45b088cd1e2e0d541f883f311c93c5e03989c5090e123c106899b1326008c06e916d1e2e0b2c13651cd80e62714106899b1326008c1a88ce101ba3c5a8e4c073138a08344cd8993004612345ca8fcd1efe210442186e70dca14ec2d88f8d19c24262803d1cd138222ec8e689c10026004400791c9131a184480351c9a39a270403989c5239201cc4e2848d22762182906c63b1bd5482e0738120a41318ec90451cd8022003c00991cd1fba26c2904d1a1240f21146445205884e2d9a901c11d02560dc2900c11d0c1e44d288dc11d06e2039c08489b90b2e365a404c0111012446a8ffc577014147b624691b98c7634828c6c011001e004c8c689d100e627148dc8979071e0e5410689ed134247348e589c100e627148f2863b1f9a26d28dcc11d231a27441bc836f06e21dfc11f8011001e004c1bc8073138a04748a489b107222684424810513ca02845a887a90f5626444b8918f8a421fc43cf491b8ede246a8c6d18f231a27041cc89a123da47fa729ce53237147fe1bc8011001e004c1cb89a523f6211419f85af0c7631644f251ed873226841bc80130022003c1cb89a523da279420289ad065e47ee03989c5023a004c008800f1c160dc44c481090dc226e48f9c597108d47b61ef91c18c7621aa8c6c85106f2004c008800f238226241c9918d13d9477608486090ba947061bc811d005a00c48e089b1073a26943b58243051147061bc8397134a1dac8a4519d8b2e17028c7c3931361463674e839913153a7608e802d213e40d43098e9ca28b184c81a511d8c5a3ff62bb879e9ca72014345889a84d306440c9888a80e7004c008800f1096277c08e8033006245144c480731372165c2f082691362463438d919d0e8e1dd44da84af0b82039c1bb8013001e00444c48221049e0c2c39683070dd2463a1acc89b102e2252134c0130022003c42589df00e626e48a28597109a279408e8e5304d2270431d8c8913420e9c1b8836f228e093c32e866106b22762134c8c10026003c00891451312212c4ef8e5312f21d4403989b90bc23ff42cb811d223a26d425785c101ce0dc41bb83a70442093c181898b0e5a09a44219064a23b004c008800f00e6451442689e500e200cc01680310b261dd4281871b09b21ea43df809f223901ce0398ffd80260044007884b13be0e4c1cb89ed1ca62692039c0130022003c7fe89c100e625c27fec0130022003c8ee89ed1ca625e47fe884d13ca047401980311cde18ec4338fb30f521c6c3ba89b523823cfc4d051c1801e0044009884d13ca18ec06e8c890b6621142cc848923820d42039c0130022003c8ee89ed1ca625e47fe884d13ca0474019802d00e600c4460909f0ce6262c06e91ed0e3647443d487bf136a219c62b8637035e18b436d858b0a4d47b6008800f002600b408e909f1316037472989791ffa45143ba89b50092048c07385d909a6027c1278376a3bb3ff4009800f002221344f2811d006600c41fa918d0e3646743ba8979136a2d44642853b0c8a18ec4e089712362262c06e90650e260d5442291c108fe16c28d8c1090c12301a8c6c00f0022004c42689e5229f1ea45a84ffd80260044007884b1ffa277a8a2c011001e004c42689e5006200cc3b0871b0f7e1ea403891450ff244728a2c00f0022004c42689e5006200cc38d87a9023a01c439e824b223b0ae4434800f0022004c42689e507be0fac1ea8972a2370c2c12750ad874e40e60eb845684d30f7c08e80130022003c856845d131606bc0248127024a0d2c073826904420dda7fec5f70be626344e0877523a13f0619988469e730dbc1bb8eb78212))) (q (q (ReplayFast.packedGroup 6 0x20843a1422d8906463403989c5023a004c008800f045a26c478b82550756262c06e9145200e0d440078013002204742418f17045a26c41d689df0756262c03989c5231a095406e9145200e3e348d087490dc2266c4c98023040e3ef48ad92130e05456e03989c51336008c247848d16ca235c46e8963009e049c0de8646a00f037403989c51336008c42285b1091e1234243900711b632fc02781b7024d45264cd8993004632fc5b28b6111ba03ac8d5514587e2083c1aa513f8d12174a89ec4d30bb1437607383769fe30c4c105826484b7049412d84469f2b1d34257848d1fe12fae03989c5041a004c008800f10922fac4f24f17823a004c008800f12f208b44d88483231a3c5c4e883af1f293c5e03989c5002600440078979041a1d3411689b10dc246348ab9037239226b429c84871e2e401c8e64f95931603744d6c073138a0834463903706aa0d4416883f310ef01cc4e2899b004614e4404c487200e32fa116c0130022003c4b8843b002600440078483023a0ea44ef83a7131601cc4e283a512f20834370918d22ae437411680dd06a20d54422832f23a908b6007801300222024010918d090604741d2897900e627141d489df0dc2455c3d4871d14221eac4b9899110ee26b415987f31f2a08b41ee49ad823a003c009801109060e9440480210e3a093c4d6913b821e0dda7cac11d074a0ea403982b30fe60c84186883710760db45e98784935b047400780130022120c1d2897900e627141d489df0dc2455c3d589910f52463c0504877823a003c009801109060e944bc8073138a0ea44ef918d142225cc37091570f5626443a48809004226b44ec83a71316083421d90dd206e14e4460844f13820f541eb82b302be02842a986850a4221dc7ca866722b526b64d68687235126b603989c5041a40dc29c80130022003c4d689e50f5626444dac8ad1ce926b603989c5041a40dc370899b132601bc011800f1b2246dc77d87db17c61ca483a89ad08ca426a404c0130022003c241811d074a0e9c2da89b513b225c4404868d2351202608e800f02260ddc40491be936b004c008800f090604741d4843b074e262c1d2918d200226d443b80ef1a5926d60098011001e120c08e83a9231a0e941d3898b087619a4335887780e627140098011001e277c370897922ae08343a4811d06ae266c4c9887721ba26d43958889045230d286ec2d1218303741aa49b59336264c3f48b4312461f7403989c5041a40dc29c80231eae1eec1fe80d906a921de44180130022003c4ef8073138a1d244bc899b1326008c02b8cc71ede3d5c4444483890604744da89d906e20dbc43b88ad112622540d5880890ef120c8608876936b21dc24189b521831e048a449b5802600440078979136a21dc241843b231a01cc4e2811d21821df43b489df13121b848ab87a906de088412790dd06160c0c4e088c10b2620ea895d1f9049d43064da8877090610ec8c6811d0026004400790c123ca277c1b7822121ba45144e050c1936a21dc241843b231a01cc4e2811d00260044007837106de039c11090c113be1d5c10690dd04ca270418791d11182044c890c1cf08bd437603989c50eae266c011820d22ca43ec737826511d224bc18b82f105de2222860d17f0c22182c90e89c09d3b18ec69d49b58906463403989c50026004400789e51d3a26d44c590c1135a0cbc8a4908b12f1430624189b5023a0dc45f18405034e430470f913a9d3b120c8c689b521ba2704890806f03b63a74009800f0022262c08e836f227a44ac4d6513d880a44ee45b845aa2570cbc7db8c8104ee35ca890c4831d3a276408e837101ce043c90e4e9d823a364474e90e983560dc286ec483117246344da8073138a00440078013023a43040e7836f08b6117c1ef840504ee26b47c08978a183003c43b811d218218140898370a183120c45c8013001e00444c58877231a047486e837101ce037486091e6a1bb0474019802d001e0dc41b781130b9a19ec28080a10d7e0c0c22f49b590ee120c08e91211d3a45144da4e9d823a3644451836f11260c2c8ff49b5938204744ec837101ce042490e4877890601cc4e2811d005e00b40098011001e26d489587472276277c24690dd1372348443b89c10c3244fc31d89a113ca050407391471f8e44f243bc073138a004c008800f2276463489590dd1372120c8748e9d139221dc4f2918707be10144d6832f1f0247ec4d24877890626d43a38877230f439c08e487780e6271424685970b620044007801301ae34840ba811d07be21a470587b712f2083443b50e980e627144da848d00260044007922d21bb26d4895874700260044007913b13be120c21d811d245244d44c590e913b244fc4e085b50026004400790dd01ce461a89fc073138a12344cd89930046037448985b30b6214ec31e8841227e2e52874c013001e00444c5811d00de0dc41b7810f21d227040ed923113ca228c449845f04ee2022918c073138a18ec917c0dd1b8148a64da912b0e8e004c008800f2276277c241811d06e2039c084898b0c461a7c91490e913b148a62da8483087643728fcc30b23f1437603989c5091a463408e83571336008c06e89130b6616c4090853b1082166c1348171172a43741078b64905f116c4178456a27744ac4da8073138a123489d51cb841a34f44218b94a257) (ReplayFast.packedGroup 6 0x29043308a450bd229042f392288bd317a43595229910616d404780930d3648a2918c6311bad48b62c086aea453024404780930b2e16f46c68413243b18b46eb51b58cc2277405189991bf6219c684900117ee1edc3da87e9236a2d9a6a6c507221614222f4c8c10b6a17a445a8a548bd328c444180b3015e023c03580690126218c1fa8b51190a33ac20b87a90c6e293436b865d0d3a221c44587db0bd2353290bc08d123e08ca909c329106d16e642285b8a40317dc69351ff95222af464d8ab6a3f70ad43d251f985fa19847e38597033616f42b08c78a253420c2de85c30fce21042ce859f225147c623f85ab06aa0d3c16781e706662d6a8f3c68902ba18c28eac54f031601ea8e8c7f70cf615e28e6c76b2397090439e4cfb8f6a33ea8e4c3eb07f610dc47c8cbea36f3d0c35486ab0afa05bc5b3518d914645e64058892a2ef28a400b8015003227a28acc8b7065220fa8a9c86b0d4a11128a3c88917f209a41788b42922717dc48951358b26230436f50fd8e7a1cec2608249008942e66d783371199426629c906980ce25f43dc50358df6440a80ec5dd13a13fd65108017003200544c54fe5865a30527e2c32d06f60d8a4e8c1bb0c7a1aaa450c8a113a13e2623290689dff0f7c224400f801e43f277dc00f21713bb60078ff48f8f003c3e34eeb801e3f12773c00f1f113b360078eec9d03003c77f4097801e025a729c00f1d9938de0078eea812b003c04a4041801e010204cc00f0131010e00780429c5f003c7734045801e011250cc00f1431309e0078c269be3003c6f84e0d801e383270bc00f1d0131ae0078c6a980b003c6024bc5801e2f1259fc00f167d01ee007807a8a87003c2a147cb801e1f2a691c59717d70cb44234b5981ba06f40199145024e3f9446e804e93b3213452a49d1816602bc69149cd82fa058a4e4c2d7056d27160c0845c938306140ed49b9870235aa4d8c3d103d608d24d6c48f090e2d624cdc7ed0e7d16a65d484b30a1e11ca241c6e10b52120c4c9899a934b164c3b48502934317042af85be89072e4c4fc848293373d1c5a1826505962d924c9c2291f961caa43bc0ef0b7e064c09047438b7e0bfc09045a98416120e1018b5a845b165c2d8820d0066121c1a8835510860ccc8ca8705119a0b44472411d81ba0e641aa81fd1c5d02860078043008201ce196807186ee27a2019c20706620d42018c3a506e900be0788120805b037440440238c2245fa009c10f06e100463bf8860801f008c2ed80130022003c0188379005a274401789a100e202844c689c1206a26c41c79159134900be01785e3137100be01689d106f2176c0098011001e48044c5807101420e541c8898d1382269470b89ec805b0de42ed811d005e00b40098011001e0e4c1cb839913da26944d0901d1c6d00c601185db023a00cc017802d00260044007803113be17dc2fd85f30bc226344d089c10042042409e80731392131c2eb86bf0a0101ce03989c500260044007803113be008c2fd89a1023a176c2f08021226a0eac4bc820d005a17cc4e0909f136226b42d490368063008c2ed811d0026004400780a1138200c44d283ad00e247c2050c11d0026004400785f50bba268401083af240100c601185db00260044007803111762184038877d131901c62ed811d0026004400785f90bbe454c4d04031823a004c008800f075e0ea44c589b101ba2faa011c073138a04740098011001e4634241803113420ebc1d583a713be25e44d8820d0eae008c4e686e322ae1ebc03989c50e0e1d0c7b580df10ee211a011c00f0026004403989c5023a120c01889a1075625e410683a713620ebc4ef918d19a225cc11689c900e245dc72987a91d3601bc01180a080df200c8bc4023845a272408e80311342004c0078011231a120c1d389b1075e277c03989c5075625e43ab91c9131a3f3c4dc806f13b2083466889731336264c011818d020a057c1bb83d7035a08841ef81af039a3fc4132835513820c4406f86611e1d394e03989c50eae08344cd899300461c1438588430dce1b94670834d06a20fcc247909880e3003c009801112e219740098011001e0474241803113420ebc4ef8073138a0eac4bc820d074e26c48c6875719a225cc11689c900e20f7c1aa834d1086455c383914701be21dc1bb82211fe101c60098011001e0f541eb82b3035218ac05088010f3e1ea45a887c113c901be0078013002201cc4e2811d090600c44d083ab12f208341d389b1075e277c6688973045a2724038806f0fea2f6c44d889f13ca105c1fa83d507ae3bec0d48e53242d46ae3ff8892a30f1edc8adc3f710d145263f6879ea00f069c0894fbd90261b6a78bc76b181d00c603989c50906463408e80130022003c06e803113da0ea41d289df12f21d5c106835106aa210c422832f0e0a16bc168886523a900c606e8073138a46348a2803090131d648e5403181ba01cc4e2918d006208343a1c073138a266c011835106aa21141f985b1091e2022018c22d1392120c8c6811d0026004400789a5075a277c4d280dd00e627144cd8033005a004c0088023001e401c1a88f8d040e00c4247848d090e2d944c6914911ba1dc4010804f098e049c28281bd0c0a2702018c11d048601cc4e28033005a004c008800f006216c490988410b2e1c0c65080210e8e263426382870a06)) (q (ReplayFast.packedGroup 6 0x35545284d6592fe28c46788a590122023c04985db0d6622fc528923f23e1350651c87330c12492a4bfc8a114aa06c46b285db0c12184c51c8a350b2e34fc6c6897e9a7f0fe4610c64510d525fe0d88d650c1228e42ed859719e229644508a551a8229445fa8d3f022e1a7c4ee80a3133238fc61088d716ca23b4487925f24ba07044448a4905e2111c1ce8387144a25fc5144c2187ee27740518bf510d223b43db87b3084a2914526888918421fa45244e3f836235943098a350c1228e42ed8cf114b235045288d3f1142295408b869f0146266446d890912b632fc0e08dcf073a0e1c512804b145238fc524897f8ed625fa71fc74f095e483c2734dcf87ee21a416584489b1b190c24485ac9acb33c452c8d4114a2024404780931aab17a439991f09a7f33c452c84271a82294469f888a9a8302bc0d8861519e2296464680b30dae197406383af1b9d031e05780ad00d205140a180c701c534fe6788a590362024404780930cd628e43998dd70c124932678c8ab19e112c6258873c9a5702bc05685e11b1a34642e080cf01ce04f2678cd41209a06c43598613146a165c2ed8cf11a5635545244d2b99e206c43598613146a34ac69f4d419142295405980af0c6e38fc36d4d3f816202cc41d87a91bbe1c345224d2b83621acc3098a35209a12bc67887470fb635dc3944cf1a09a06c4359861514a2184c51a80b3016220f43ed87f51aee29242578c9d8e9e1ca264cc0b301621fd46b241b1836233c451085e3016602bc64c8d3f0db5326664c81b10d6633c42da80b3016202bc64e86db0cba221c3ed883b107a1ea4695861f0ed21e043ba8a49144a231c5224d2b99e228842f186110ee61dfc3b38a35148a28947ca8a48993b3504678425b83f20f7211ac385065a49420d8c1b1117629420d8ca2103620e7c64e41b19142295492986430c8a33c42cb8a210bc61a7c4ee80a3133243f451480f11a5617044d09267193a0fdc0338cbf11ca25bc8828843217212cc0d88087083e19bc5da83688363028c4ee8999197e441419b88e9123e2d9487b8b4306d206c412d8234a4cf03c44d08d2b1142295434f8869193a028c4cc92670596019c5b2896f24d219bc0d8926b88421112934c9dd0146108c8a38444a4cf27740518443083e108c210926591b225bc33750fd99e228842f1859721fa2fd44558a58a1fb22ac67888a114aa28842f188c11462214404780910126494c6eb86370b2e16d44ee80a314b217a493086bb0c3e499492f925d1686222452482f10fb61da422190fd07ca2ddc51652659442228452a88c11462494c3218645014626645b283f710d2498e16790c0a4c303bc33585bea007158c801525f93ba028c2128427168549764ee80a320022d0c92dc42524af1fa4444525399e234ec5104cf1816602bc048808f012628e43998cf114a2181c92551f1a49a375a678c733147202cc0578091011e024c92b8cf1146a230451092531142295451885fb13ba028c4cc83f5249232145a884890c8a47c2678c733147202cc0578cf0a4b32d4451852578c0a492a08ec3f5023949561f28868a4a70e6451048a1916a2282928c42316e93356291862c9143228435987c1119d2cde3b28b369143494466a8091011e024c450525194b2335405980af0db619740588d66a49b02cc057924d0dad493e6078a24a49b19cc2f48a38a49748dc36b4dcf987228a26a3c3871a8e0e7c6e752498732491e64080dd185549161658442a48705dc1a7427986ee09e41b8524182c20f6a91fc5e10e6548f63d58704a477123451a52378ce6375a91ac16d213b42742c04e3f8122023c049863b1c7e2902918c5eb1921487632e921ca36b05843194d7b816602c43d487ab1af542c605880af08b922864508dd6a09b28e433e90b09c7f19dc6eb41158bce16d405780ad0122023c04985970c7616bc067813d01ce04542df80cb0cba48c26c9c5e12339352e8a78a548bd317842f4497f816202b412183ab051517a66a585e914921d844bf4d49866241324bfc97f148a364c51a80e7091a35226a5c5e91492352c8da88870fb646d42cb8e3f0b79352e4bf80e70c6e02bc0568d4a9a9302bc05685971a9216c24bfd2370b2e48d46c98a350bd229244ee80b1015a028c048808f1332024c44386690cc246d42e08dd7148218dc4bf864b0b5a295423e848910ce21ac44487a907be0b448ca90f708661c6c1f18425145228b451883d518ee280291bd2350bd248da91cc1450286031c08a52378fb6165c5248e3f0b8138d62528e35110d48d62f48a490ec217a44bf91b51a5d34f61cb8d3c9b2717a452487691b2602cc056806d2467141c284922988ea12828dac0b3015e197433086d71481364e2f48a49016602b43b185070a12129423e8597016602bc2de865d0cc2290436b86370b5917a62da80b3015a48d491985e10bd2364c51a85970b7a12943ba85069b27277405980b1014626642578c910b86420c420859f0b3a1f6c3ee87e711161cb4526819b0f7e3d1c6c988388bd3178452292290bd218dc1488a41236a2952919c5b5246648d638e80b3015a024c3a3874f1a9a28d2919c6611482023c04880931bae02bc32e80b30dae165c2f0864b14aa18dc334866b13ba028c4cc85ad08fa36342d7886710d605cc29c82d116ca2d0c5d9c7e917661cba914ca450bd2) (q (ReplayFast.packedGroup 6 0x6c452087670e761294665489d887e06c452086610b6a02cc05680930e3a27d451a86170efa188688a910b0a0d17a60d88a410bba0d5c0d88a410bea35c221fc1b1148229442f981b11482294421f8a49110610ec65c87db0fba293482687e90fce217c1ab89dd014625b451c86610bd2337467786af113a045c31084db0b02256c6a588ec913b06c4520896d14721984528843f1492217c1ab8cb90fce1fa4441843b0fb61f74526904d19ba33bc357889d1a97109c5fb489d93ba028c47888d911fa258444e902c99df1d240d88a4113ba028c4cc81bb037a06d447888ed11fa32fc8168727095e28d43c08a25073a3fc266ec1b11482165c78a496d83622904528843f14921d24370896d144206f46ba870319ba14dc7ba4cdd83622904528843f14921d244b68a21073e06f46ba8b9319ba32e43f487e713ba028c4cc8d4b0cce221404688ed088e11144978cbf062a05cc6774d4b83622904528843f14921d244b68a21073e06f46ba8b9319ba32e43f487e713ba028c4cc8db31a9632fa6d9c43f14921b840d88a4114a21d246ba870312da28841cf8cb90fd21f9c4ee80a31eaa1f340de86af2046475a6bac1b11482294421f8a4912da28840de839f19721fa43f387dd0fb610ec44189dd016602c405187a91a0620ec46188631a8e1eec4bb8d4b9eaa23b26a3c2cb05a21122681c53b0a6a1ac24b6ccb9087e29243ee8a5110be04246818d4712d9340e42f810903622904528843f14921d2465c87e90fce1b8405189990c1a28d468d8ca1204a0b3c442925f13a23d845b2496d8dc202bc05680a3133204f40a180cf07564514512820d22ae40dc1aa853907e60fd47a9443f94a232e43ed885f0876220c6818d4b147210fc6a38d1d12da1f94526904d0ed636cc5124d1d836217cc520496d9a9628e4528843f1a8e06c4520885f13ba028c4b6888b17f21974333808d125e3d2c2e985cf1442039c26381bd024a28d422384450092308e164831492db352c51c8a51083a28b42138cb9110a06c4520885f0fb6340c38e89dd014626644e8896d1aea28d42468f61184623644768987197e0b3c7398ca0984715f4777496d92da3fa451a496d8122023c049848d172a3e7442086e30f5216c452680cf1bae1e843cf82b50a4625b4882810d019910fe6a58a3903622904528885f19721f6c68189dd014626642ed8d75146a308c51081091a3a4094442842713a20dc41bb8379075608845128ff1041a3c3c21f8264a04b12340d88a4113ba028c4cc9025122616cc2d8863d1082222c5fc8b950cce0b3c7dd5025891a06c4520885f13ba02bc05680a31332033c09d83ab144a083406b870722361b9c4458bf9119a199c4784d1d94a2217c65c87db1a0610ec4418d1d0ed628941ce8db3841a3f2a611ca511a9628e46ba8a350bb606c4520885f19721f6c1ab843b110606f41cf8d1d0ed628940248127024a02dc7aa8fc71b6610946114fc78cca40927aac1b114823cc63338427111536ce4ee80a31ea935d665c87db1fd1352e52885e9036216d465c87db0876220c68e87690c31347682688ce9a071d1c3ab924e9973217c6a58747167228e465c8a510eae1d242f48a25149235d46074b398e8e1bd40358b3914a23474524874d144a0eb46818d5fa41e087268ecb3914a234746af8a250eb228d259cc7470eae1d243aa8a2514922ce451a4d4b8362290468488870362290442f8889083a28b465c8a5114721ccc048808f012619746eb86310c5a05846a580e7021228843008db29c331b843954d4b8bb20ddc252847904421cbc4b68e011491333e1c89208997306c45208849191b3f7452a48b18bba3f1a42fc85f1c3121c6370874d170d217e3ed86f510be0a444388a290122220c04781b10126375c45886e31872293432e862d0c62148c8f887a110fa3edc66748b19162292442f87db109229444388a25016602c48ab87a9197220e2458ca2910e22894211822b1f89217e51484230362290421d8883016602c4048808f012622c46d288391076230c42f8c8d0ece1df461f8c391bae28e432e862d21fa173a458ca55145221c45128383084606c452089dd014626643d4886710d2399c61c8bf902ee18fc35283f71e62111a438c0b3016238643ed887114a21dfc41e88391162352a907c0b1015a0a340fa828aa2a702c4056806b10ae33ee146828b03ea0872438ca290362290461f81b1148228a470c87db070e2144211843b1106277405189990e6621c452486e10e921f9c3f487dd149a41343c08a35241e295467d8e67187223b48a983f707f232fa907c08f0122024c5148dd70f821e7c3d0852323e2313431851f1811e01a4882801b056a058a882c09100d625b40b082b6a1fb11e4269504d836202cc058883d10721f0446148718876220c0d880b301621dac41e883910e2230a7cac63b17cd38fe0f187049c332f5c5144d65909229526aac171088935061fa832d069d33c61ef871298bb27740518c3492ff006c0b146b3816602c462e41b18d6606c405980af0122023c04985971a811ace67886370d652286445819b0b7d1ace4508a5512fe28c46b281b10d6618543098a350c1228e405980b1015e2304753865d1922292422e8cff1c3133c64bf8a311142295446080b1015e325c43546b392fe28c46788a590122023c04986b3117e) (ReplayFast.packedGroup 6 0xf7c923485f889e2924370843f14b2295442f88a51af6253c3a3877d24761c0a4a7c43f14b21bd405980b1107a1fbc62d485f8362290431d85f5089e045c21f8a59014626640498a51195229343f7861d0f521edc3da8d7b0f3e22b451888e10cba34fc5b2895d1876136c24690fd0c4634842e78a388c3b06c465245ff918e2892270c7830a11122e1ef90b0890328e42cb84a50122023c0498a3909b216f423c921c889f10fc52c84e1087e296424087ff089e28d408b86f510a21da40d880b3015a01b439d8c0d0982187425085088903113c51a843f14b21bd4526848b14a21204512877119bd122e37a80b3015a01b43b688cf246512062278a350eae0834371843f14b202cc05887050f521fd43b48838889f17fc227843f14b2045c05880ad0fea1204528894f115a227c5188a55073e217c512876b181e36ac514915b091607f41de828c8917277405189990e161c1488d88690916210c37383f906ce32fc0748b6090bf17fc4a7843f14b2120452888ad14620e7c227885e929f10fc52c848114a21fd42ff844f016602c441e876b144a0e8442fc049216517fe21f8a590eaa13865288481914a3262227c43f14b2088422787470fea1cf2227c44f14520dfc0d88a4109c228d42ff822110be1d1439e84a50ed61d9c5128a510446089c02484e709ca15f42bf84811362253c09249b193ba028c4cc80ed01d22d124a7c1b1148217fc024843f13ba028c4cc81bd036606e45a1808d16ca2dac4a0820b01d20ce477c812306ca0b2415f80b9079e10e244ec6e71c7d217e21f87f514b117a600f84d0889f10fc52c87f5089e294411087670e79113e2f48a31044210fc52c836f10be113c5ed485f887e32bc52c45e98bd2138451a81b1148217fc11081bd06ee039c6d845e986f20e847058a2489c310fc52c82210fea2e7a21fc5e914a210fc3a3874910be22745248a29144232ac1968d59087e2274510885f145217a45288755146a1d245248757144a1d1c05980b1015a07f468782870442339c0788a39181a131c3f688cf0a0d10fe2f48a51167228841cc84e1144a08344d88c8f14921384512820d0bd229440d88a4113ba028c4cc843f14aa39bc87d916521f2239465388430666455c466911b129e28d2653c999014617a452881b114822ce45108399087e295487d8e6f09c228948b288e521f208344ee8351108e03448fa443f887e28c40d8888309c23edc6538a2c991f06c444184e11f6e28b4512843f14621bd446387a9191e29541488cdd880a22dc4404c8f991e138451288c7041a17a452890370a721b8459c8a210362290430089dd0146266473790fb21f2211c65f806706662d844b0846522361ca43f38f570b0206cc33386ae991f1384512820d0bd2294459c8a21073226c64228d5889c306c4520843f14622774051899909c2399467789b1191e28a466e8a5520c6352c4764cdd874a02c405788b708bd323e2f48a5109c20cbc4d886e1108e10fc51881b1148233bc59c8a210732331c73289dd014610b45a9836517f639a43ee8c8f168611a448189190e0e40f486c83d0936310fc51881b1148217a452884e119de2ce45108399198e3994197825513ba028c5248cdd145210b45a9836517f639a45a188f112062ec481e89b099bb10fc51880b1015a3372677c1b1148202c40568665183a3b445248a2919bb1dac63b44e18bd2294459c8a2103622904300843f146202c405780a3133228b466e8a551cde43ec2708089011619945fc8c0b1f4e3074443863f14921f6c2b088e912821dac21b8dab1bfa21a451c83df181a115c39e8a350442411408d8ce689c317a452881b114822ce451086010732337452a90fb1cde095421f8a3113ba028c4cc8d1d0f6a019c4748b6512c2247c6778a29074a32e470583df149240d46a58b430366199c357888b0b0240ec27084df0e0e1cb410382329a971fa444482f91c3133be1cc89dd014633ba68ec1b1148239bc1cc89dd01462664434886707be18fc65c8b65145233be19691e122f9337621f8a31194f02c40578405194d32e605880af18bb0e9422b4b39887e28c459c8c5d1472337408b85e914a206c452089dd014626646778a290702399c65c83b1144a08341a880df01ae3dac4238b7911f6242c07c81bf203e302c5a14cb98bd229441c0843f14622ce462e8a3919ba02c405780ad197133be62e8a39087e3cfc5184cdd865a3cfc5144c5d8bd229440d88a41087e19842cb8d2f17ee221c5fa8cdd06ba066c17e832f18b933762cb81b1148219844ee80a317ee221c42386e10dc647e265cccb903fa0834512828304420d9c07384571c9a04ea65cc0b1015e35cc4dc4b398bd23474528489d8bd2294421f8a310dea01ac3a38757144a0ec46af8d0e90bf17a4528843f146202c405687470eae1d246c04853865a3a5a2f4c43f146222f42f4837907520ecc1da8a29144a2884196908a8bd302c4057845e887f1bd405980b119721f6c21f85e90efe454c41e45e9944a227451c843f0dea02cc056806d0bd228d4305877d222a48a428345e9887e32e42f48a490fb602cc0588ddf0f5220ec42988388bd3217c1ab843f113a35c451c8b39197217a43ed905d146a012424684e5094a25b63b3873a913b06c4520889d144210fc896863b1ac9227642f8cb9087e17a43ed889d1492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3832682c187082d33b64248893112a15dc3fe8cec99ff0cb4678c6e123e520163478805112133be403889299db33243468afe99cf17746984ce18986173a66fcf09151933260348017003200544f24cb98a0a141c2a284a09803229c6004cb580a20a32657c051051532ae1858092994f043c2e9409380d2024a646c3f5191932661ca908a992b1e1c76d47c98f5e1f22465c8831195323e42190b8991b0ff48e4405784aa015a645c5fb249126b601489ac98b700f48894a5980523d9a002c883000909862fa826094ab00ec7a34a51873e4682526c0a71fa929264e38f50948b0e448d04a41871e338251cc5f11ec128d62f2904693f31d344fc4a318eb63be2516c6e91a1528a63a69042944b1fe48e64a21807a414a4eec7ff0e8927661d2918a83e30b140f849c9860e3f824ccc56d21f9233e0fb89c89153032c833461d80d2005c00a801913110a460348017002a00644f641b1915202ba058c0cb200d02be03480150032005c50c40ad83560dda051ca8b04862c6a049c0171dcd01ae59588b115e101a60d88a41052229146558291148a32bc5188291148a01ac51289d9036229042f98291148a01a451a877b016202bc056861d0c761ea404980a314520cb44678a2107620a3414581fd04420d440678e591c85233e1488a4501ba35642d9843f83fa02ce23e871a814732cc65c40938362290431d8cb3192901ae51881b114820e5c4cc8c8f14aa17cc0d88a410c3a1ea431d825500d228d41488a45016602bc056806b0e3611f40518deb0b5a033c06e8a39108a288430685071aa604f42638a2901ce35f2035c61d0f5206c4520863b00d228d41488a45016602b4035809303fa1c6410c8a010a12140c00f88cf0f421f6c4ee8a2118b628e426c8d09087d27760d88a41240e35624ccc069146a0a443ba8a44814706c452089dd014626642d885b3108a18e431e8f6706a11cce19a8de48d6710b45fd457d87ea03461bd8d6a8123248c5a14069836229040348a31052232ac5224069852229144258068811f21ac35582d104d246da034cc9914a206c45208291148a277405980b1015e028c4cc861d0f5201a445686b3199220ec41f8cff0fb635dc3f787771492293451287b30f6241d43948cb51cde12a4257822b197e2d8451c8a291e7e11746788a2080db03441a8406994b201b430e87a900d20a4452280b301621c3c41c406d8362290403484db0122023c049806d0fb6342444387330cba375c316811588ee126a063c7b30f622d9a034c57d052229144268a550c3a1ea438d81b1148218ec42580691472136c05980b1196228b46428a31107e20e445687db14b221ac44383df0cba0f546538a0080d306c42da857d09b60a44522884d1096295430c861d0f521c6c1488a45109a29540d88a410c76165c4258a5100da01a432d806b1aa228840638cb1022a0e9c51683ab082e28041ea457d852229146578291148a1d842be8a39036229042f284db1492214451c8291148a06c4520884d14aa186431d8597191634ac510457d852229143b9877714a228941cb8291148a1dcc5288761149206c452085fd0eee28943a389dd014626646468a29109a295431d8c851f6628c479f8a2119be03740248c89094a049c42085990e5a139c0d9857d1e8d337e0d88a4114a217f426d8a210c4603740248d34991b0a4452287730ec229243a38777144a08ac196836706c6066c0d88a41191a28c46478a550c76337c4568cb51125337e0d88a4114aa1874518835713ba02bc051899914b210cc737886b07be0b444178f49022e0efa646c291148a1d1c3b08a490eee2894115832d22e6296465a88931046323265ac7db1aee1caa646c1b1148202cc058883b113e3232657c84b14a132ae4268c8c994f06c405880af1972115c1d88db91cb9329600e816299332954647c2911b75316e05980ad0c1a142261dc0dd06fe0d3a5cfc6651839253e27186a31921113e2118fc4887f1ffc52c4291929e29541488b9f087e113c51081b11482031c31d83b51afe28c25cfc291089e28840d88a410bb6183c30b8a3923da28d259cc25f09d1253e4248290887f0a4421f8b391ac910fe148843f114a2962148c291087e296444f8a55087e296414888ad14620fd40d891c11481122e15a87a08523294421f8a5905221d1c6a2894e85230a4452a8b3924b2295459c848b10d10a461488a50973b3d8c42345ff84760dba280c01b01c5120620c8d0485db3dc42d64291887e296405980b11a5229341488a49173a1fd43b5883b144a1ea46ce4291836229042f982ed146a1c7421f8a591a52293437186f5052202cc05880ad00da233c28084a5090212fc39484a10fb6142441d87810f5217fa280c0b3015a141c280878108fa35b451242ed887e29646948a4d0dc61bd4148844f144206c452089dd016602c40518999119e031c6508b95041a332410782070f522894440883b07620eac1ef87db196a28c4514872b095a0bb47f681b524d52ce621f8d7b14b126c631583d690bf111422482ef0629113e37a885f052210fc52c885f089e2924370884914a20e643a48d29016602b44d88a3516721c0c467847d0a121e042ff4b39887e296444f87a919da22043c083df144a083486049b1836229042fa843f14b2217c44f844f14921b844248a510732328424687a91102) (ReplayFast.packedGroup 6 0x4c247869305164648ac58e530591124c149818029192a292c50786a115954c26590922b16353b7676e8b2aa60f4c0c444530598fe22243839302a04f409c590530396221f7458752eb96564bac586528b96522cac5688f0d25154be697c8b1ca5ef4bdc59553018e0e2c5a97fca871ada2c3a97eca8f1ada2c5a97dc32b118620ea97cca0b160a2c6c5758c93992645f297bcb29151e2c5c7709156a5eb2c5458e8d6915194bce5958af10cc22c2a973d2e715d14bc6582866115d531fe63f8b110dd22c3a977cb0d0bba2bca976caf3241a2c32975c63b0b594ba6577866116112cc65988b12a5cf198458152e58c762c0a971c6e30e0d4b8697085dd0bc629a2970cae70bea299296fc39325bb0cb45b852db96a2219c31d8ac4a5b3104c31652d78e1e128296ac40900f54b4e2a2849aa5a305640c383daa59f2df41b152cd8a9611ea965c07b2593146c71b52c7834e0f72962c07700f210527f0c8c11fc14b0e3a48e18a58317cc2f08b0d0ce62bca215c42908562d0a95fc19d02494af611487e10e55437e11290de9fdf005c7f750ef918243ba95dc31d08bd4ae6194876b05154ade2468cf31a6b2e547d985b31a6a16b295acb3f081619443258be302be116422e83a703b54ace3f887f31abd4ac641d883506020b543bb832aa55f34845724bc18b262f02956c33d108d4a1e11e9286a5571cec3a2876504994aa63b2873ca4d7131c93552a782020f02952c1a907ba3a1416c82b8a547057c30e52a182124a7e1d38374a53b1ff4666529b847e0dda94cd2750e894a5e11d913aa52b17341bb5293820a0dd2948c5230f3d4a3e2668044a51b17ec2fb8a62a5170fd4222528999561d02943c7650e814a162668744a5072f144404fef802a00644ce41b7836e3fba940c10d0bb149fe6af8372a4fb1fdc3fc8d5ea4f720f441a82e1065549e648a88e4a4ef1fd44568896a4eb13342678015008949ce0c181d8a4e3006400a8017004149be46d804e9977139465d84e8a4db0e8402481229b4f0e846d3526b8ee21cfa934c56709a1499e1958df28da73b1c0a0813b0da61862845c6792115497e3f9831f107147663f291d8a14f4664853525d874e0dc292cc76b22b1494e6ed88930ff6357a649c5e70cc218ec4358c9317ed1c96318862d02b2146c03d46f788461c9444446a187ea1bdc2228b51190a0b2c8a381710d4149461d783ad00a539fe2038e7e873f0e7c530838714b90e7e1cf838d1525440636f91010da93cae39e8f2b0e810ac61588016a49f1ba478f482d905a1b62926c403080201ea925c76303614926204840700f5491e4448bf918f149161689244858f0b34163422387060cdc1119172a47f1fc43f98014a3ab47545428751161d47563a48757150d01a603491d4801f01a40074efb80d23bea3e3c0690f8d3bae0348eea9d9b01a47664e8180d23a0271bc0691c6d005e0348016802b01a400a401980d20062613c069184d38360348e0c9c2f01a470b4c6980d231a2635c06918d530160348c04978b01a45e24b3f80d22cfa029c06900a50156034805480f701a403d454380d2150a3e5c0690f9548f691d8b1510922c4a91dc84d10962c9a919c5990b362df2914c06907aa0f5c156815900f548763a4820f17260b441a6521b8ed21fdc262873ea41f01a404980150032005c022873ea4131b843a487029a9f0eac6a752078bd6365a8fcc6e3247947d6171821ca3e30eac79e51ed87221c4a818c069003240c26dfc0690d161a346df51d796d62d941988a40a3a31eac6ef51cd912632ac1bb51c9a172210c1b351a1953608ac582517d8cc2165c2f3863b1a1239bc3558d511f4e222c13482fd1499459603487cb0f41456e034807b167e145c3164fbd90223ef2819c069003240ca8a9c635177218b4889c17f1ac9442e2f28c90a20b1e943cf8309056d43f60348017002a00644b94d9988320e1c6cc50b984561d4c3964011876622f400845258ada11e429250b38c9a18c2858c01f0a3e0ae2845c0690a3601ec32681530c61419e3b7873c97471dc45d15063821a0dda82ec2151de5414e405889a9acb069c6b2504d899e162c8e850478ec21cf26e4c5f70eaa3722822c8b51069410e0ac83daa08301a443d8b3f204b0ab43d050078cf63382657c781195d3f860eb86dc91231fec4484fd58f0220fa6c1cd8306ed3dd614782e89ecf0c6c41d4f618dc6211a674c59719d13d563718ca09be301a441b8835064e16446f88bc51101042e08580949ea31ea42bd88349e933d1441e4f47813601d4195844b16f518863108f0f80d209fc0294ef9885e495a777c3b71d1d3bb641a8ee78aca410276dc0ff01293b661d490e89d2f0b541954e7380d21afc0ea8e171075397611f8c6e9cb3182c4cc4e4d8e961c0a71fc24b0e7936ee31d8ca89b730b8c1ea45c58cd6222c0cd85c49b671f744384db18dc63b626d5c4af18253676034877d0b2618448bf86d5076a0ecc0298d81a22a141c23a8c629afb12bc6bdc74b182535de3be861109fd35d62a085269ae72acc1068a789ae30dec1c78a769ad701d432d4d658196058a6afc069002a3bb2667cb051592333c5364d458c762bd2676c8a519d934d62cc820716b934ae20986350c5a05fc694c54b0cb5347611f836e9a1f03741c8921a83bf07740ef818100a20502685c0690566)) (q (ReplayFast.packedGroup 6 0x40663759018a70f4e1c57785e314e1506e1e783cb05ea0a82a0ccaad280e32c2a0bc3f5155150563f78896a827475c5a148ef82fa23baa08c3bb0275503e25790b8a81b09141bb49c5830e27120abc07502ae025c15b540b9e4a28faa04c9fd1545501e31d8ae6a80b116422e83b11c3d500e2d881750b59500619a8aa29de302bc7788a18a7ff03cc62d4eb39d664d8e57793ff15453ace9b18e0315e62a9c53a85971d654d8e9b18a90a7ff44c453853fd8c762c129fdc79f06121e929fcc381073229729fbcab316a62a729fac381069d4fce5788be914e54fc60ae8094a7df4ef49f6c23f06de0ddc1d5934ca7d7226c9f3862ca7d3221c76e53e78ae22db29f2c781093d4f8e5548423152133363f78ccca7bf073c89a52d99f6e4b629ecc42d16e14d5615887a082f7318c0bd514985561e920bdc17b22924e943c0807700f214fc9df86331dbe006c882514982f645243b4935508263f5a6b3cfd70a36026c9ea8631035619e40668d6725f54f560a9815d1ace01ea9aad3550fb61fcc91f87f119564acc00b90330c3a260c1bb93cd90e245da953c37706de4a9c0205149a0e645243c2538587d6438a9aac4130f3d4b665598a791ae640dc55a4d679f2e0252277caf1163a3244570449d86e20dbc02082451abd05ee277847d0e8e127463192d9093e13e427b87690f0231fc250841300ee18cc76f8d65028e06a405a8d67116a19cc36f888102f6075c1ef844d06e210ac9aa8ab9154610b49c253559e164d4c6e88e07153a083453b4d67893e13bc3c0847d0e8e4d52215ca5713ae286c58b8abd16522c7c5478aa7066a08ac1c588470e0e166467c8e1906c6080c5b58561085512762778747279a4f5424e84f70ed211f463186790cea3b745b684a10c6601dc32e93c7264223041908d66a6434c8450e93cb192a4d269a48886893b13bc9e693d518c611f424e807727b24f7a9f0ca650bd6298a9efc65d0e8e4f766d88edca7b71fe4190931a9b634c846d893cea7b319d45b6867927b21e143198d6525364f1a9ecc6331aca4f1c9ebc24b06ed4f562778747093e1e049bf53d3992a2bb29e8cb090bea29c29e7cabb085a2a926d8d3cf085a36c455953cfa79e2a726d8cdb1156d4f3e5508efd1da54f3663192d8a7972acc20e8ac6a78b2a1c02b8ab4a77f41cc24e854b0c594ee655d841d159d287655b841d159513be2778c6306b24a74209868d0d162872277c49f09f213dc9e293bf09de4e843c0847d0e8e4ee445683590df21ff49e4c32110751be6345868d0df14f1e00a8162a78b19dc45593c398c61b529dcd3b50e8e4f0423e93b8a7832aec5938a8d154a2b3c1c5841927054efe1ac868d0d16213c94e93bd8126357c1bb53bb865e0fac1e753b9a77232545898ae925ca4de29dccde3276f470458353b58ed2127a9d9c20d25c54ec69c0886b1952378a9b2d365159d4ebe3be84a28af319d42bc53ad87022a729d5c2ad0f494ea657993871a414e9e2bc8018a74b1ddc3c0849c9f373e6c57452dd9e164dbc444888b17f2219c43583fd25ba48ac9d2866716094b7658c8a8925ba2a829d2d22b0f621f94524531d954e0cb498e5357802e4d5a9d1caf1154a214c53953a18d0e173a9cfc70f18c54e767db90fca73732c455c539987162dc29cbca8f20ca29d29cacb0d191229d29c9c64d00f54e462cb8af0a71f0cbc8cf538d955a03c452f538b965a4e267db93150b594e1e2fd85e114c94e165778aa310a629c29c1cabb154a2c745d78a8ca7032acc5f38ac6a6ff3edc55b8ab3157635cc8fc46f99992006400b80150df14df61938ca4a6f72bc459393798b2e17842d65377957a4dd6197834ea6b72ddc9ad862ca6e700542b791b4a6e348ac55a832f07d6432c75e536f96462a9458e8c9b15194db62ec85cf0c1e22a28ffcab523fe29e208ac53f02294dae55c832f07954da657185df15e54d9e5718af31a622c7a9b2cfd314e54086810899ea6c74c545568eb314bd34e61978d38a6c33edc55e535f959648ac564535d8fba223a9adcb6d08ee02629acc381154d4d5e3428019002a38ba9aacfb726a72adc5598d7325c54d466af810d099201129a7c47509a14d360658112a2cf1eac8b3534b96464d263ee8b1c8a8b13dc2a28594a68f34c45775345805a29ba9a1cb17164a1b8c97e53419c5e394a99fc5f115cd1be64c886f91305000632e932908fa1d1c45a869b2672039c00085d50bb613e42518529267b31fc848888b267700e458b8b25161a2b4438387c913a2081c65f8f6316c202dc2d84b3396662a8c1bd8acca673222c66d8aa6943b18cc00c8015143a128299bc32f23e5329645b883a82f722046f6817d194a1282064c0c902f54cd619a93338b2e3792998cb1715c62cac58f8ee11bbd4cbe2fb8adc99bf337c567532d893e128c00e8a1ca65713dc2a284a2a65313bc23a849ea64f2c5c5478b1f1dc2231a992c5c709a14c8e15781faa643222c76e531f9572467c52f531d951e2ca41cb8a8f163e2dc4553531b918220ea98cd309165105ee0bd8162a62f3edc55d45e5966a2b7c57785e5161134065798b1f1a022b8a6b6cd6d1519307e1978c1e830305040a1818101c546868d08a82a62b165c5565313964a2cac64a8b16a62331fc985530f96222ba45878ad9261b12bc516530b8e0e32541068a88a60b) (ReplayFast.packedGroup 6 0x1d1c3c2832908ae0e949ee4875a88a221a000c17b08ee44e47eb80010d164a7400c4091988e1d12000c17b012201e423b91390e1e4cac37c8fd708ea007c000876b1d72478c3fc8745060621d441d51e3880a21d496b4eb99102205c8f1874481231c3c2518769000305ec23b863322721c3c43186f91fae1974231847d0e8e52bc29484930f0a095400083df080a024400c93470d364c1432e9301253647c40738eb92676322c53a530198fe1974599933914ae275c50d8b25162e2b44586930125822a9c4e887c9040e0cb447290d1a1a20d3a99ccb332962272c565932f1542108c99e9338a68f197433993ed268e51a45945347a7ca52c45718b1f15e63f4491840918cba154c3428675165a024458d934715bd02460488ae3163e253c586400182f652bc249852900f211dc37c863322721c3c0a38fd70cba007c44083d50572027c000930596424c145944001916a1a6c45b87850cba000413c91f101ce3ae499d8ad1161a343c53a533ba676221c3ee8b051592343c536533b95962c1c6878a6e800322d445b8c7f0cba118c23e874716660004a588a5713ae286c58b8ad1161a4c049608aa7267627443e48207065a239465f88cd1ec60312a58c88711161f74a454001916e2c945658aa108460002a57c17b08ee1c3c37c865d08fa1d1c251930b8f024c2aa56c3f51aad52ae578859709dd529e18182e8a85b0a94a1654a39546108c566549d958e30e454e48c98fd6232484054878bee2b5aa0fc7dd163a0fd456453e595ba2c64576932f1a614ed61068a8aa74b20ec1818744a67f30e455252d780320cac6b351398e1e213a88ec2a507a9359e2b48577107526c63ee879d959630e455046f99fae44749fd801889ef4da49b3449f914a376a0bdd33f02f6127c4d884f7274a14fc9df44f7936205ec24f92d70f3a1c3c9da878509ee1be23ced1fb0c56520a37cc47d277e14fc924879d22721be23ced3bf0c560f7415682b30f3a01ec20181870df2359c9b949b1893e05ec71492d7093e05ec9f287ef13621e7a9f2c65d27ca14fc91453e5a36a52743cf53bf8c664d6e1e987a4a2731a340b091eb26e51be689c8982893f1c3c9f2849e812331fc4459091261e1c1c38182cf110e0bf437c87dd141e2b2c3dd842701211be65058b0515920e4c21388ed149224ac0dd885e893f127c32e93b50df21c3c23e874726174bfc9a153059c562c6a839d073150d4bfe63f888728fa1c1c97f820d20e71f745444b5583fa51e224fd3b50df205ec24f870f18fe11f43a393bf294e1e0415483d5080e0b8c20092f71ada2d5411094949adb31fca3e930b1ad92d5663f92f7260a221439592fe84fb08ec1b7827d03f51be624f870f02f6507c0af86f90f0241cc5aa80170ffa0abc11c831f06191be60bd941f02be127c38793b50e8e1e1427b93eb0d161be494e80168df3507c0ac847d0df20abc1ea8f7d082e01e42504f7d8ffa22b49e4449fa76a05ec9ad865d1efa46d44c48991294605ec387935b1efa46d431981590132025c01f80411fae197423e87470d0e19dc01086f9113e22048e68405093e038c4f4913103ba13e4a4354a9991629baa25c5e5289650d2a53c62d0c6214fc0ac807aa94b2a842118acaa94738ac4ce54a18082010c1bc838106ea27a2a4fc15f07b94b5e316853f25ad5276623899ca93719747f7917718720a429dac70f2769425e5a1859f212d52665908b1115122a8410689b8a92f15cc2bb8744a92b0aa40fd5493930625e49d98990a9230834546548f91823a9aa46ce772911522e5648423153d522656d8abf19ae2a52a43c13d131552160de8a6ca9070ad41ee5307953a2b1c2119306a9032b1c3d58acaa8ff2cac58e8af116464c34570547da606221aa3dc7dd1a1151e600b93231de60c0c41d5477802e091499154758e0e51ce5968b1515d24b94690547195d629fc5768db3152d51be566930908462a8aa36c15f0cf218ba991d323002d51ae56d85eb15d551a65518acd08464c62a33cacb1542108c222546591622baa34bc09f0d2d518e98193f6a8c3092c1b7545f961e2a1c7848ac882f705ec99fc70f0efa127a66fccdf16293cce799933f15a55176a038af0a7fb4ff458e545b914e39ea0bdc70f02f5516656b8ae7160a39dc583545790d60faca2acc851551505e1f59416a8a704146af5451a6f22bc24a7c5f315e63f449bc84af129d513e339862ca81f2c9458f8a8f15c62a9c57986e9281d50e655b8a8927b22a829f0cb25163e2a3c553822b28714f16418845e92d34f1449fc7dd0dd228b467e8887007a0be42af819f11ce25a449f866d086e2f8402b8a7c8bdb4f842f685ef15a55136555841d157d512e2f291b9910e51243ee8b1d15d646e4582544996462bb48dc8b06a76f4edc59154459116511450e5447957a2c9458f8fd1249d49fe049927ea88b1f74a19544383aa35943185441956e33f455a543f81960102a1ecfb715613f267e48abca8772c9458f94398dd23402a1bcabb0c762ac2a1acfd125d550ce55a841d159150be0d5942ea8634ba4594542f834e18ba88ec521223950b618c82e8a7b30cd41c593d8a8570ac40fd40318082010c0184ffd8a423ff2a14cab10cc22ab2a13c39315a1509614890fd1eb23fbaa11c2df0829508629086750c59507e31886330d162db2a0ec1970295))) (q (q (ReplayFast.packedGroup 6 0x4c645778427084a400469f80c716a14d363a3940f287608849a646f78e8e3c349a486f7269a08849cf8b1d16322b24a358aeb16a21ecc3d88d3f0b2e109c2128bf514914e7e67e8aed27ca22148dc534d86de0ddc1e08131025220b237bcf0d26923d9ca458885273e46e4a468add15422b2c37b8be0a6934d7c9a3922b148e282c4e386a116394d1e5258a0f13961a84591532189aa18c40af8775289e26645bb87770e8e17642e780e70bb618241e0811126424cae110836ea6434c8458d8b2919fa2c82990d3211dbb2a3c5718edd14e94c8696f8cfd25ff2b745448edd14dd4b7e5438adb14da3b7606e926c9ad32c745468b27159e4b7c55246c785c6105a26ac6490c9a01ec3bb84d50d8e10ae19388c1249a4c8422e90ad039e441c1ea934d05520b5c21583768d8f1924326807b0eea1b1c2e7899921861c444b446c78c92493436344d58d3e1dd43bb874709aa285c5298b1d16462a345958ae1159e1ba49a4947f0b6a28b495e922b095a109c46944d58e8e00043bb87750c92193403d86371dba4b5c97f84a509aa135c00f809f049e35a41bb80e71b264e2297fc63725ae21ac1ef92fe9ad34dfc435940f283e35a4a46948aa5ff441c1ea81610c52057c16b847b07aa0aa4152842b1322262404c898d12f24a9c37484af217245da76ec7750c92193403d86371dba26648618e4f9c9e21aa89cca2d291635a2861c63502c20aa4152804509921c3a76ec6490c9a01ec3bb80010b9e17643048edca0b70b8c1ec4edd878218dc88381610c5222a41b7847b008232cc7204dc7990a2b426b4d41f11112d1e58d8a2d16411c3e00c815f0c6915163da886680031c3c000854b02f61da425144f98b9e18246e3417b8a8a2124000817b0a8a2d1c27c49f1a6f22baa27cc70f0002152c0bd854513e2192c86184a309f2173c31b84a30f024d1a4f8c70f082600042a584a102f6151431a815f167e4eac203864b08c6128c27c84db2656430c31b847d0e8e1e0476e85cf07aa0b54152883b00321f6c2a9934313e22c6c5458d69162527c65968c7f25fe4b9c9788707258627c4394803b03c64de482d85ac9dbb205c76e83d48a8b00042a5854522714ebe6908ae8a7530fd4566442b8856093a9d3cee31f914e9676394108d8f193436386c521d601ea9cfca7f15d62bb454b822b17d9478e8f18aeca7171b2c22e5389990a2b329bfcc8515954c864608327249a117422c81d7077d4b5e6428ac0a3c74de459051b997da1cbc2578adca20b1eac5634f67a9621e7276ec2a5274d3ae602280410bad086e92682ad1c52086c4b4c327249a0ba235bd24d07b105ee0bd80010a9615163b993ae88ef2c2c5588be7158910ae18394a682f711dc2a280010c4e1adc59f817b12d24d145c2831b0c96194423a865d0a9618dc3a3870f094613e43b487811d7210ac43a8b28885731fc32e847d25fe197458692c115a216b4470859b14ea2cec2154eb9916e2f1422e84591dea04a42ea4b85880e2e124b4c54500021adc3258b3f0c4e152c31b89688a8b000435b864b167e05ec345868d113e151400c87fd1ecd25a6596847d0e1e128c3c0910727111ade000854b0d6e196c0c5818508ee05ec313865d08fa1d1c4b486870d121c3c2518edd0ed20f5c75c932092d300042a586b70cb6062c23b817b0c4e197431b847d0e8e25a4345868d0a8a00647be870f09461da49bd947307ae478a4b4cb2d08fa50d44b484a30ed246e24b4c47d092a1d84a2546b78002152c326807b0d6a1adc0bd933d08ee11f43a3831b10761f6c4b486770cba4fa24b4c17b267a000435b86b50a96193403d831b10761fe423b86770ce6197423e8747092a1ddc882896925ad4416000854b0c9a01ec27dc627220d11de0bd801f003a0004312865d0a9611f45a08b5f1ffa4fec3ed933d268a006434681ab034a11dc882807505b20b5427d865aa68f11f49c54eb3a7522ca227dd10500ea3b2c3f6884d08ba128c07184f909f61e0409e824f06ee3aca23bcb2d0d1a19741568b3f110e50d20bdd39f000305ec23b80010c594d16342868900314cf633a867900314cee5468b15193229ca99cc76d1d8d4cb631d8a9aa62718ec583530b87aa0c0422c530995ba4d145445305a49a50b403d4d6d86421172000c001109200043b3877d0ee605ec23b86f91fae4c143bf847d0e8e4cc432e8d6ca60b1a2c24f80189b63177c2f18a62936326c4443400182f611dc000862c98bb0ca462e482d905a1b5a000c17b08ee007423e80011b6218cc7eb86f9139a2204387932d0cba1d1c44f876926154c0658d8adf25b327d457752d790ea13da4b4c43b0ce61a7c32e94471dbe221c4b4932f0fba51aa76fcab92612015c5454969a88e221c848888b27ca25a43ee842d156936c66d886770d1615140bd84771fae006434386f9000200743198edf02ce01dc231847d0e8e3df438784a30ed21e0463f947528e600a48f18abb142e294c5938a8d16162bc4a28820b040618e465f8b61067a47ca8f1cc951bc64eda6d8c47d02f6000423b8fd70df218cc00e89cd1dbe05e43878eb900ea11d43a391e30ed63b746d888c325ae027c3fc8545274936c632e867500321fe47d78db0a3c7197423e874726424c4a75cc65d23c63ae43b4878125b13ae63a38eb90ed64dfa8f1c8c10cea117419080189d73) (ReplayFast.packedGroup 6 0x196a9a6c15f2693441c89c531da34213f297dc4011c82525289cc00f07ad13f636d84fd0db1333e6678b1c96972d2c04c408f8eea023c8c786f722723fbc58f8ae325f6197433c8689161a2bcc7e8910aa5f7463c37b8fef02be46b431883d7220e062c965505b9402416c10c5139a272023c3ba87770cba1bdc98e82ad056a093c9a486790d123a142f294ab07be1bdc8c7886b110e18dc3ed93bf2596146c201859525f54d268c786f7263a0ab46af8bdd0fb61e7c965862b07ae0ddc201949aa63b3dec3d05139811e1ddc89c918f0dee40c4593931d231e1bdc818815f0c6a146c31886372692003c9145349855a25a49c4531d82be28043d2905b0a361c94500905b00f6062c1ed5031802a40c2975c597240d44e604786f7231e1dd43bb874722724bac59a92ff2603057c318910723414bfe00b8019002a49c42f5898ca5d74bac0c6815f0c6218d431b851b0a464bfc4e98a53163a2a345708af126f612bc68c85971b263ecc23f80cf09de477c0738a55019a4bcc39789e521161f6c7cb52ff8c6e21ac1ef9228a5d7187404980170032357c00a927112f2263425785971922198487f92eb0fb61e8415692f9a3421c92975c72f045601c28dbc4d30b9d46863249392a27b18247f051398eea41ec8c786f7018e057c31a89990b9e17640838622a16736e410c507ba31e1bdc063815f235a42cc88392ca8def1fcc68540c78032357c89e408f811e1dd45718777164a031c5948b1f0cba4b0437b882f95e63f4464846f7963e1d1c54786e916524b0495e8b2b1436275c52b865d0ce62c3431d886b10ce1aac1ef87b3035e46dc0c881b503662b4453a882f074e4c72047c08f018e19743ba9301053e221c44593e5163a2b6ca358aeb05fa1f8c2cb8d2d1b1a066c37b8645149240461fd907a8def346443580df07f6292214fd1a1110d023e3ba80c70cba19cc0478b1b1c562c82047d2d7110e222ca0582fd011e1f7450589c7163a2c1447193fd2021023e445888705fa502c50789cb16462b74583863b011e328a098c8ed12560c5a063c7750eee1d1c063829f02622cb4a3f86f7163e2ca4a078b0d28762b8c5798fd10c76088425785c11aa2039c94f8a748def2cb497c86f722722bb4583866127c944e63ee8a2d19fa516489c88870abe517451b89b714fe2b4c3338fb309522952098c0c70eea1ddc0988a5713ae286c58f8b2516522c345478ae316561ba496b863b1f6639bc435886707be0b443d888e5197e0f5414792df119a3d8c23f92eaa5bf08045a3c331044a07ca098c29f018e1dd43bb874702622c6c5458b2119362a8c5908b1b168e33f426ac4a50442173c950862282630a7c06387750eee00043a384d50c5a266409885cf0bb2042431141318e8e031c3ba877726de000414f84d50c5a26642e785d90c4604ac098882f07be21ac9fe863b26914b7628e801889ab18dc6b584d525be21ac1ef92dca5bf4b5c4e98a5316162c745918a8d15c23e9c3ee8a2d19fa3ecc44384a90cce295296ed2d707ae0f540b0862925be390479f83770c46039c96e85cea5bf0ae4183809706ee4a8423d80e725bb129497f8a2d25bd35ae03c8d6a89ab18dc96b936f10ce21ac16892dd07be0f5c0bf865b00f214a426a52d78be6521a26ac63710d60f7c1ea8a0107ae057c314816110ce0b4496b81e11c824c8c2a984d5153e2c141fe8e670866292226ac63710ce21ac168934909aa292c50789cb1542399c21983fd1f41135631b886b07be0f5414787dd0dd228b467e88870f3200f425282f90cce11b426a85d8a6932a0c5838c9b15354b5e433886b05a20ae4175809708f6129496b8a9f160a0ff47338fa714914b5e433886b05a228b45258a0f13962b745448aa1160e42e47338fa707fa3ecc3768f228def2b7c57794311a610a7e3a387770eea031c14f947f0dee4ac62158b0c8def1bdca3f92f925622c84a188e2aa5634be44aa9139110a46863ee93e4a2733424a2c4955a8ba4b5a14fc0c70eea1ddc3a389550c5a142c4cc83c30bb2173c2ed862302120a7c79ccb0d165610ae7ee8ad0853f51bc79c948b26de3d9c442819f294a1ba4a448a2d19fa1e643c8803d095a12a48d082f903d60b1414f8bdf1252023421588d492ab031c3ba877700021d1c31b89551dbb371c595495591863b744aa4f399e1a4d2276eceaf07ae0f540bf865b00f2151c95883090572390479c495592aa2c6c5458b211b6f326c55149559d5e18dc786936f26923d9c9bf886b10ce522c442819f0dd2522489c87b119fa00f425284ad0952468417c85d90bfa13565ef8db707ae0f54314828f08f61e64020850d03c2256446c800d085736bc51340c789aa1dd43bb80c712aa523c2c8863102b210ac03d4955818e13543ba87770e8e4c64a2789990a1618c42da843b0d3e0f0c2ec85cf01ce22a42ed89551dba2ca24aac95515162b7c53883950092434a49fc93f245525561ab92ff25be48ac3ee893f0dd2221c03e8a5312aa1e42990c37d065a356298cc60903ae20b2945d0e500f525563748cfd145a1e643d9855f05e619b44aa8928818f13543ba87772642031a37bd3191e1a4d2452b89d714362c7c5929369151e50ec5718b2b15e63f44568928b1a7e1ba45d4822916a23634648819311da491465f40c7a69a1bdc4e78a13149e2c6c5938b21159a)) (q (ReplayFast.packedGroup 6 0xde41b78f0aa88f28b42af8cfd0f9233cc915819f05f243dc0468b431f1e037c4a08033086e3f6c5f552178fba0e5c44392c3145a485c91554418fba290c5038a85110e28b495e8c9b28814afe04787850e8e33f491587dd110e28b47868c7f257e2eec17c819f0abe00ec3e49217144629ec476808d084633cc65f891f01be00cc11952178f920be42af90af00ae455c1069216a88b0bcc3cc52bf945a129467e82210fba221c32e8c7f260e4afc2e7836f0c1a0f02a20d22b0abe067c02b8c34968f17cc31d8e6f1f6623a44728929119a0a8c5a354359182164c302867321ca4e0e8d086d49eaf1f9c7ab53718b460d0442352bf8fba270c5218a8515d247cc2cb85e1110e0ccc5fa866b19fa28b42598a54a50308348fc521794421c1c3d6891912421194179850d171147fe047884ea38f16ac1aa517d821a12fc022514b8d3e188a88ccab50fba2ada047c84d011d406633c86309cf3142c3c845d18ce618142e84d9b883a1a82680c10100812e66375872889eb176427a85d2827b17ac2578d9b1cf102ee1c08a94811f023c05d8b2b157a1dd45718777151e2ca458f8a1b13ae295c3a38fb7065e0fac1cb813d0bee0d3c7c7939701ae46c47e888471b1a4062465cfe114e904f65478397157a0fac1978ae3163e286c4eb8a571d8e2a9c11585f71ede2e641a78f8f272e33945fd8201019e039c7e481d7027a18245798fd11a0244646c688e48177023c05d87bf0eee232c8a58b268e1b23644b0870ca2972ae419783eb1516015c767c3c91112370e1478dc29197023c05d87bf231e1dd43bb87471195155e2ab84e6927f06748ff48cb919624fc767914b148e282c58e8a8707d632c402b83971112471c445514b86ae45f44f38a23151a29f453f83eb19620cbc80092170fb61e841479055079e2214824816b229637fa90bc4af11122f84397842f08621bb490b517da86a1f6c3f387e90f420a3c02b888b065e0e5c79d9055175a0f241e88a1714a62b8457883e9033212bc2f590a716cd41561f5832f07913b3e9b887db0f420a3c82a8b1d07d63b3a82ad3711e161f9c8be89e714462a3453b83eb085a4154768517d9e16375402b83c907d64e0a49fc9ab13de28ac55d8aab156a29e45568397095e17ac800928106ae4afc3ed87e90f3e148c98a8d930b8a16f446c88e7110a258447f86a1155251048be893ea8830d5c07b8a5f016a379c9aa8972a57f0e5c80085eb095e2f8473c8889110e1cbc42186eb033a08a452a808d016e25041a783f5086d4a0680084af072e28ac4f789ab1baa2a445b8916b217210cc4788c2d8dda4462465c5b5185a285c5298b1d15762a34570931711960e5c34f9383236229cc30180491112222c5fc87e911a609a495f4c2d985a4a0455a83eb065e3edc8d89411a33e29b2940cc2d28223edc33991b1288250d43ed879f0a46266494085d9021e4d54020544194b650e61f5938ea86b015c444541186ae26ac5158aab28221f6c3f487a10f3e148c4cc85f7286a1974339888b156250dc3558f4310d606446465435a50217644b9810f0561504653c8397155628ac4f78357110e2224a088ab1286a297ca1b8f3f28ad50d6332819f072e01242d3808d12823f7421b5411833e28ac4f785b50d3e46c452f86030092169c4698559095a139a2d3c2290b4d30b6a088c2d156950467db867326e21f6c3cf89990b9e176430488a9219218c29b8d411111130b66ea8f0b0b6a27bc5158a79152208ac5b8916b06ce10cc0738c2d0fb61f9c3cf88e70a46266447f85d517a217649aa867312e6188c05a811701f147fe0c98124927f0124386c4e509ce14c42c140bb8e8e023c3bb877501762c7c5948abd16562c94547832f07d60e5c1a78de50b4a32c205dc0bb14a62c7455d8b23262e4dbc3ee869f06ae24fa05dcedf23fe0d5c05d8fb719621a7c386937114462a243ee893f9b4224fa9b8c3eb00ae0e5c915888911162fe41b58a4b141e1bca05dc9ab14562aac55a8a79156e51043ee9371145a221c73b84a50abe12a432e819f155a173c52a85db066617646f280e7021202ec9368a5ea3ff47fca1a870d950e1c3458c5435a8721f749b8941196a6015c53b470d80ae4dc2047c70d011d4fa692683d6a74b10045ab5323a9462ca2764c63b16191c46a168ae08da7149c8da40218eea1ddc04794110e2200043a383590d161a343698021002e4c8c6ed82af1c8222b41ee8159082d0086345868709ae1a34a1d8ec9115a376c9b9801900413b261ef86770d0e1a2c32e841700ee05640c3818307ba18cc15c8527060e0074764837701ce4d8c2f28d2ca6c725545784ec98cba3b249d29363199f4f9466785e5286a4fa482f945ca8770f541eb82b902c218ac23d80968da719dc343868b09ae1a3432e8079220e16540b08e470c5611ec01082a903f64beca3b947907aa08841dd8ec90da60f7c9b193e5199e1ba43969435a7da255443584af285b18ec56b4021804226444c480a1266550460479411234250b44568eaf283d50b66ed889106b2189c34683dd002e0ae2448c68b1121507e1eb862706b150466b5940f8cee0d629f6cae1095e2bc29f4c86b163a2a345708aa50dd242e29eec7fb1075023e426808ea76f46c4530539f8c6218b40ac851700f54e4e1bc836ea6d305845bb910707ae18d48d0818b0a82) (q (ReplayFast.packedGroup 6 0x46543a394c30dc252f45dd859312ce221c60e888b0fb652fc5679435291a2b02a1acc1d0e8e1b84a5e84db0b6a3f0298ec747296d46563a386e1297a2eec3c39195254728a495f51958e8e4096a6186e1297a2eec3c38c1d11164afc101d15f290d047e0478b4b0f0a1974a59811f294e080c7e58fed9f6e2ad27e5c7c1295e0ab4203918f1ca24a8c1ed4f279e4e50ca101c65d294e080c7e58fb714f13f2e3e094af055a101c920918f1ca20f6c0af903284070e5c1014f279cfe52ba4f8c1bd0c02340c35885312411080e3a394b70e8e530c37094bd17761974a5384db0406018403282bd13f2082c165903704da121c4f886650cce17cc24188ed0b36236c02680d30b5e1a9442380bf024127c67db94af1561080e3a386e1297a2eec32e94a70f82136c7f68fb715623c9ca5787db2049047ea59865d011e2d2c3c284db0e8e4c745238a0b138e2a1c58e811f160a4ff49788ca30cca199c2f9886b0f6a1edc4f882031e3a0e2c1d08a9f20ee29b278ecfcb11120bbc17c82648407080c38085b30b5a05cc67a49f19416291c47694c91491047e32e898115920e7408f49818b26259c46094bf10361fc43f9861d039e11748ed86da92cf1f0c00094ba823f1a7c4e38a0b148e19743c384db0e8e10ec69f9187023e16d49c18a9f291622245fc8981010e39a4336884313e2259a4c0c8d30fd645ac4c0884313e351d45b2411fa30e34fc4e38a0b148e2bac334866b0bc2165c4f88b65232a242c4a68311084a111c44481c105f609ac08f811b0b623c746c949f1891e190c4f8531da966023c5a5878509b61d1ca1a89a313ce288c546931d1506199433385f30c76457c6518d4b0f6e2d0c47694c529962d948aec95b22b94c76a4a85930d3e288c370865d0e8e05eca5d931d0e8e352c8af869f1446279c4d1865d070e461c53b94b527062fe48ca8a7ea92b164c34f8a2313ce268c370865d0e8e05eca5d9495263b29ec46094bf263a1f6c15e94b5111152566a5915f1a7e461ca5a88e916ca2fe44978b43062a064c22353838b261814603810f256652543e28823270550d6a1a94b3011e2d2ca5c8784a997199433385f30c7623b478c886b2993256c0b794c78b021ac2a5cc74729861b84a5e8bbb0f0e136ca5c8a53161619943338fed00ca27e41058707090e511aa5cd4c71452457c3a394c30dc252f45dd84db1fda52d45fc94b8a92b173c2e984c3097e04349aa8eb89fdb530c37094bd1776198433286671fda525447854c78156029c51f85f30c761ac2a62c6650cce2d0c5b283f98c820fe44355435811e1e14a5994351695530e11487e91c314dee247937b298314ec38153b7a76e2a4aa5fc59311824c743e290e4a63b01ec0ea931ca9771f0c28d86490aa135561fc8d5510d5457e3da915f241150d63a386e1297a2eec32e8787296e52eca4883971e4e4afc8ab89930e0e1f6c3f38acf0a72121ca1a94470cd62bc2a5dc7470dc252eca5ec03d00761cb2a5dc69f145252d45fc86e128ea352c5dd84db297346547e0c6e128ea28a45dd820d18421c1c5b28cbf11ca121c4a6947f1ec63f0446654b58dc251d46a58bbb110a067c70c87290076157ca5a54b7872e42baa5ad19511a552ce32e808f16961e1442794a716be52c67db8ab296bf1f04a5782ad080e2d7c9208e29130552be59f8724a94f1f0432588b50b26220427e86d50306184c318862d0342146c5e281d8a947146c2a8549b8a72219a610c3fd184152565d0947ea86b23042c98605286a1b543e291a09ac3019c5b289611686160413486ae82f71d1c23e8d6102f5523669785e123e6165c0cd80bf0b7a0d740468c5b12820cec21b54879a7e48128cac66b0bc22d0c5b2864523293fb63338feca32b4654435547f8016089425b872ca8eb123c3da8702a8e71f749618a2d2456335c2af8425033e0234478891f174208cc23781ed108d16de297846d096e1434490894c88df157c2db846f096d51be460946b83ae2f025a5c08f18fe1d1c8ff88631696292c50789cb16222c645449157041a1ea43838539090e4afc56588b7193e0af47b78b3f156e10144404c9f872e1eec4bb897b11d2037c6a48c9f06a14afe10683970e0e121c8ab853913263c9c3f39447084e4afaa23c39711da25dc3dd8061243a0ccc24152bfa48a1eec4bb897b11da23a4134921787e61112793c20d072e1c1c243899320ea1ca439588871112157c0cf8a2114aa3f6c7e04b4b811e47fc63f87850e8e485c5438b0f22ae1ea43d787ad00024afc45b94471e4e222c02b8ab5080a22045a583d69e4f1f6c45b89c71416291c32e8f27160a192c2c9931b1102114436d4f278fc61f941cb820d0cce3c9c7f680df1a91511e44388890cba015c55a8405269222045a5c3d502be058459f82a505522d2c30e52bf950e0e5c587820d28be2ad456489c71416291ca2387e3257e222c2138f2728b3037c1f98354a57f1f8c3f289c71416291c44294591e4e4afc2f09196a8b309a43338445160a0f7c32588b51101511e5648887111219740cf8425288e4bc432588b50b261b5436d934928a3184ca25c1a102f20762a23c65d0b6a4afc3328b050c9622d4a20c5930c0a1b5295fc9c71416291c4698a491fda0cc47c65217811e31fc3a392bf0876510490b8a2313ce268c3ee8cfd0442512ca238886a897) (ReplayFast.packedGroup 6 0x78c44e87070a721eea130c7c1290e52bc2038325055a098283dc7c10c9622d4a10888119aa18c4269817d0bb241ec6b251b78bb64b5c325942119aa46daa73ce2b15b953966548b18a9c74d2c44354e1959a1f144438ed10fb62a8c7cb83a51d7e277c2918e36a517221c7ac8ed10fb62b349458aa2a9bf02ac0528a37095e139aa6ec7811556221c4458ed10fb6513454a928b874a0ca43c089671182117c22c81d5039e075c03d928b00aa0b8c2c58283047e024aa6dc48d0dc22e54a3a90fb1842081c65f88e512a63d8c287884706662334a6cc4a908e5535e6108207197e3d8c4239025868a16c21f6c3ed2049259e2c88966a9ab123464a45458c7e151269ac48d1a69534e2d985ad01be33d2109c2ad2482084c4ef54d199fa28b491582f90abe2884254819f11e224644908bb119b207ac119842d05e61ebc160870487db1edc1f654cf833e234aa66c8671d7a50daa65c6db02f218c2a62d18f298a005aa64c6230b9d53163f99354a97f2c549728cb0a977190c8344d438a4611ec6a18e36855732c4558421384260aac17454b9809613a2a5bc3b103ae1182a5acbe7159152ce5558be7157d525658a8b1d15c21234904548d8a3647ea4f0c63b13c1521e291918f0dee1c3aa23c077259550d60ac86349dbf1bdc00b426185d249040fe82131a36263210dc1590c61047e08f821b0f522a2c0478b13118e2c6a10dc11f04363b7c08f8b1b04362c843ee8261110d4f2659f8327256936de4e886a916ca155427ac95d0d59098608f821b164247fc5458b1b0e8e098445b840511022cfc19392b51b6d098632e808f023e2c6c10d8b210fba47fc5898a8b0f0a2b344388aa3257e2c24a18826109ea039c0848d0f14e14afe32588b50b261b6c44086d50306184c318815f03b1086e047878523fe000495f811f279222dc5e28881167e192c002821aa793047c0478a8b16262b349e48f0915714f268ff808f0f0a0004951d2bf1c75086e10d8ab8a52352bc20382ad248238a44ef51c79d024a444ef4be582c24da45f283dd0d120acc00a4d618d42345e21294869303019c5b2896113012d2e3f384b50e5126065a185811a2d1ab65a18581036a1ab2491d15714f1203e9269228887b11bc1adc35b108d080e05380a9088d047e5a5808f0f0a047c1018a87161e10f43e08001257e203c7db8e3b1569203e3e0864b116a529c44086790cea0f7c871861d0dee2ad221ec9c71416291c26d8b1d087a14a43e1851b0b1e00042a889670c6e2c142f98dfb1946221c4458fa7124510f658e89c71416291c26d8747087a2b244078b0527fa17cc6fd8ca3110e222c7d387b512471edc17e8d60901f23044c089230f52209c40788691ce6325a491c8c10b26260433c8675110e18743ed93c8887b0e747ac8ab524520f7c434886b041740d410691c70e0d080e08f808f16961e1410187c100024afc105843d1116248c5e292292961248e71d93ca887b1f0400092bf0c9622d42c994a7110219e433a8bc5087a1fcc91f933d002e260a105c7c100024afc26d87471246082c54185f325454b5600a9032a5472a0c51189e713461b844438c1d0fd24b5431c863d1ac23edc15e8a7900f61024914420b92461f040008747041529063709157073a0d34520903707e614e47a9420ba57e136c95191950dc2221c3f494bd04154a8e3708bbb297a465495152bf8f82146c2c7864f0aa1082e60e8bbb0dc21f0495f85f325aa18dc31c863d1ac227e410582d1206e16aca1a88b7250550d67868354a5ab1aac354826911da256c2c0848f0a6a1c0a95fcac5178a48a4a1e52a38dc2218c3c392be9c7748a473f92d492471f043a3864b116a164ca53888112ce19e433a8bc5087a1f6c3f9923f1956386499e8017206608ac95389e8887b20ec3d0830105be0caa101c11f011e2d2c3c284db0406270c5218a07162a10f458192e50be637ec651886b110e307435482d10fd214d46b0443d950a1a7c2c98967087a2b1c460859312ce281c52189c3110e307444587db0fd24a2ca5f864d03aa19cc89a8ae90bb6165ca4687230b7910f65038a430f0e0e747ac888715661f9c3f48d3f1116109c5a188ed1246242491483df10d221ac32187b90412351c1aa80dd0381080e08f808f16961e1426d8747087a268c4f38a23151a080c54185f31bf6457c6518d4b183a1edc6b042038dc2080c53d859312ce288c4f389a3110e1f6c3f387e9297e222c339948d14fd080e51189e71346221c3f387e9230e080c445443d823e10f48ca8e3aa04b0fbc1f14fc192b6160271dd025087a1b8408f808f16961e1426d8747110e1f6c3f387e9177652f4445948d254638ec96484db0e8e3f0457886850d12332498b924d1ca138ee08f88870fb62d2c71d92c980ee4b2271dc747011e1e1426d811f087a409495186e1177652f444387e90fce222ca468b4b0f0e3f0458585f3262e524446390370f5214e4243821b288e1c940c88e3a9f831b84a5e8fc0a5471b845dd94bd110e1fa43f3888b291a3f045675025887a047c5a58747204a4656a0585f3147d10f61cb8b4b011e1e1408f84db0e8e4654339843d204a4a8a945ce1725154a8ea6186e1297a2eec60e888b291a3f04578443d814a02a451b826b0bc2165c21e8886a04b1b84a5e8bbb0f0e4a8c8125195811e2d2c3c2811f263a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2a71dd2d704aa38eca5e857f281638ac4458c1d15ba3dd455b4ec398fe0f0c7618a43161e4c0c56c8b11160622245f687291c56199417c84a914423b5648c892105e63362761d2d71c762eeca5e857f281638ac56e8b07147234d271dca471416271c56d92b7163115fe5dd94bd03324b5ca5e8bbb091a42442d688450afe1f74a68457f891a16cc5838d3501ba084c1e5c57f04c32374a5c4199a5ae28cc56e8ad7245628b467e86610cca199c67982f911b223b465f8951096e11bc243940281ab47fc08f878101aa098458d8adf033238ec55c83cb1c762ae43e08f591da24a2c5668aa3116e0ca41d290e91102359c22f869b1e7a103477a4e3b8f82000476a8e3b0a36528c8da8819238d066608f878104c22b7c58d80d523fe066455c83cb19aa2ae43e08f591da2221c5668aa30fb622dc19483a50bfe117c1b7918f0f4218c44ef81a11d850f2e59f865113ea2bbc7ac94e083330664a57426181aa47fc08f8781011e09841e58b0f15b23c9c55985f71eb23b446988ac7153a2ba41d286850d12397493f4f278f82000476a8e3b00ee01e4a51881925953b5659f862527550f2e1e58ed51e4e2ad43e092049dab1e047938747236e221c3ed92c90f823ff496b88870fd21f6ca058c1d11161b84a5e8bbb1daa16540c68b43232253c4a269291865232928dbcf2707961f0445a89670ce619d433c8881178a509476b91b7047e43728dbd4dd1bfe2ab47e5cf5915813c9e44387db1c7639fca234b5fa49222021e5cb3f0c4a221c3ed82da84c303548ff87c1023e1e04047826116be2acc7ac8887158e1f6c45b83290796220465291b70c5909863e087810e8e3c9c1308fcb156a48167ac888715921f6c45b8329110232943cf91b78a7a2f12130c7470f021b8425d8f27110e1f6c1308cd50f8218c4316851b0a424f5476ac59525ae222c44387e90fb63074a0586e1297a2eec76a8f591da241248c894f129da2afa8c8cad70bda42ee24682129dab4b5c55590fd1942346c18f82cf194a3b52130c6e104c13c9e3e08637167e192c96b90bb160a1aa4443888b0af61f6c9be8f26a1771b845dd94bd04c2192c96b940b167e0af431b8887111630743ed87e90796513476a8f759eea412276ad40b15622aa451c89d1240903568ff87c10cba035476a92e90c9622d44b38cd511020f7c5e28acd25222ae4197841d1d9d3b5604780d516262c6c8ff865d0f82047c3c08ed519aa18c4316851b133242ec40b93d5298a277c06585d8a17718c466a87c1110205f42ec92911ac93b5632e864f167e066455c8ed5111241ee20e842d159a53ac5514ed58cba2cfc3258b090cce19943708a4f14261fa45a1819915721e0456f848d1426273c3a3832f04250f2e3258b3f0c9e1f041e54213908e46443834199864a1f04a4384070425035604791ff0cba1f04000811f0f021d1c0cc80d525ce192c45a8967110238ec5e28ab30c622b1c9e58543828e34e206acad90bee2c3c5038a43138619745af8ab320f62c0c3328ed50c6e2cfc85d82bd10821bac37685af0b5a12242a18889209203541f14ed58cba2d7c55987c119aa46dc4428ed4a36f0cbc31881471f7234e445b8ac6a17719745af8ab30ca2350c2a188891dab4fdc9e58e5f874a17fc75f80308a872cfc15e864f1606199c3328a0714861f0412a87db110a1fa4046892f062a0bb456383cba6fa463c2ca42ed87c20e4c22141998cba1e043a382ed07961d1c3c087c105da19740cc92f10c9622d44b384bb1102210c1ef8bc51f963c9c7678ab48333197437084bb0e8e1e040cc85428dcb0cbc55645ed865e2ac22a1cbbb0dc23b5472f88890e523864a6f8dab05f22b9c68d8a21041e53ba0ccc65d0dc212ec3c087470c6e066472f848d26f112ee3e087810c9622d44b38881231e0984318817d00f60b642a188190fe61b6c0d093c68797176c2f685e50c9622d44b3882d0daa074c0e688190b1601ec97f82a722c90bb632e91b70b6a0bb450589c715b6123483d8b050cca0f2c42086e50b6216b43518dc9097642ec4a643cb8cce1994246865d1f962ad44e38a0b148e1f0468d8ca1059e53a444490491ee20f2aa74ca0b148e19743c387db110a491c17582f729d23354318862d0a3614849ea861ca9d318dc2d685b3108a0d2c1e442ed8cba1b848db94bd177616d483d8e5f03323b5444487291c32067c17c855f29d2123468d8ca12122078c1678b431fb60bb276ac65d0c5a146c29085950f8218c40a38cd51cbe1b8413094bd17761f6c44285630fd24f5476a8667091a346c6509091059e53bc5a154f197761b8468d8ca1059e53be7b88f749dab2ac487f8d39063e329456241999cbe19743708261297a2eec31b819911121ca470c819f05f2157c2468d1b212216b40f18ed4a9d328fc4694199967e0c9431b86e1297a1f0444285630fd2066433386a70c6e1b84a5e8b431eeb1b84a5e8bbb091a346c1e5d1910b5906665588a3f11a6123468d81990b5a07f442283cb07a20f7c7ba4e5f8cba1b8413094bd0f821e1c5198ad71556199433394e9065e211c72f8885085e1ca446c895108dd397e1978631028e3ee469c8e5ea9d32aac3278b3f29d222245a9944d29db2a54a75cbc5074a3162a74c2bd0cce199451986e1297a2eec43187e911b22d0c4a8897d065e211c2378fdb1822) (ReplayFast.packedGroup 6 0x26b41038ae304260f2ca6946ad88e63ff406a8b0d15a22ca458f808f0a1e1ab4a1391498e8e2c5c5928b290f921b8450d89d714ae33cc2f984830c7a32fc47290bb0f022b8c2468d1b040e3d8c2d880d70c5a2d8428594d8a1772c5c50d89d7151e4d0c10684870b5635241a883331199120e59485f3164a1d1c58b8cf30f921b8450d89d714ae120a7fec8b51d851ab606a8b2515a2023c58b8b1f0dc22ca450d89d714ae1d1c31b8b3f0c960af458685f319e6509c241cfb3256e2b8c3c08a8f2686083495e84871d9251643708cbf16ca120c4a58b6112ba1ab4331947e9d931f7c394855f1b6d143e3e09091290e2cfc7648fb888e703540478b1708e6143c2084ec98c5205848a4899c8a1f2cac1ef8ceb164a143c7fe87a905ce21bc97c8ec89ffb2cac1ef8ceb164a33545bb899d235e5312287d1db165511ce7fe808f01aa2c5c5958ad1157a49543db87b51dc20f946758be7163e1b845948a1b13ae295c69f863b197e2c342398ae30bee1234a6b8d1a88e7254c56886e11436275c3a38781151e27f4553938315e63f442f091f317520cf419d850f16c2121c25984729ffb03547fe9091011e03545958ee116a22b42848cb7719aa38a44ce4ffd95a218dc6428b2a9f730ab41ed4f758c9a468470b8f75055a1fc43f98fef02be0f6a7cbcee110cd3dd615694871f2e49044ce4b858c96492443e85910002154431583dd06120c0441d4967970a259a7b6c88104363012761c64b110220947618c049e4f05641eb4ec38c96532a739c401249a46847414e3b86421fcc7394cf7841a0e5c1a64cf58f82463c67a88810c663f5c9df93fb081a4f1a67ac7c10a364a0a5ddc7d7081622024b3c9670f8201ec440817d0c612e163eb8881080e01d43188d6505b23354a53918f0f42134c40c87f30bb21b6c36a93c7039a187a3ddc7c90f75277e2bd90708f771b8419780dd0732211c6798f8f006633d214fc01921fd0666926845c823f3db442340d581aa06645908b1b023e09f632e8e2a823f047c3c091ff01aa066414f8b21163609f455c87dd1b4248ac5a98acd20f62a8c03b83a50c6235941b8427d823e1e048ff80d503320a7c5908b1b04fa1eec71549cd91ea0bca3ddc29f16422c6ca1886310c5a266491587bb264622dc202832928091eee8f894c884fb47fc5bb819901aa047c45a821b180a18c444083d3080a101c9cf89df04fa51a214fcb2115be2c6c3278b3f0c9648ac3dd907b15720a7c31386850d122e1481847bba5d24b6214fc64f24922cfc192864b053e4c8c45b940526910a7e8f8910707aa188c31490c30b9d066604780d523fe047c0cc865d053e51f22bfce2b16210a7e3c08747053e197463f84d51116221c88c82fd08620cbc2bf8a471416271c58c87e3091a084c5a1457f865e222c7158bbb297a307452590bb20910a7e3c0874718fe095414f865d09aa15fc5238a0b138e2c642fb8cf31942222c44387a90f5e1f6c3f287e31a6a1eec7938b048f7722d433a867911021874924831f0b2220ea2bfc65d09aa218c7158bbb297a292c99793e51a36328433982cf0f751356a738ada853f18dc59f864b057a3b0a0ccc0d523fe047c3c0808f0e8e13540cc829f16222b649818b0f140e290c63f8cfd145a4c3c5f08e2b24564fdc11082f9094a157c0cf93cb0b9e4a848a588d2853f1d1c1e18b1115b24c0c5878a4318fe33f45168e2b24560be42af84a914422464490862d19b2142c17982c50f2106663a3808f023e1e048ff80d509aa066414f8ab516322b6c4e38a0b148e31fc2fb848d1a3633cc65087af0afe2c144d9c32f040e34d467b88468aff1ea455a88b511020f7c1978c8b219629b4a1983b103ae2fca14fc0d50e8e023c08f878118fe09544d9829f0fba52f471594d10bee3bd214fc9b301aa06643a3808f023e1e048ff84d5156e31fc12a848d1a3632843d482cf0afe3b4414f8875154222dc19483a508be3afc3188881034227322bfc7a9156e272c52588631c7615fc5834e3b9396283c52588b5065e3ee41098885085e288439449b381aa06643a3811f0f022b743ee8aab19fa48ac5a98221289a31bc54a41998e8e023c08f878123fe035426a8c7f04aa066456d8b191c76271c5058a470bee346c0fe8cf31942221c44587a90f5e1f6c3f287e313662c1469a8f278c7a292413484270d5e2b242bd92909c772b6c3a389c71416291c2fb848d1a3607f46798ca10f521ebc1038d3513662c1431e86a31ee232fc27488dd1ec6422402549b396ee22d44408407001e4924316939f02be16442899479131106668ff8747011e047c3c080d509aa0664a738e2b18fe218c5258a0f13964cbc2468d1b19424f943d482cf0c5a26644d987bb960e28e43dd8d3512f618f447449b3916a22042e783df0c1252a20ccd1ff0e8e023c08f878101aa135463f878104aa1d1c0cc89b325ae52f471d87dd29a23bd624690909c772eec4318a4b160e346c65082cf0aff15fc31e86391ea526ce3a382550f02066445a821b180a18c4440815f07be101492485910db61b540d781d90256176c30482791666519c3ee94df297a53420ccc9b313ee2b743ee8e3b0c5a142c3c887af033138ee51989f7116a086c6028881080a51cc55f44d598fe095431b8b3f0c960af47618e3b161e4c0c588930f28c622245f6872909aa)) (q (ReplayFast.packedGroup 6 0x8344e8859710c6290481b899317523c541998487045a475c2d584f4a2b71d1c0478f9722b51a8e5888b19160e2b7457693e5095e12346e486a323c527e63d789f8a35f32a464a8ceb0f5647e4015853707be05dc16683d5197e0a3c4a98793237a1e5a8a5d14b15b146465918acb19ee32121afc72d06be211a67bd3131645248e6428ac685a7023ca07808f05a63db484b919109b61e0479d865d0d0e1d1c63f8cf71e1a465463f8ab3135627bc55a8ab715522ac45569315124629e49a989d119e62ea43d792bd045a16ac1e54cf7865e33dc8f98ae899ef0cbc8f9832f158229fc1f08cf6a323023c169874722b7432479d868b0d1a4524449514b961e34c457451498fb61ff430e8017002a0064938898d1b56260a864c68706b1425e5968687112937be197839307c2106c4238def212d0b4e7b68c7f011e1d1c44f88ab1e7619743438b2d21763b0c8ca89d3142e2c7458a8acf15762c2c591859726f6274486488470b7a1e0419d833d09662a3446682d311c9432658e85f30b2e2ea458a8cf314a6285c4e98ae1292a13bc2578be1091a1ebc331872d05f6500c5b350bba76250dc97293130f5649546dd8ac4a137075436d50918762117a7feceaf07ad248e5598ab50dc2248a37cc5230df13e5e047889f109d3dd635482aa9edb023c666884e9e770d640474ecf95c21c44a594ec395e251745608be715593ace4f2897313da27845f34e9382060102702cb6124dd360e1ef840526ed350e1978abc9967035c4d64c7b831e07025c2c8451f192d563708b93135a1c0a5a3d33715dd277e1ef8880936718e42d949679912297a4aec39914bd253e18381f904a520be2cb88179e3e2ac23ddc8450b5d16a67028aa917ae2a42287c41d07c20cbc76744fd908e12ee1a28706856314a4914417b8ce63a4a0abca5f14c22f9c53940d58c92163436a408f811e1d1c06a8b1f16522c5c37081570cba47fc0bd878105620ca445b92c126ce19cc34286891fde120c55e8b0d15c6286c4eb8a5719421ea425d852919e6165459287f3194912ee5ca820f1365120e202940507ad0ac606a8ad102f61e04571825502ae19740478b17163e1b845948a1b13ae295c3a392c1091a0ac45868d1b1942274451c82cf197e239446f82071ec616c406b80dd24290ac6960865d0ce620ba0bdd1ff10c6023c06a8b17163e1b845948a1b13ae295c3a38a8f02f622dc27e417b811e0354594815723fe1e14158936101aa2b440478b2902ae47fc3c282b1161a197496089d1162e2c7c370817b25462ca458b8a8f0dc2455c3a392fd0a720e744eb8a57164a120c3e490bb11c90ac6547865d162e2c7c3a386730cea19e42c98af31fde0e5c96082b1118e2b443d4832126363f446558d8309750ac633a86791fde22d432588c71e121ea455e8b851101084e5868fdd1655055e04780d5162e2c7c5948a1b13ae295c3a38157042622dc1588b0d0be616a43c0832915c612342878abd102e18b43188cf513322c943dd8a750762232c2068d650bb2253a465c8b7110211840e88c04902f2c342f9863710fe372c53a86ad87623162287c8b70e8e10142878b251eda1b8450d89d714ae18dc59f82bd256d16a606a8b290426055c45b8863011e2c5c58f86e11436275c52b8747151e13f61068397118e1c1c3d4848f090e12ec27e8abd1e76426c64f829d25bd13f6202888107aa2cfc16a92b489772c5c547820d163e1b84553832d023d0ac606a821302ae22dc0478b17163e2ca450d89d714ae1d1c3258ec312ce10145e28b25157a164436d81d70f7629d2109c0d505622af45959013097603541588abd1656055c0478b17163e2ca43a382130f022b8c2fb848d09fa4c6457989df291d13f655e832f07d6467c53a421391822c5c58f86e11652286c4eb8a570e8e1e1454784fd0b26075c36a821314ea18145798fd1108e51d4514833b0b523acc8cd848701b611ce2398cbe8b531b84423833b067a51d43228cbf12a61ab45b08c950b5112ee06a82b1157a432459544739ec64ab45b042b181aa055c0478b17163e1b84158847316ee424466a924d133a1f0ca46447396562c5c3a38ee125ee1e0463d8ae2856318dc06a8b2b196618dc06a83c31656023c58b8b1f0dc22ca43a382b1161a05ec6548b2508e60f5c714817f02c2350ca504473962e1d1c5948ca90dc251d42f98a1b13ae295c87d8d3515c61e0454792fd041a121c4c98b46856318dc5958f751f2d084e2ed85fb1195055e06a808f162e2c7c370847302ae0ac455e83df1652509c19790e3069e2a3c90e8abd15a21d1c668878115c6286c4eb8a570bee205c25d8b0d042618e44d94817957a0cbc50d89d714ae2c9442385a5256d1ab624385a3108e0cf419d8b608563055c23980d5011e2c7c92487d50812101c8ad8b3f16ee2674a4680011652509c5688b170dc245245868409080e456c59f8b77133a49243ea88b50b224afc007855115c6057c2898b551a35055e23980d515a2023c58b8b29163e1d1c7fe8b0d0d5a2574318862d284e4d848a487810f8233548c7851b15c62664440848d129e205c2ec87a127aa3594158815692bb03540478b17163e1b845948637167e0af410943cb997e2d94476895d036a531a109cb0d0e8e17cc55e8ad11436275c52b942726c20f841978fb31e1233447c78781233e) (ReplayFast.packedGroup 6 0x2ad40108773161e1df456d848d0efe2bac7db910f14da4054504d45f15690e260108773175e2e2c1c48b170dc22af43be8a0924de3f4478f4a0980421dcc5d78b8b07122c5c3be8ae3091a2cac55e877f151e2c3431d832f07d632646ab8deb14ea0df45798ff7154d0e261c480210ee62c54370877d15762824937933715e128261c4802115762ebc5c5877f1f6d0e260108de30ee61dfc1c489c3140e290c5598a85065e0fac8328a6b202a2b1c9e5838f0d410e26010877d175e378c937877f071228244d58a2b155a29e498a89ef15562aa42ef848d14520e3c2d690010c863582504c77f07d63cec416ca7f14122b021c4c0210efa49bc3c38747071226ac5158aad13de2aac80094da871300843be926f0efe20b46ea901519e229fc54b838914c9405645d83b503ae18549e286dc905b1dfc4168f3b14fe40545325291872a355a416c3a90efa1dfc76381d70c2a050c0a2882d0202193407151cd83ea010a6f1d1cd1bc54a2e55f942d17cd4a0e8de8ac0a4a72ab455591bd156148d62cb8a7ea40b494c2e951cd80422ebc5c5877f0efa1d1c7db89ab145629e44f78ab1286e2aac69aca290dc251d42f88d349bc700843b98baf17161dfca584c7d961e2c1458c8dbb16392ebe63e91cd00421dfc98b80210ee631f48e6877f296200843bf91cd18fa1df45d78fb715552ebe3a380210efe473463e94d51f6e2ada1c4c42d07122eba698cf331bc62c5c57492e71a61378e24692ed1bc62bb458391bd8cc227d26f1c7ab0fba36aca2e886698fb00843b9877d0e8e46f4010877318fa47343bf877d0e8e49bc6f18af116562b8458a84af2696304a6f1cde315c62afc91a8aaa9bc74814a6a8b251396283c5258a8915da2b2c6f18a29200221a43da838f1ac148d68f18da098fb4734010877f0ee61df43a3926f250631fc63e923518fe4a2c99b8aaaa5170ea425785970bbe4892941cad315e22bb4a6a8ae8a4df181c60392538b9e266488952358b6a31fc9f0923517c2490653e8add19362a5291ad1e30fba12bc54490b91541485657987dd15d948169878b16a3ff123498851e395ba1f7457151dba6062c5a8e6c021238f229444a51bd98fe31f658c8c7d163946de16e82e308b92e0e5c1903098fb2c3c63e8adaa32316443248ea6a22718b48898634a2b718ec9cd4cb381be32ca8a4c0f306c943fe6ac8a60a1932ac45548d0f14bd425e2b88526a06747cc5604163813a007428e81630c693e5e54d8c8914b93dd629b94c09e771b8499b4d998aea15c423d80989a23242c0e04ce9915e2252673d1a10c59032e0658d110c6a150431842db8a420b6a667cf1f15752dbe19a8d988fa3146c5b747118646115a30cc1a306e1179655d8af119d22a9227ac54f0c590b4e69d8af080430b4c0108b1b011e3cec3ba86870cee1794577865d1a622b7a1ddd4091635008616987770eea3b1c0478711109a3cec32e868b0d1a1a1c33b861919ce3dd401087d1184e056427a83d707be49340c18187199e0eec0a24ce78eea1bdc76f801924e243fc00a861d19ce26327bac84d10460082388c2d3109a023c79d867705a61dd43438b350d1a1a2c32e94ab20662cd47ba87111f2e51727bac86b10ce3dd41ac87a90af63df2819cecf1d862cd4a2b8f979a624ff27b6c1a102f24f1a48ec63b28ad16e62a0863486b30fac87e42d3811e0b4c1ac891d23090d66169808f06b23cec6df86f716422c9c58d8b130dc2293c3a391ae86b30b4c04785b906b2247694e8dbe8b730b4c047891d115a16e2764ce17231d2476047940f05a62c2455c8b271f2a2b322dcc35908e7376c6df43cb8c6e18ca169c08f1eda31fc16988ad219211cc5878b111cf60f2a239c08f05a611cc4568e7a88e7023c16988ad08e616e4202941f123a224a2dcc2d3011e11cc3a388ad212e43247b68c7f0b720d6432e868b0d1a46548d78cc90d471ff48df45b98e8e22b463f8b191496272c5768b23160e33dca2486a328ea165c2d7848d0f022ea45448a29112a197435592350d5111ce3a3808f05a622b48648f6d18fe11cc44885b90f023b241ac868d253a4cdc87e4ec9955a29fc1068397065e047a2dcc8ad112243243a383590d1a45248df44738e8e023c16988ad212e43247b68c7f08e616e4764933715753b266548ceb07d650da239ca4b141e272c5768b23160e33dca248ab728ea165c433848707de45bc3db833b08e50f2e5748a43138622b43a38b311d922b643c08a85112a1974345868d079613d454e43cba57a0e2c11583ca9d9339dc3ed91be9483178457845bf948e537c51945b995ce36ec57843cb8e5a16e46f285bf066e0ce41e544f5a4a647321e5c0f518b50b4e0478f9721920b4c7b68c7f0e8e3cec32e868b0d1a19dc84b919522b6136c3c084f507962c3c5428ac716062ba495e85971a5a2ea42de84b3148218dc6ed93731b6f005c00c89829483274450389c3275e3ecc35586a9031e14c4a0943cb98fe19dc84b865d09ea3c34346868b079618dc6ed9373002e0064819820d014245a4a4943cba32a0f2c6208a4114162b24582861d0f9233cc2cb82eb1b6e16f2520cc41232a52f4679859723364de4815848721f21f245ae43cb95d62b9c4db89fb158229fc67989d1257a27e476483ca89eb3c348ca8c7f16222c6450789cb15962c1c5448aed2322))) (q (q (ReplayFast.packedGroup 6 0x23b4948c7e104622fb2945d43728a94a0e3df918ea4df48747a98b548bdb17b499952059fe62c9a8bec32f148a0f848cf8b26831321240c44fe795ae2afc7f38a62a0e331fc4234e598ba639642ec4f958c16174c8be85ce9ea34ddc5824eef907e3a842ca418990960622771c29d19b13b765688b2b157a4a2c53a4df599560a2a6cdc6171ddd360630a8c6499e312cc5fe4c65876e21825e0c32f21892e5e9fd88cf0f4914160c281ac83130e240c48505162a2f043038c65117e20b44308a7307520ecc06e8aa5151a52445cb4c658c0e174c1c4926f13fb22ec2c989fd10c12f062828b15163a06241c48af118ca22fc5e088bf162a1b84308886107521792632c50503120e246328af1162a2c7445d862117832b8424ec5df0939188645d861110c22f043104c658a0a33b25c5c8a7112920b645f8615076a2182282c189117614141bc882d075236741d983b524de37545c58ab314d60fac6404b8b9baa28345c58a7914be00b45554b8b99e24d4c53f4a0d950e29b40168ada905b14140c488bb071220b430385d324de164c4fecbc10dba1b540c281a303b120b60c48505071220b41d683af141a2acc53c8a5f005a27f2506c505105a0fac1d68357171628348788a849717141441683af03120de41c48b8b28b618846cd4b8b8a0a20b40c48611075e0de4a2d8d9a905b06242828379105a2acc98a8aa915222e2c1db8dd5295a29e25c5caad156a0e2452f8df513fb2aac3088d80905b14141bc882d15922a7c5758419066a2dd453683b7141120b6282882d158e2a7420c833517160edc4fe8a8497170de45748b7514d520b60c4850518ca3d4456083e517160edc4164b8b952e2b0420c89fb146e26dc1c48a651b022b4c5c58d2b15e53606a2d8620978322ec2c98bc10daa04dc6c046219176164c36e86d5030a46840ec809d0136188441f883d0f8a2032632c18911761a7c1c485db0c22185476e8f51136e28dc4fd8ac118ca2a5c20c8b8b1a563b8a5c5c74b091a2e2c9e94f519baa33c2282c1890712141455988bb10c21844555848d0c0e2ab430a8a5f0bb62fa2016c395005914160c483891176218430385050c2a184402a86d11ea22c3c5368aeb238a2b6a7a8c3eb065e3d44535906515093d461f5832f0bb61b8476e93371e774a4453f46d186520a2c14681f523ea087423082e50da1141628281889dc73f445718af314ea37d45534505871222ec43086150c0e18442ed945b0a0a3b8c4e38a0b148e2b245368b1f286634aa282c9c3140e290c5638a6b0a0a2c5a771cd9b1dba0e44560849d157d3b76531849d14c9366e19783eb175a366c747cac114c2471455f4d9b865e320453a89e3143e366a282c3911b350aae20c82aa870b0dec1bf8a6085570cd41c28b748313471c1558189161626fc5018a3f15622c34562841d0a0a34ac5348ff7153636ae1bd86a09a570e4435045058a0a062615581891a562aec5958acf2772150c3184d2b8556247264cd3fd26f511de55f91d115950aae0c482ab06f20ecc1d483b51fda11dc5858b031562284454144779baa11dc64c85d3115218c264cc5db0c164cec31d8c9888ef4cbc31d93428557062423b82ab0a0b2c0c5588b051e762b9a24ec6e1091a1d2c6d590710e061f6c7a842ab831211dc1c488bd10c2176c1558ab5163a2c3c9fe8aeb065e165c8b74477871222f4430860b0c6218b44cc85d911de3592155c3890312214431882ab286e0cbca2e863b19e248f2155c8bd10c20aac1698e1f1bc622f46588aad0cc238ac4438ab70fb6117c477832725950aae2ed8617277e4a0c658925283130aac45e8637093a062423b449d8c6e4dea0c4c2ab117a18dc282885510ae48142e785d319c212fc88985410cb606240c293811f6e0cbc747849d165620ce76e8ad0893b3b8c2e9810d021e1272282c2ab117a35ac31b838910aa215c6959381278a22f47db85051e663e52282c051222a14142c4883309b20a3400f821ca5170cbc5224edd948a29d2155d38325160e24430863705564e047db83b7075a3b8c76e528b8c6e4dec31b928b0c1e0aac9519381a8ae2aea951d45725462caa917cabf245e2982945c5db0c6e4e0494582ab85562c2a945d3c7155a2af49298e4925154f1e7ca8e49278b515c896caf1225a29ca7cad2831f2a4efe57892f3275f27d4570538387124e0c1d983a9076a3edc6b98a7914be4c84548538390c24dcc1948fed2703176c31b93810c16183c64c53818c6e3edc5568abd24a6185c9b2cd3b14bd3b8e771945726c94a2e8968a5ea5074bfc58b4f95a5163e54941537b956a52d458e51bd954e2a548de8a96a6ef2c0c5868a83160e36cc54d5373a6ce4dcc32d53678a9e4d9a9b9c18b030a11829b3c547107d4d4e1f58d5699333edc64c8ab2a6873edc4b3d31512cd4cbe5788dd519e22c5298cc75315094c4697984ee87130084424838899333edc53c8aab14be123464c88450b594bfe5718fd11a4d4bf657688b1160d4bde55a92e9963a4ff465852d986fa0e5452e41819abe00540c052c9918e29fa66fccdf15754afe7848acea56f4b949c052b58c6218b44cc936ca55b2aec5958b0b254729cc56793b91fa50b4e1698a729bc72bcc69d8a749b6f4fdc58b4baf891a2b8a514c0151b6d0e261c48021175e2e2c55a877f0efa28a49378fb69453) (ReplayFast.packedGroup 6 0x452a988c5dd0b2e4bcc9e291e5262146b60508851087e0ea41b78371101e01dc03c87c3291a4b2c89592b30efe396c8d651a7960e469c54d53c5954a44c4539539587523da28b7c32d22dd4bbe2908632a59f29bc8918aa0a5932cac9a58b1d162a2a344388aa4a4a7127c4528891225a49c291cc0931abe0ddc8bb5225a20e0ae25ccc4b3173109b646d8cbf009a0824136515b893e22944488ff5225b1a3444a40a190960282838c1b50d5d26060de8fb513013ce6196842306f64b3a5c6c5230e1d255674291071a0a03322b7c8870fb63a02050c84926c621240508b8d12aa15a42b9915b0ade1974428843f20e23b248c781590f5218cc31b92db16162c7491e912d1bbe3ce45705071a9c648948388fdd1c562c1a8adc65d163e2bcc5868fd1165618ec4fa939515c63ce630b877d09fe11f46f54b8d90924d8c42480a112aa214421f8d9b1e72456c4248b8ca44b2c3c9fe94e4a0e341c45624d9b8a4250d47644ced961a2cac7708ca292ab02844248851087e255434d86971d0a06a40d58eaf07ba441c319841700ee061c0668cec92ab21240508851087e403c6cd8f39277a1bdc4aa915ba6964bcc443495592aa2e365c68ac927fa32125c6cb8d22b534c63a58d30a2b74b9c2bf4b8da2b62b145c68b06a2b73f74838d47b1595366e428843f1092403c6cd915b0dee31fc8388af11a462a92838c9550b2e41c41968a9f153651ec550515b85220a7c9388c3f22ed366e42480a110a210fc5798b0d1fde4bbc595863b1a32378c0679109229e366c37b9330a29f07740c18f26a2131bdc993500f8136057c31886350a823abc6b583db26d233b65a38527003e0ae25a3c523056a0252050c849093e229444891c70cba1a3400a861d0032005c938803f0142494c77289f525161df430b8cb88ee703d49ff46778c2a48e2239c8ad08e646a221fc43f0d822c6c55c87730cf219d433b9031011e33b45a386e10dd22c4c5908fcb91820c843df87f3106d33b6360843f0ee619dc55c865d16523d6456647738d822c6c3b986e116262c24426915b164d1dce9e286c1887e33b43b986750cf219747e5900f0c3a2bac45f865d138a0c845369131153e0ea44258c7f0d82117a807c6e11b62212c57489f515b138561d98e149f9719dc32e8fcb163e50cc4454fcb8cba19dc370900f10964f2c44547738ee62bac99b8ab48ee710fc67686750cf219743b98aad21fa3f2c98a8aad1b622aac25785df23e637541d492249f9721247e589f515553f2e5548abb229e31423b9c8490ee53cee30891088ee70cbc21f8ced0ee647cc5784db1938a1df496447738cf219d433b865d1f96271479d940f13ea36c43b9877d15b136c69648db11096452a964c6110b2600440298d4c938b22fc41681d7076a18548f2877f1d8e48e40a281430202357c071832113893cee1f5832f25921dfc99b8f3b14c94b2637a83eb065e4cdc9388a65259201543688f3aa593184462880110f524b22368c3b30da200427e5d3371f962bcaa0acad1218a29d2628c8bb0efa164c62852f7958e43145354b5d863e2d72676cced10924bdc3708849240a1b8442594be9cb722f41d983291d46396c34d5413909250daa07c84b15d1502641e8de19bc220da929c2911fea29146644ced99da2ad45828ff310922c72676c43f19da2124a049315156250dca078abd1912297c8f29252a81f1a2c346849f21f95026424933728322bc29e9c5a5069d4a2e00a8019002e26328c8c39114b933b68c88ced10922aea676c43f232219746768849159e3d645954ced99da4646431919125154f1e7d98b54a40b212c55951919e3e165ca0c4b5d8efe20da287c863217510fe0c483891636481428793c70dc22c4c3748b2127a62ca43df88c11572213459383eb0dda1bac1978aef0b2e284c52789cf087e29c4a358adf2322177c6c6900116ba3354318849b028e1c6c0fe835301ae2dac8248c1e96bb18dc8d085af1f660af45ae54058646085c65a443f81ba443c21f8352a7ef184c0e686d88a1f06249e38acd03122c6c3748b210dc206245898ab9240a1efc9e9850f16513a6630985931d314f8665f88e516c2245406b834f06a60e3c10853d391565052902c18915722c6c9e386e1162621349028b08a78f06249e2cb47157130662c78c18a77f037c31e85ae9eaf1d347ab48e38fca238a09ec74f02794e9e2fb8dcaa4db180c9364da78eb6369a9c1c69f0009031619980c4a59f0d9407a80f3259d37be01d8dee96b30e445ac422d97e208b2379c5630de5260679289809f63180c7d852a5884636aa368c8c10da1451e054914689070c7424150a78bbe429a02bc88300ad405680a882c9ce723047394131815204c227cc4cd09f1472604d92a49b3b22f46ce4e3b845647226a5c7491a951b063608e3aa6fb1d34a61421b8ca2086a4b4c07912d14af637492bc9a1f17d468751538d0e454a6f8c8c11be103162cd80c498db22e46364cf5916e33d2674c68319d14b7e37692dea6f71f5c9be52bb874a4aea7aec6091eb935de2c98d769a930e5c6a44eeb84963baa9bbc3c3274d4c9621d8384977722dc5dd51bb8ae64c92858c09f216114ae29591ba80d30b9c0344cb5876232d29a9c0df0c7a466a9a1c0a70152112299dc663036a1aaa997c4250fd22232951c6e90e923c5490e8ba9197e)) (q (ReplayFast.packedGroup 6 0x1a1493f8303060e0f7470f88bd08bd06060c080c71092212c1d480a11e7a0dc40878db913620dbc1bd93491c3e22f422d8e2787be51a26dcc60b1f2a33847c9801686f7203c03c851b0e4a153c8fd912a8303028406383a906e2043c75f836f262234742ff80930062147431a862d02b2212432d85470a9e22f4194877f107d031e0638849109636e40c093171f6e52c47f68aa915221b84a3341818142031c0c4865d109236e40c08dd510961a243428851076e389c63f90bb19322cac9dc8acf154a3324908837b06c60c7c7594e279d62389a759c221195d3ac696d94570f5218dca1b94c50df24ddc82a8eb3051e48fc3d04e279dae2caa6dcc849018e36e498b93ff1fba50f26dcc0a1018e4c440c44cc5875a347493f49eda1764ab223bc31f047e0a2a0c0ced71db9031e05081811092212c66280c70cba1a1434489231ece197434b84769247389c595447788ee260431d8c8517ca15bc4f64477959e35c423b40c7998a212442580a1018e182c0c091b52592248c7a84cc59092212c063877d0142182c0c08d7900a63ae46dc865d25fe494c80784bf0a0e15ec662946925b60fd44328eb0998b2c2c5678a730bea3312807ccb91c5e1734a064db9909621243058f9519c2403ca3b89951b72087a75cc6f725fe46d234bc523268a1fcc8fb4477963a2b3c5468aa5065a08ac8b940c7830202844288849109611dc06394632661031e41980c70cba1a1434486971c4f44247f74697906650d44c044779092212c0c080a11af226c434b8e2708ee2b22713c84b109226c41fa94688d2f212405080c70d0a1a2437b92ff268a005c00a885d0d2d34ae41f8835060a0caa438cad915b6478c53e8871152931f63a98c9a936329cc58a8a8d005a2b824c0cac518722a6a419cb1515c2123497a4181814231f44c089b11092389c5958aa7208620cc3428689030126c64c080a118fa21247138eb926ad260642580a118fa26044248e27208619743428689030234ac49189b11639060630583b700a2060418f914f195e38f40a2830702064b4407150439092182c8ad8ce10b9e174c1db900f097e040c6af8e2f063e08e465749238c76248a758cac719522b2a4c0c0a118fa182c26d88491c4e3ae469591b50d0a1a24a1a8a73159e2a944c08423056a53147588e1707be410a8dac6f719c2174c8078d5e9d73212430583b700a23ae437b8ce1201e060275cc0510d0a1a2437b81809c4f182c1d6931128b234746708ddf821e357a088ce2f0222389a4c0cb1d13a629cc5678aa5142e17d42118eb107e20fcc6ef865d265e22343f389809bbf46d45f28eb898fb212463e884b162e2c7c5718ddf0f524cc405080c70dee463c3448feea8d321ac4348cf70f564b92917d36d0c6931f663e884b10922144917946398fe518c5648a9f28ce2c72a31cc7f2422518c23b9467865a0fd41bd884727a621aaa31ca9d152a3bf46ef521193a648f45678aa515c2294c50b8b230e96108c196837b06c6047c423822f041e3d8c679921092474dfc6dd8922a45f212405080c70d0a1a2491794350dee0a7aa2fc7a925b550d631d8c850dee0a42917c6f71991031e37b80c6a3a348bc5634c7d909602841d68d1d10924c4406391d118f950b66dd8b18a3a30284a2c80e7075a34744249311018e50b4425943523a151661d68370a6230eb468e931125fd031e6cd900f018d51264b08580a88f2c54570874b172947465818b0b15ae47445835311875a34749885435a86a2b3c23bc477158d50d67ee8d0f14e550b61d68f3ca78b173c2e991b509864f12a12c5f10bea298a8d6c5cf0ba626648d64d2b937e280c51f8ac516162a6c53484231a55507e6428aa4a8332ac45628a69281f0f8486245a18b420d3a9ffcfb715514f164548d758c6a35d4318535796562a9c419c32d1065456e2e98ce10196456a988c6850d1217240498bca96b317d45ac52ff8d0a1a249ab52cf842e1c6a929c1611af2043406683d7030e03928deca931536343c52e51b58b9e174c23c91ad915218d28d3c2e3043d45be2e789990c59456e2e98ce1201e04427f2c3d51d3b0b9c20b4d79875e3cf243cc8792492146c8da46978082010c1b940a18d2e494c0504d3188be11640c181da81431a5c573884915e2212c57480a11b762bb2050c69701422bac4258ae90dc2214421f91ad152e0cb497f8a7f041a1d341be811e99ff11bc5fe4697814222f434b849f11222254896861d0cba48e414f89f522464a2c8f2915a8d2f212c4248fe518fa3f94050884b0d2e165c8d3859718fe4f1467f8beb154d33fe3308cff23ca34243ee92ce8d2f214421f80a11fca1a5c424884b1d3a2c0c5858d3115ad1a5e1d4837106de4794058934907ba441c34b8d789d3b02841d4837101ce3f94425916f237a22c47708ddf15c6479474e8a74a37b2c44a3d8b16a2df02841d4837101ce21240354fe5909621248d6916f0b2e46f45818fe5153546f62cb8851087e02844258849235a45bc2ee93110c764f148de863b0bba22f43308cff0efa34243ed8f49064e4b2c03b840324514bfe42488bd06521dfc1d98e5b26e6366c392863100f201d43e2840102be1bdc41f84610126165465781daa2df2c145878b1d27fa2a7c2cb85dd22dd46f697f8c8923ca29d267fccff23794f162ee8a9d162e19848918a6b23ca) (q (ReplayFast.packedGroup 6 0x3b1c4198677094613566258cf92086283454492d92211128e89c880e8773031c42586d1014109fe05088bf07520dc41b783b904fe19d433c927e87730c1c18183dd08be075c058427f8752028480a915a818f212c42480a11176031c33a867909461354308877d0b2621846a6827f077204dc79d84fb234109fe898827e89ab128c05080c70cf219d432e884b1092135471389230dee3d9a26ac4a30142031c33c8675117646d402a89890dee0c7c3bf884b10922e343ec911716b9128e05080c70cea22ec25186110efa164c43092511a99128e05080c70cea19e4662865d1c4e1bdc27b884910963d4426a888709460de41d78a0d2211128e1b880e71b2d031e42588490142136425180c710b6312c4199327260e21c476f848d1de635c480c8c95110a4d1a42dc0c70142212c25184d9236a01548da877f1176212c424934902be0564a2587d91312162c4c686dd23422174192828d05ca3a823ecc31f171a20dc2a48bd50fb118868f18ada818f028442584a3018e2f2c04f8d3510b60dc4428884909b2162c45d898d0c6e188465c934890b722ec42d885d16ad32e662580e701620ebc1b782211b31188691e8ae11b5a2bc2251c77d0c41031e424884b0142031c9de9369269222ec26b8cb922b6512c058885d0dba1b641bb85910c520914251847b008532e65e584d9075e0dc41b780e70442212c625884910a232e46ccceb91b2f312c8ff8ae9161e165c2ef8d96997331fc91e8b1d2922511a5e5c0a1018e22ec425877f229e46d43108cb90b1646e40b0944b01621b6c5e58649234208ec25183251b3220f28dcc6310c6a46841928898a2b74d2405883709973357ca2c44d9909621240508d9b2272136497c82ad0f8a1bdc3d087db22b646d40888cb8a36b22ec3bf8d80a2b7366c088898889b3212c05086f7018e00646af809309b21284a2c83731aee0ebc6fa514f875a347289cc0790c921c923d1d2b31c2e1e8a13fc77d1c9209fc4c4883d107e0c247f2d1171fc944c63be8e4904fe26243f9883c9e931ba43c94c4b98963d2456c504398fe410c8ff9130941b4c0c3ee8a0c99f32c7c5798ae3095e33e2898cae917c22c3a884d3091621441672b8c26a087490456d4677a02a19e433b46d191761dfc3688d8100a940667b38ae3162e53545924f5195e24ebc58e4f49a6322c3a779d307111251c46be948a9dbf2b2453d8acb19362a4a75ccadb15a6478c8dc4e599dfa52942119104931b263430a86d49c4f197433a867924e24a2c4fa861c9beb3fd496a8a29005a4a2a69ac32b1a630b5416f83d496af162c75086d5234201a45ab4cb9a5aa28a49e6861c98fb0b9410e4c3ba23a01ea5f2d1a1273d2f5674e911c971b026c04f830919560f741ea828702b21b1a4cecaf3154e44c453a498d8db6512c3184989852249c47f79177046a3fd218cc319033119de1da81d70ced1f1e15687c70f4925e62cb8a968beb0cb461d43d384d21112088c11102be4da4a4180948223026c04e8b8c818f057c88391a12031028605080c70d0e471a063c0a1018e04440c4865d0d0a1a24424884b12f2182c45e91e50efa0f4c0088fed273a4d847db8321287a50dc53c8ab31522297c3a68c9b0bea2adc3f98f4892f3212c42480a1022206243448685018e21647f68fb712f22f5455949799fda4c5c7db943d135627bc5159437155629e469a8ab290b322f41d9801106521dfc307940900aa37d21e9c8bd075235e4128927e86f7083408f430d81ba0d4a128c3211a61060618587a68223031c05081811cb20944305830d0d0a1a2442588bd23ca1df4029837b0222005c157832107aa49342008ef30a910dee00e816119720f5c2e68eb8861b0284128860b06f6060406391e5278909461bd88491cb2060406380a11d8e2f9432e86850d1222f4425899d04a225e400e934506422624186940910b2216c985845f249a100c1e981db0a2e038c0a086330b9a4b324c4c7db131125e6269898d12f126764198017055e389c1ea498d917a058400a83d70642100c1ee83092812216442d85d508be040c0ed4989910e4cc24bcc99d131a25e44c8898918fa27a25f2cedf003e0dec4258e590302212441980c7117a028495a8637269205649b6865b094a134c2ba85670a9e20d43a38f5117ca50b45874be597ca3d42807c9cb141e292c5b34f959386281c5218b669dbf0dec4258e590302212441980c7117a028495a8d6b26d236e49a4869702b24db432d84c900320c849b3885b1c4e4c2a5f2d331145a272c5078a4b16222a2469a8adc8d2f011402085d886f721240c080c701420dec30591e51f2a1a14344869717ca3b7c7174f958ba622a49a44ef3843e3bca1bdc8491cb20604050884b06f61a14344869717ca3b7c4c5d3410c1e25e44c189e91f3e262a1bdc0a1256a35ac5f2837b003e366c269936d22710dee050837b0a361f0c917948700890dee050837b2569396605080c70766212c72c86850d123e4c1d9801106521dfc307805505160a340498307047247d41ea4e598142031c42483b30302396405080c707663e4e305917e9cb3396495a4eb9819a100c0724eb3954a0cb45528a731d630dfc6ac4e59917a0ca43bf93729b73027404d815f012a1c3c15c85410d6d0dee32d81590c6a396429180408303031c05083a906e2043c1b78f3d0302) (ReplayFast.packedGroup 6 0x30ee582874f15ad17b66d68adb09df1d5458742af8d0e1b4c59682eb0cba0abc21f929d1b32365c9b18cf727fa18ec2f642afa53a1a1c9b1929d0cba1a1c3698b2d1ea21a1c34584d70cba165c277863b241a21ac23e82af07be30ea369c687165a1a34345865d202a1d8463884a3253a129466286d3048e410a662c68b0d0e1a3480a876109461ff494e84a5165a19746629043a0be3b0a123c01d02c24a7412383d6a0332aac6b986e31a35405694e884e852b09048334205840a316c5a182952029081625a901d234603cc62d8b4303e6081480acf7116ca46643544ffd8b2e3d827fbc6e31e3d3f963b891809ea32c1456b89f515cd3c9e6588a909de70c9c41b4edf824a287a4e0c9c108b93a3674686349db301441434eb98756014423b4eada15e288a755c0511a990ef61de82849d3b085c1424e8d8ada11e46ba4e2787623aaa298c5370a621aa26facb230dc62c5261dcf27187537ce66a862d0c62146c0a98e1727a937be5738d7d160536e6a0e83ce9b630c8c7464d258af634926cbd457163a274c5298b0b15e22b845918acf15761ba43a784af1cee1cb43f08d969b5b1d243a78ad89b332c744e98a5316162bc45708b2315762b3c257874f0dd2420c3968d978fbe37ba157c07910b61a2c34682af2875363e192828d05ca20e2157c017055e0f526b8c45b2846117a4eec15d1ae9208e267873a85d31ffc174852309a2277418391ab10461e82174cecb235509c6191845704e20ba2686cceb156d337e9d88cde99f32aec69c8ace99cf1a2c34680ae8f471e8c00c4cc585c213d41ee83d502b23a7442d8595107132e65908b130f562c9a64ac7550eae29f25f2c24125512f2e26084fe9793444c2938d7500ee35925abc1bd14d52676345868d0031202e3b3880a93172f541dc86349273200c8e54891875a382a0b1c6350c5a05fc0b1483380d220cc346934c906701a40638767114a127c448880b8fea483a369c80b012e130439d45c784961cfa123c85b1d5e1b4a034c0690b8e19e4063876710661a2472d815f01363b6412387ed290624e2123c0c71066171c04d80690cf21a240af87671cb63b644c58bd50cba2d2412383dd0fb607e43a084d123ca221c4ce4b4981362d724c5c767003e093439e87ed16b9171e06380690ece2f542e3885998e2005a2e3c833018e1d9c45e806917aa128c5a4869b0b8e21841d4884b098e21642668bc917ca262a5a4cbd516ae005c5a44b578ff20c8463085490d7e06624aac2d5057120ce03480c70ece21245ea8955003e31c400b867902be3a14a418b568fb31f644194b579d5e216c6864955818e01a43b38bd510922f2c3f68f7913124b2c0ac8b570cf22552625cacf08462a925abcb57241d2f2e063806917962e3604d8b8c97971d9c5ea88491796010c00a8be585c230a25e5c76717aa007400c8bcb0ff20b8427a88bb10963f9441b4bd58ae615dc39d462b88f618ac1ee4bcb8d364a3c251495592aa010c2918ffd1fad25560d5895497931a6c93a84a2971b057c5aed22507b92d5e40182b30f4e30a42918044969319e499e8015008513d618283030e790b8618383090e7901a627a80c700d21d9c45d87f70b160ee441e883505c2339a50ccae9153a214c5354a0d899e3ad24fec82d117e18442838e1500a52716549898d8dc6348a034c4f5018e1d9c4c68069003e31c400b880f82be35d2034c4f5018e1d9c4c685b900862f94034911d0e1e11e403480c70ece39ac2514069818e1d9c27a898d0b72203c0218be511760b7c03488370ff24d3400c498d8fda4be44c4c2ad0f8a1e82491d28f1d6916e60b085b916ed21c639c883890b701dc75647d99616177457845b98b72363a27bca93154a4cb4a0f44f5818e1d9c27a8c4909ed13d64249369018e1d9c3ec809d013e1fdc13f83b903621cec2658567013208f40fc8e4107ba056442d88bd249a13d441a485b8ece34d474e8df290674bcc2de8af08fb3031c3b384f78fb220cc45e884926d2031c3b384f70086203c6b58db90946006426083210ff250223ecc0c70ece1f64419cc71269a005a3ecc84926d2031c3b384f70086203c3ec84790e1e18d43fc81590e7a196c181854f0a8e20e2021c043008a1d02407c62d0c62057c2518479008913de9b484f70fda385c50c815917911f664248d6b018e1d9c3a0873b0ff232ac15c815f1d5e0f623d1c4cb16911a5e00c80170d2d1b0604f809d25ba18b233bc32d153913ee5718a8f14ea00b458b44f7a6d204440378019002e011426cd2891de1091e39e824703f2527c90744d595d22c5c973905e89471d04655873a877315c42b6873a84ff1cf42ba8740818f0284a2d80c683134c948c840c78142214406386c10ce60622063c84b0142031c33986071d6a09fc6ce867322de266432491a1249a430c1ea427f8142031c33986070ba6212c13f877d13f909fe06380a10ce63ad430385d3109621248b789990c6e19348d086352186057c13f91ad236a1e8c6258833264e21ac1fa8ede84ff028406386731d6a266431a815f0c0e45bc8d090c30c9a18dc25285d3109621247fb81d911761e8c36e8c7f0b16331462583d507be21ac58e8b2b26961ca2063c0a1018e09fc1dc86750cf236c442588490da227144198df50dee13521dcc0c70142212c6ce80c704fe212c42480a10772))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bca5bac191031e0d924c8c5e11581226e5d78b1682af2a4c530833502ad20463e28ebb106d161e2c38e38900f0e4c56747cd8f621ecc472468d900e174a345c019002a005c4c840b58d1639ec05a468b915602d2331c597070248749a98f150cbe17945b345b98396424205ac0b51b76031a239c47909a1055e5ba8ac0816b055c58480b5164e18ec2399388816b055c33180b517050abe3e9883882af0abc0ab87fb1c410e7e3b0873a871311f42d9415782ae02d444d415d8bf617cc5344157816a198c15786970b72388444a8cf91b760e244088157021e2ee42e9839f0d1635ac34684bf09da35d438d815d239a0dda346cc3309a6188c38d801f23e20862345c10f1772479c9f58fd70e3611e48e6913a873f0abc05a86630d2e055c0878bb9094a22547108dbb115a33e43ed85b918fe0e7c25f8d7502ba011494b91d50e5232621cfcc7f0d1a4ba46d6872882af0abc05a86630d2e388444a8dbb103a204445685b9071233e434587cd22a62f442e793e701ce041c0d38623073e18c42818637008e055c0928b8d0e3607f4a2b8eb2971b36649d881bd16151f3605a82af0cc61a5c67c88951c4236ec45685b910220e243ed84a5171a1f3425f8bc91aea174c0ae84ed0c1a011438d82151baa4f04a2b863b28311f362528c990f9a210464e8ece971b326463f87290e924adc58a4697802a1a5a2dcc2af0cc602d42dc8b8d0d2d2e46431923c85b714845c882db1d96272439e4cc595623f7455d4bf183f20932157c0b5055e226e3f7889a97cf32d40fa8252855f0abc05a91a8934311e4889493987022a5a470c8e50dde42f2338c8e5197e23344d080f3203d0a5e5b088cd197e241414b83e709ef052c1e742af99f20abc67c84f70ce23b0a343c0f70b8119c62cb84f71b7633e43e644f789ee0d5c33180b511361fec49c44f799f236ec27b8ec3193219c42cb88e119ee1a1c55b48e19d86326433886e911c22a4c5548335206523866cb8fdd198919c655d8b23266a2a9227bcdbb165a33e40108663110613dc4db8a3713f62b9ca2e8af1152e2b045768aeb070e1ba46d7886b1a7e219c1ef83f70f521ec44728067197e23f44b78e6b24e2154c3fd8be711da19c420f823111c203e41b44be7836a334c91386b089ef33e427b8cf91b762f9c5648acb0dd20cb48194be797ce3f745f88b0697cf2c8c5f38b1c9b332b145678d9915952e365c6815f003e35d26ddc0b50fea226a6cccdbb158d365e9968c8499f302d48c24ce7866647ca667c2d705712e0e44f912d1705331658293351561197e25a865e98e31e248f94bf1960a2a6c5f3c6e91a452e0612192a896df00f401c919d13f526864768b6101e6268232fc65f20bd2d6e5608acb158e2aa42cb8ff6969b00f401c899d9b2627ea49cd34d247123163d782c70e09202e11e827e900f039c65e477395be12345894733969a2c0a369c5f315611a8e85d8cf88d1b2ac455d8ab71b762aca345c5db25ae4e842e984bf17911a1e5f38acb0e662a4a331c0b52445179633191b28aab37d42f2449f8b2e493a05ac68b0d1a02d424f880b018d127e346868b016a005c4ce8015053e1a1c938865d093e155466489e10c3a005c00a8045007e00842ee859713ea16b4945847d1e8a140a2aac0b50d161a3424f861d1b7e0a7c6af809306ee218c345868d0d0e49c42ee8017133a00544b58943006a165c32e917707020cb49df8d2f01e603d44268a290e923c54951926e893f02d43fa8ce68837213451440b5893e02d220ac039118908163b78938816b081405a8807237d0ba631d85971bf6346482f8d2f21461aa4355855516b50b9e2cb88470dda417c3b98d2e816b1a1c59682050dee0bac32e82e7087e4a7405a8ac9159e2b1431d89f31582410c6fd84b50da6346205ac687253a081437b8ec30cba1a1c17582050dee2cb4173843f253a1a8c1ab8c9905d2410c01e84a5096a34bc073940d232a02d45b780e706ae0bac20a917d083623125b7d40d161649543d4929b22560dda174cab1286e238451589ef208612d468c8d2f26760ba2351cec3140a0bac5b78c99208600f425a84b317e246543514b6f956227bc5158ab5157650dc82184b5095e483499d86a911b214c4a244a05958a2aa47f98ace8d472dbc552932d17cd10561bc918b1e1902d62cb80b52056025c2d8847d14090ba681588c485cf1a1c596820505ce129494e86f70d0e197482142e7900e1a2c3438f791dd20ba2102c6a30409060e22c845f249a0b9c0c184148da734bc5ad86aa840b127c34382050da64a747614b5b831e046452646d3a53a1b4c10285970f9b32643e68b07156e3fcc59147cd8dd2333c48e88168c573c7c5544205a53a0814157cb09159a3f745934205a53a1a1c1029362848f1d248d742058cba1a1c59686d3253a165c15784db05d62fc482f8d2f214646545ad82050c76483435486ab0a6215542c0818f0f9908163698687253a19745968bf120be165c851919516b634bc07384a5055e136c1758b23159e2c74374901d096a12cc6388b15198a091c55280f301ea2e0410242478d1650341238377012e0c1c24a862a998b12cc25a83330662316c5b0933b036a256c31c922c98e31d2467987c900ce2d944b08b430b0241c25adc597160a2c1c5628b0b09662d446f28c210f661ec4199833116b5) (ReplayFast.packedGroup 6 0x2104375929f119a3fd41cb80d71f66169c2d8864300921242057c017003200548d7903100624b543a891ad1fde10ec4b58943006a357c049839718420d641e180af111a221c0cf88b3045210cc177872b13d20994420929f04123fd447286431aa122ce49e88f1086e08ac16b488da35a3fbc00b8019002a02bc4b580351abe024c3f387e911e210d40384359a35e40c4610803125aa0e5c00c8017002a25ac01a897306b2015c8a88888815f46b47f78019002e00544b580351112222c5fc87e90cba23c433580ae85af30743f3855f0e5d04f642183310666233452a88f10fd21caa047c84510821d445c38885273100fe115838b0ea21cac421836706c6066c375872f20ea04f407880f318b62d8485085a6806346cc01882910032005c00a8d5f012600fc04742b18a76498c65f408f8032005c00a8035128625ac8d7903100620a440478cc905430e4c350408fa4720a8414f91af206200c41488883070e108c16b861d24561a2c3e082b10fb6375c45a864b011e220441b83df11650ac61488019002e005415842d780620a4421182d68563368415889730cba25c473f92f885af005c00c8015008a024c3b58da50e7d0a86018829105420b5a356ce7f23310b5e00c8017002a357c0498c3900e10ac61488d5f0032005c0498015111a00fe2118070806346bc8188019002e005401f8381006227a201fc03122ee0b5c01f83df0be900fe16b803f1c220a7c8d68fef110e0a8632e8661015f1a5c938403fa35a3fbc00b8019002a011404987db007e1a2c3ee861d0ed61cfa01fce11053e46bc8d68fef006245dc1968e690fb6006400a8017015e25cc4b891e1008a25ac01f8943006a024c194899b054218740478cc90fce0a1c73788ed03fa0d341fd82b1197d0a868208cf4815f0cb48f08019002e00544b5803516a63cbc2168cc717f61f6c7348bf9168602bc48189190c3a40f4915822f07a2381c16182a085af00c48bb832d002a005c00c803f1abe024c7fa82d707620f7c1a6834f03fa033c1418451027500c600c8017002a00c216bc0170032005416b89e50d5a3fd216bd1ad1fde384414f8019002e00544b58035006245dc196916b05ae25cc1ac91c716a610b461b834f0172453216bcff50762006400b8015007e024c1ea91bf05720c8c16b8282a37f005c00c8015006245dc708829f235a3fbc7178971087648a4294851b237d471e00c8017002a25cc1ac8e06a37f0cb48b58e6f12d6250c01a89e1194621ac3d483fb0f3e3c643ed8e90a3733e9c52686aa9c23384493892370d2d46ae2c987810a0d38468d98719a35e40c47178019002e005401f80930e324a2c8dc861d0e9e12bc19491ab05160e941d891771fea03c465e8e11110a170a8d5d1af235646e600b8019002a0114049876b0e811c6600b8019002a011401f8093065223042c98781050e140c41f87192371383e19487811c1d46e62a684a093371dac4cd51b3a35a3fba5e3c77f178d46be00b8019002a01148d7876709b146be0638dd6a21b184488651ad816a375a717c017002a006401f80450bb646b471792710bba0a7c2ef910d251544de1069136a21b1df48864e2f8032176c00a80171c5d46b600b80150032176c71790310bc249c28d5c0211bad459603a82ad22c94666a578dd6a32b16743778846a1033d0c6fd90811e323ec4476519183161962898c63b1655040ea04913124f50106083810310b201026f0cc6109ea1fe46f0518b8b9a06ac25151818c16131c3b690638b9e2f5425181ab0ba9036e06d85aea0bb306c7f4810724f92cde4228399069d010e59b84cd04861d9413f8b8120c6010c700905d1bbd45f66a6809d1e0645c636a86dd030a076270ac8bf0c2238522b4c5690d81456e51d80b514ad454e63b8b60a29f198489ccaa7016a2a62898c59500f20caa896cad1225702d456150c39dc242f605a8ff6a15f3de43f685250f3d428e9e5848d2899424655d883315fd41c69968aa4a08711d48a1503398722a5a80ac59715cd3f467e880b519ed3d162689269013e3d127e4cfc926ee4f8a686cab31a1a2aea77ecefd1549404e5fd938d06d13b867708b2a9fef2bdc57f87ab15f53b067608ae49ea316446954f458fee49ea630c4f518c13b3e33f91709a0b441c68283d69d972b445538d4116553b0e5628a9b0846362a75dc8891d672b0c2118a989cf732645804e43818e2c0271cc2431745388625484ad168936fe23284b69b77509456b85f914d1366642390f906aa0ccc6cbcb6107e632fa67cd1410dde1ee263bd0f906621ee45f3c6f1108d21c61dc8526830327240c0458583561a5218ec28b05120c8c10e42718982125428140ff80a20ec418e8329257232d404981cb01fe0b9416b82e304e103fe028832907624ae465a823d0b0a31dc18e807b043a03fc8e684c1092a140c2dc881d255503fe1d880e101fd161603b80790b1e087424c8c2710e2140a249c493003212f42c2469b876201445f3828a8d2b1a5405a869a99ef165c572431d84820c7414545858b0a140a669cd4515fd03fe07f81cb1c8501b61cc833300d915ae2b585770db93276195830107a9326664c8861117601a455e884920262caa64cc3ad07662c041db8aa7065a2b4453a8069281e2af2619c9ad0b612ee60638aae975f10eca2b4b8d816a2aba5c1cfd10bca)) (q (ReplayFast.packedGroup 6 0x1efc37b89890f3e1e8400b8b47295e4da24b9c8c1213525be26689438b9e19ec446c5d52316173a43cc1a30dad05760ae93d090df1d8c3d3cbd509451e6e9468a710bf22b7a32bc867165517464438b008797200c00b432380f6195c19194b685b717642e984c70c45086e3b583290509025e4348afe812b025404b40999212070a04bc099012e005a022c21b0f521f0459580451d7a2af2022c21b008a1e9c59482db0ed61fb4194883d0af61f0c9268e17161a2c040ac83cb0f360f621e5cb0107962c0431a865d25821aa216dc21b1c2e1f043d487a70fda22cc5538b2915a20e1c5808159008a1dac437883d0ba23b9c16d824107ae0ef41ef832d1c4917465958b0102b21744568486f8436385c3e08b2b0f521e9c5688b0102b20c7c16d85d187ea0f2c43742db8fda1f045958e170f521e6c58085210a46056400b8d7f0c6e18c47408c290d12394a10dc7ed0ed6011410d8b2b24262b443d38fdd1619086e3f6876b008a20dc18f8325106a1e843cf853d0aca01ec00b90cd0e76272429292491d0a086a022c76b0fda0b6c3e087a10f3e2894866873b077208f400b80450ba201e44b745d18ed60b6c3e087ed0f421e7c866873b047a28941dc8017008a08844598aa7165222dc568838700f645946ee8abc808b11e4022807700ea053c29289c910f20f5a16dcb2b0f4e230c44687bf0f521dac45987ed144a433439d823d12862c044b985d11b360b6a4b9cb01002e25ac9478c5f23cd25ae44d92ec92871dac3f6873b094a433411087a711662a9c594861d128522363b583290f8a1e9c4598aa70fda2ca441c888d04421cec25285670b2a250e07f8fe914ea3914579838d01e2392a3e2c7ed0f8620e429e879e8f4f1dac3f687a712d61f143e1859110711f163d388b512d62cac3b58a2513061ea462f876b12d628944c187c51c2e1fb439d894312e6005a4a1c9431602054c31949838fda20e436486bd0b16005c6f990ae92e75084580496b90520c943f6896b12df4b2c580496b864a1dac3f6807712d625bc3cf496b863e005c74d8b008f4f22cc553876b0fda2ca43d3830f06520c9418f8ad1070e25c403d896b002e162c41a87a90f822cac7808abd12e6260c5ea86da9307074c939944b07ad25ce62f8b2a92d71fb43b5896b0e7925c63e18591106925ae45987a706520c7c192876b0fda08f4139827512d61f044de87a10f3e20d444089c90a7a49224b5cb29154e2b441c38221165625ac3d48e17105607244b88d7f15e618dc77d86da92e32a9c7658ce5019e039c078813b14e925ae3f6879f106a14f44b747a78ed61fb441b8549107a162c512801712d61f143f687a712df250c7bc496b8ed61fb441e858b106e1ea470b87c1144a005c3e2873d165627240a88bff10d1250e84585249167090c446c76b21991c961da860f10c11ab63fc87f7002d1a2e36d86d90b26187a336c8b9178a116a30ec4c51dd1175e57980b515c9174604f949717aa1dac12645a788b6117c47794228a6302d457e43bd9db20ef2270caad066a2a5a26cc7f51fd1106e309805123550dee5b58fdb08ca16c20efc0511e9604246a781a503bd0da601c803b19ca27aa19cc88705fa222a14fc3b117e507fe45f886080e32b0c8468a80806b1234531403180a2138200ccb1f016a2be200bd1b3002b46bc8188071199200c496a81ff0d16459c51480350c3a005c00c8015008a1d8426c42918c8601ce3d8886680e300c496a91af0032005c00a807100e625cc02b888880e701cc3458071110e197435641ff806a187400b8019002a01143f68ef082630d441a6817305a2473a039c41b00624b548d79031002a006400b83971abe024c3ab86e3041a01cc08f4071802e006400a80350c3a01143ed8ef0806b006400b80151abe024c01a8070815f14c42d6408f8e4647ca01ad1af206200c496a808f05220e743a88e2f235a3fbc00b8019002a01144b58943006a357c115842304460da48b98843108a0ce461c82d711121cb432e85bb033a1fa49388b4311ce175c5b588ff0952119407c928b0c0a0a7c2d6907906263dc2047d1af206200c496a8751002a006400b808f13ca0e5c6af809300e621344c186e106f5023e8d68fef06b202bc00b8019002a38bc8d7903100624b543a891ad1fde25ac4a18035026222244458bf90fd248e41c5822b27320da4047884306720cdc647835f033a119462d88d90b5a25bc3364131802e006400a8d5f012601c48d68fef235e40c471785a7110e1fa400b8019002a25ac4a181311a5e0d741734131a35e40c48d68fef1c5e00c496a87510b4e307444387e90032005c00a896b006a10d45a1822b071638ac34587db015e2e8447e843b128649c4392872d1b5e17444228fdb0b320d9c25b80f90092369c13581ff0261174671791af206200c496a8751002e006400a822b0e5a01144a180351abe211c64784a908ca4a2c2d689e10ba225c2392c943006a210442186ed0dd626241b388cd016e16bc4b8863713c219cc39245a7815e005c00c80151c5e46bc818803125aa1d448d68fef12d6250c01a8885033e41d42d39239071608ac0478b87007e0b5c42186eb11b20d9c466896f016e16bc336c63b0cd9169e71791af206200c496a8751235a3fbc83a80af128e005c00c8015128600d46af809326fa08a4219872b13d2) (ReplayFast.packedGroup 6 0x22dc1948d5f155a47c41b8845908be043c20681da9abf0e947b44cf9957621245588255109a2acc4d58a2b13de2aa467c8d5f155a3da41d58a5f238a2d626afc849157221345598d5f091a27b48f88a5e9abf2aa412a8ab1135628ac4f78aab16b2297c6a3c3ab0c1a077a67ccab91082211498a8f8d19f2326468d8d590e922aac52f905d156933e698a859b108a2ae42f989ab145627bc1078207135a3d8c65f86390b660d2c8f8931e99db0d144234cc98666035c1a84c999082211408f42c9a2824494164826c98972e3455e448596f21c1438182070909250e3028942985b178417346638bc2198a379cf8f0de51f6644187d88007000c67c4bd590a2015a5e5c01f20852d1e1969148967b212483d4b3b87222d1a522c0b51931197e2ee865e82c3056c5a441558cf2387204ac1550129053e0a7809482b7056c04a410d821a0252070c0e10129038e0b08094803b00740714165803a059200dc01b02c9044e00d811293db17ec84449dd842a0a0c142877b00a9262e0288b3c9247312c595489982a2520a446d1311619207e31d8c889017468466444d38ba6176430284d29003165c2f08bf48d9b190c1fa8d6111da351c48482b10381125624a8bca8d47005c40081b08d0321142f985ae87174a1c95542e98bce0ce4174403f871600fc71d90b901ea21044218c2d200639a4478438587f639c4434438387061a8218ec3af0c1e3d2c59d8ebf251e173470042958e3a031a144cb051e222c3213dc1bb0d5d08766af831c82af31f410e80791ddd04fe54d80c9a29e2a5a034c0c70ede09ec14a8c0f016a01a4063876f0196055c1c280170192212405a898b028e0a22064c76f076e18546c086750772262c316911301921b3409f4385819646d405a80cb0576055c0348849016a33b476b90bb25e50a267e486a284f7055c06580c7016a01a442487db236a1ab413d82888577183c083913e851316a4676427b876e04145ec426f8ce625bc6038a0d1791055e06581570c1e00420fdc6811819055e0658849018e1dbc41683b7016a01a445e832926e6396c3168631144a22647b6829e8197031c3b78849016a032c1d988bd0652055c0fd8e151cb64dcc3188e1f08bd07ee00886d10c35055e0638a2511220ca445e83b300221dbc303860b18924dcc02a801728122f1c344873926da18c2065c0c702ae0a24065905124d61a2435640cb818e055c448876f01960c7c1c280cb00aa09bc13d831f016a01a419282bb051207ea065c0550512031c0ab876f0516032c00f880b10b21a242aac0b500d221745e485d28197031c5ea86070ce6301c06589228513031c0ab88910ede08f4120838484df031c0ab88910ede0c7c1378289047a0e1606380b500d221244ee8c49251e0e14446426f816a01a406381570ede21241379067103e21841c2c60713d9055e063876f016a01a44248edd00aa055c16ec3ad0486246c63a8d5f05ba08720abcfc902ae29d444d8189a21e2bca0abc5551baa055c0c48a4513c6287c4cf86a082af2a4c1c281569dbb212476e80c70ede02d403489ed0c2222ec2c98861112246ac3ed85a8a3571cf4139883c9dbb02d40348edc819728340654bd5909202d403489ec93bb006c4ee801724ea2f548d549dd8d1227728d5c3b9245d277600e809d13b9055e0ab8aa8a333133439d518b94be2aac53c802d15650b6619382d91f1545de0a883dca2a3299c54c9321150145363298bc4a1830c84652437582560dd2857cb17157a2b44850cf09151d426e7788a98a11b0c9c777508b813a026c4065079865e29e2820cac3083a2aba818ca8317ee29fa7faca8914fa4c3453f40cd819a0252795d29d1c224612780c17f07ad3bc657b8a671f3e2a0276ccafb0fba2be2758c42d26b91e8e1858303106d1a06305876d098e41442b4c5771119094651589ef0119091e04d82508203376c340400195020e6452d8f0b06f20004080837080033ac454180b5151e3c2c7868fb714f20de41cc8a5b1e7a29fc3308ef11e020f5c1ea815902be091c76c8a891fea518479583270552005c35694a10f4600042b488389feb02d45478e2b150d091e5118c05274a385c6138a8d15122a143718f2b048e2a1a795d46106de092415c4f019d622a0c05a8f0d1f6e29e41ef840523822a32229c83908a620d277dca890f562a12778cf0d1d6202d47db8a791e163bc454683790732296c79e8a7f151e2a0c4f38c929de322dc9e44ed99c521be4a504eb19e1a0de478583991182296c75881d708b6117c16f91a115013ac60eb8ea91d62379c00b4eb183ae162c36d867515013aa6190845e8d03225467486809cff075c729c6130dbd392e376884703da1cb26cbc033228a365c1aa4e47917222026e6cdcd162d1a0634080169b9b02d457b4805900a33bc6e6801687130e242814e4585ba0caa717c4eb25a538463408e109c4b15dc34a4e118d06005a6d2c5730356005a6cdc76b1166090c1bb87410e7a1ab40d381ab1d1a2c026ccc3ab2525357e00f8f2a9a9f24ac42f4d058fe21fcc00b4cc9a1163f5a62fc38f041a1d3437088c70e0e45141a88539090e21146cc4c2983460dda5f9cb51158512165b5848516c92dde4008ea8968f0fd48604a29874a0dc2348c691002d27a61968eb093cb33544f0cb770129266e7238d0487b70ad41ed4983a506))) (q (q (ReplayFast.packedGroup 6 0x2af4887847d0c6e014c600800f0d761b3c3188503016238049eb83589803222444587db0cba38fc39e873b249618c412484c127e12ee655693151522382453c8baf01e2213a5d7ca5f01e22ae451589ef109a257455989678eae03742d7910f0a6e08b2362c1630c26297c2ed82c90d761b144b388b51575259e0788ab91552259c887847d0239259e0788ab915521c744d58a2b13de2acc5c68abd24c2317c400918707e6345c55b92470fda0bac5578df3036107fe1d481fe81e303c45d78aa881e303c45dc8767117a0044430884b1ae60ed41d48a5f13d22a42078c0f11802184430b860b12ce2ac2600caab180218543078aad240a2ac44248abb091a4832600ca5f155603740788dc124092ebe4248abb01e22eba506c1f5043103c6078869f282503c65dc876701e111ae6368aae81e32ac431b8bb9135628ac4f780f1155a181c600884912de2af455d8aaf0ce6301c506846b155236ac5dc885d821a043c42c446b8ce6181c45f94430db103c672a8f130c2a11ac554900314be01542da8bb9152237541bf80f1109621748c58e33043911ae789861514be2abc05a846b15793c4e72a89ab145627bc4248abb155e02d455e8f131552404c7b48daaa0272aa452f846b846a11aa789c82d117e218442583b3231539565dc8611155e39545568f13155220b470a8a5f109611ac6b989e89e272ee4308884915762abc72a8aad1e26400e1ab846a9cab131c72a4f6986ae46c42358aac9e272abc05a8abd087626ac51589ef1b572a447e48daa9e23081c64c90f885cf17844d58a2b152237541734edd83ae0e9c22f4ebfa2f239c67088894976b46c452f4b799eea3c4a486c56305e223b22d3c3290b261e0441f8e571809034e55d8ab914be0e342da938d145627bc697866b0cd200bc5a18433176a404a017c5b5271a2ae452f89ab145627bc01785a7156500be2cb85e101b6317c5b28d2f0cd219ac33087b7230e219c43482cd005e034c2d58b790e1100be1c685e10b2e16c401784870386242448688ed191e407a06dc64501b5169e55c8a5f071a16d49c68357135628ac4f7884d1576375462f931f1a5e0fec1fe866b0cd22d948f443598b4e43f40e781ad27e211e41ac45a78ada0d6631686371aa1003e2358ab910020d6455d82c9087628ac4f78c351842003a1acc46b1572066c3358d2e801f11ac55c82c902c60ce417a82fd0cba2abc1ac837912ba075c22d845f0b4e0b7c007435988d60ce4557865d05d6213c54886f508d62ae455d8c5f0b2e0b242da8163135628ac4f78b7311ca019c4be8e710c6e18b4318850b1d7e1e5455b928306b23db46f3868a9d7f219463b87b90f32210c37790d09ce3317c2f0859710d616bc4338fb3068631dc3dc91951199317e321949b26f12dce15e9011156e4a0c4058358859311ac55c81630d3e26ac51589ef15522e3455e83930592213455d83f510d23214322880116e60a821f9cd3f052232fc68b91d911110b265598c5f156a2a442358ab915522e3455e83930b6a058c164824311661dac5128f170e822adc13f90fd0fb612943718c2907e64c5442785e1218e47cc32e8345155e16c4444864b21464fdc34543f395662adc3718ab31572431c68d884f0cba2aac557859321550b265598aa90b6a26ac51589ef14f235cc3ab8e71282e0fc41f993150bc2332487c82c9224a474c2d64e718eae0d5488191570e0e14e406f85ab190a0b2262fc46b15722aa45c68abd0726058c34f8e7119f21d4455986e11696173462f4cf9909a33e262fc75104aa26ac51589ef156635cc370937d118e1c1c5a1853918be332424380df23ad353e0b88d4e9ce311ac55c8aa9171a2af41c981630d3e165c2f08cf9109a2acc370874917521b842e690f9108e0ccc92d8df7935628ac1288c5b123e08cc6f44cf9957a26ac51589ef157632141508b511a7e40045b9c5cd084a1b325b3d15f1a962d9a2e6c4271bed11ae2358a91155e031c448863702c622ec3b385cd075e185443045cd8ece22ec42580532316443430885931e76131436a8c61034a43f2235d36510922aec2da93151096515455991e516e62aaa0b1cb8d19f2218c2358ab9286e2ac454885cd155a3f7455483a906e20dbc557810f018e092c12490fd021a1a1496e81628b9b2af469d8a5f075e3da2048c65d0b9a024272dc68921f906fe13481be9b03199c13486aa88d733e45588a9108d6360472d8e2d822e17cc31d885110c6213c4ae80dd0b5e211455785b310ce3564010847d1c59396e6c085f30c7603742d78e09282e2cda6c0ca5f171a2af44f78c931b0138ee0b985b288d729e41cb8cf915222ac42f9886314f218ec51589ef175e2aa42358845262a53347378f3f14be03746ac85b30a722962235c5f30c763ecc2d785ad194614e431d85ad277e26ac51589ef10d6328c1fd8343197e23a4423897b08d6454a67ccab115222aec426884915662ae42f98cf914f235cc3ab839719323c549df82c9872e1d5c66489ab145627bc6af848d1c3a037413687050dce0b24881426d890e12346648c99135628ac4f7826d21f24492136c2d105960d346da826c9c3b0e5c6a4835106aa449442182d122ad357e1cb87571efe1c1c9718f5305a240d267ccc4b15762ac44248ab919f225741c98aa91abe36068f88aac99f32aec5588cf9074a) (ReplayFast.packedGroup 6 0x45ec5a18801155a513c33986310b0e22a40eb860911821b622c3c00f022a142c0fe86f501e22ae455585f7180e182452f8c5714f208441de81e903ca1c6c3cb87bf156d130e1738abb155e02d455e86430c7650dc31b80f1109e058c55c800f155617dc4d58a2b13de2d444348aa907f6239465f88d71202243c278856914f2352462b8f6314be16c48d8847f155a23342618d2f018a19ac0a64569816a2af40078aab01e22ae41d28e09156a1d3c1b783710bfe088411f80e719fa2adc97587bf28421be4556810b21f913c613481c28987039c92e42e795762abc078884f1572003c55585f70f522194173859b066616c41a9834f08fa07f41cb848f8e3611ae53c83bd8eca0082173cabb10ca0d643d4943701e2213c0b18ab9001e2aac2fb89ab145627bc1738ab70f9a0ef41a78845066216c423f88cc877b03c455c83970726257453c8aa90eee230419481d71bce3a8495d90fc85cf1ea455d8aaf0c6e1be44328643286e058c0078aab135628ac4f782e708fe168c1ac83bd08d623944668331108e07a41a9446b8f520af4167880b06aa53141bc8d0106e10ef60b180f1157226ac51589ef14be257498f8db505610d660788ab9152237549fa42e781e22ae40078aab0bee322c2d88a5f108a4c548d8834f07022a420b1c163156621346108aba82c703c455c800f155617dc246835905ce058a1acc0df07020cb492185b285cf03c40078aab091a037c55c85f7152216c42d9931502ee2abc59b8bb485930e04196916a84db1f9c5db42518fda08b68668811139105ee3b58329242620e44608ee6823b108c150400f801e04743b48ab4823b03c4007871d00422aba069c59322b200be43e85a6801f047455680d3156a03c455c8a2b13de003c55d884d15664c5437087490bc200bc0bd8967118e0834383848f045a037c136417b81e22ae40698ab5171a2af40078abb109a2acc08e8aad005e352c98a86e10bc2211c199833117d60b24548900102f6136c53c82e71bee0944930861314bd0b9e0788ab9135627bc0d781d714be03744f68127090e3812128c3a511724aec12890fd21d21b742c6866c84a315ac707402f801e2aec0788ab9023a2ab40698ab5109a2acc0bd86e1262a2fac16488b9152217844238b8d157a25741cb833f0c26379c0eb8a790b624aec23e85870e31003e0788863109e30840bd80d3156a047434f8b8d155a0d6455488c1262a2af4431802f01e22ae42f0888b110e16f400787231a4500be0698ab5023a2ab40bd8b8d157a218c34f82e706b22aa4460931501e22ae48008593135628ac4f7865d0cd62abc12888ed16862504a358a5f005e354462f84370c6e32fc915888912e60af455b87db25950d660788ab9072633e2173c7e9111210cc007842511822aa20bdc11d155a034c55a8c4b01e22ae4558816306ae198419c82e6823b034c55a84db01e22ae44d58a2b13de16d45c68abd023a2ac40b1835706b205ec21d83bd15661d246ea86e11cce2e7c4238f110b3248cc7ed90590e590ef60b1835701e22ae455889ab145627bc42686d31baa2aeca1b8ca31c5a3ecc610886b1cce3e9c1fd83bd08663c645268d02877b3c6c444417b823a2aa40bd884d198905ee0698ab5171a04740b183571f922aa455884db156605ec3068a5f01e22ae41ab89ab145627bc6ea939916b105ee0788ab901a62ad45c68abd023a058c5548ab11566335c55b8aaf06ae3f241ac8bd70fb61f9c0bd87c11baa1e848c78fc5197a4e644ca822101ce29e41de85d30602396a0bdc0f1157226ac51589ef1576461c6aa8e6716cd04765c68abd01e22ae4302811d06ae05ec7e48ed70cba1a320bdc8c1023a0d640698ab5171a2af40bd80f1157218142c9846b0ba651ac36e80e714be06bc86b446b8cba19ec33f8e2b21fa3f2c55b43f783ae230414f417b8c0a0fdc235411d9522181408e817b08d711ac55d417b952205ec1fbc0f110c6213a0bdc605023a2abc0bd8673180e130c25f810f17923f2c87e411d955204743398aae848b213c7099044823b18140698ab5171a2af40788ab919c2173c2e98f4b094a12fc0878a5f021a43f412283f70e921d445598a79109a085418f8abb050e13c408e43f7945a2adca158d0503fa4d543d4871517262aca069c0d30ad20fdc6254569981a131c2b48b4e87ef034c1fb8c0d098e1d0411087db0c1a058c0788ab914be0e34443865d05b6039c67243f7898e250a1acc0f107022ae2069c6c5171a2af41ac83f7155a22bc42680d30d7522be4578ab28dfb1bf48b44bafa33616b47d99126915f1b145c68abd06b20fdc1ab8aad0d7622bc069c8c101e2034ca358679155d22be0788dd523e61b8c55b8e130fda37c2362cb8d157a2ab40788ab91562179c330905f094a311c77443f786ae37545c680f115722aa41c38357157a3f2474f85a886b3058c5488aad01e22ae42f08359157621341648bb91bce1aea164c163116a0b221accaad06b2312c554816301e22ae41c98c5f100217343628d3f0d3e26ac51589ef084a345c1fb88690d9a21aa362c9ab145627bc350435982c6218c55683590d8a2af42c988c10d76003c0e7888b0cba1b72367c19b11151b164578ebe8d77164c4608c610d5a06c21acc163155a176c309931515221b147048a79175e03c455c8a5f177203742d78aaf016a)) (q (ReplayFast.packedGroup 6 0x2e3643190bc95b32b645c68af695b31ea45dc876715b2259a5dcc8630b892e3605a883300d23edc0784b6394862c443d889c30f66218c3628dfb197e1ea45c6811b16c63b842bd88ad179d2ed63308af7016a3b825c6cb110f621ecc52189c310c637ec0338cbf12c22d8c2c0855921852d8e5218a071622218c35781b31fee02d477091d91a1115562aa88630f52259c56c8cb90b2223049098837064e01ec58887b30f62290c4e1816711d225ec2b485930b4e17ac4318533197e16440c688c10876281c2cb8b8d18ee2d8c5598165249a3b844ea91df065a45ec38c4b6387d60cbc8ca8b63069d259e46086ad243e259a5c6c56910c6059477085e30b2e2c443d887b31486270c50380dd01b616bc0338cbf10ca20044ac919f1916163438c852b108647643cc8b7385ea222256cc8c10f5220b427e8ad90b4e38546ce80230b26172c41f80f108963a1256cc86309b61b442e589a181e2250e4198ff68b9743d477d45559182218c3d489a115b2133c2668967169e172c4a18cb910c215547fb49438f52230456c84cf12ce2d3c42e810712852d3e4318ecf109d2b6643187a913423ad465c85d90b9e18244a1810f1a2628d6356919902192686460867b0cfe259a4a1c4fd0f52250c46081ab0cf6259a4a1c7a91182250c3fb921e9287218c77e87a912ce068c4a18c670652117433b83df233d259e3568017064220da4a1c0e7071a218c93b8ee11192203c7978ab290bb1334267885c9193218c7fb4337866e2f9a26ec3ab09b91e9e2ea85cf020e1e9a457c5470b292286512801680831334267804090071ab441c44dd82122f6208dc5eb0e161b14a058dfb1e86046c7d384dc8d8b1b14581411b8e1617ac29d940b110e190426e80890ab21f8c5fa8c0b0956272c588859f0b861edc3aa88e511ae28d427188fd121e046c38081bf0afa03da26ec5eb110e0ce444588630e3209a42e6843503361abc77e85c31bfe137c26e88031622270c5638b0f0f661f345b28e09176224b48708efa90071eac3db89cb11911c6638a8b110f6e403a38ac7b30f563e522bcc8c10b1615e433a90e50a261c52385c5b50cc21c2a38ac07b234225ca385d2e70d8b1eac583468d8c2644d2336c7ab0f6e292c5b38b188b1b19ac450456995da1eac57445338b1a3bec2b485330f520df41cb8efd197222f433687671bce1ab441a8e3f0e76159c00b466d8b1a3bec1cb8cb90b8b031c7fb45a795ba1eac56c458d8ad214cc6fa8b15151a52441cb8cb923ca3d7c570458780423fda2b4c569151a0e3c56745699df615a41c78ac68ad33bec3d5838f159514ce29984fd072a3bea299ca8d072a29ca27eca6f0f5629aa261c32700f5129e7088896891f0cd47b044858ed2162441a4165915a2f6a00dc165034e006a0b2d43f034e0592235cfe105cf3df47084261864a3f520b1cc1d0fce3e8a007c26113de28ac4d5800f155603c455c85f702c60b9c4268ab30eaa12341ac85ad13da16c406b806510c6083c3e48d1b0e162adc37082d1156a357c4dc87ed14f23c5c548426193de28ac4d5800f155603c455c85f702c60b9c4268ab30eaa12341ac85ad13da16c406b8065197e450427e406580ca14ec29984851efe09821acc48d0eaa17dc42087071942083410782071ec6236c65f853b0a6a16cc27480dd00950b9e55d816301e22ae40078aab0bee26ac51589ef05ce3ecc435886707f60d646c685ad11ca23a423f88cd12f631da1accabb01e2213c173835915222ae40078aab0bee0e0443387a908d6297c43583fb1f663754642816313de166498a8aaf016a2af48b5917b091e14d41488ab7094e2ac43588fa71499129e3398609180e173c083911308f25314749448f816a2af452f816301e22ae40078aab0bee26ac51589ef11ca3c644668ab103c219cc3048c070b9e2684749446b82c603c455c800f155617dc51589ef01ba27a42d985af03fa11f42448aaf0e362964235435985ce03c44278abb02c62ae40078aab0bee26ac51589ef1f66219c3d4835914be257406e85af0b6621142cc847d09122abc6ac81fd202e123a1accabb05ce321455483591e7e2ab21acc0f11572003c55585f715760b9c6428aa9074e379c43387a910d60fec7d98163135628ac4f785971a3234846c6834308fe23948f988cd0dda1bc455a8ab7155e3a6ca3090fc85cf03c44278abb02c62ae40078aab0bee26ac51589ef0c6e50dc3218aaf016a2af417380cf01ba035c2d28a5f06b22ab426183570b0e21a41fd9417068623942b481d7074e47cc47e8ec7094e04ec46680e703c21bc46978d01156e197466a458789860d5c078884f0c6e50dc55d8aaf05ce037452f8359155a169406b80b5157a190c0b18ab9001e2aac2fb89ab145627bc2c388e511d223f44bd84a718ee2332253c4a71a66171407b45878f5202d455e82bd20222adc5b994210df21fcc40587a126aa0c1c6808376898703c44278637286e2aec55782e701ba297c1ac8aad016a2af43218163157226ac51589ef152237541c0880122d645ec5a1838516c90d66007944f0ce646c43048631180e45bc2e781a709f215b487e8bc9287e1efc401935485cf2aec55780b5157a190c31d94370c6e03c44278163157226ac51589ef05ce130c5488dd506b20e0495283fb282e239446b8b65122a243c278835122d6) (ReplayFast.packedGroup 6 0x22f441a88610e76159c00b850f1bce186a041c08b010601fc21d856906ae1ed4431875b0236230419c865d1fee3c7401482cf041a32fc58891d911120f8c17782f9156609ac02484fd13aa075c73944a3836615a44318b8d1dc252042e585330946215c65c47b58f6a1ec458848578b9a215c212880110bb321429d8d3f0e31215e642853b10c635549a38bf911121f9438c44d18ae615b431644a38b962e3410e83890ece215c71f801709a203c42518fb689a3215c3b3821d0712136c0d985cb09a238fc00b801f0f521d9c71f8d3516ba20dc0d38c3089a31d9c268873a90af1d9c10e873b0ece172c0d98863171a0e2426d84cb1e8a22ec7db89a08b97087478b41b390c6430c0d984cd10ba043c1bb82431df61cdc70083710136172c26784a5043a0e2426d8857021e0ddc110837106f21ea44318cb9127e13f46f3948107ea015c0b08d0c927f1d6c301804904d6489c273485d8b9606cc26784a50712218c775801706ee0dbc17580e710ba04241bc87470ece1dac27e8cb91df6180c024926d09ce049481d85350ab2250a2e5c1b3099e12941c488630b963bac00b837706de0bac073885d02120de43a387670ed613f465c8efb0c06012493684e717f2222c0928535127e250e0b687188b9706cc08783770e6e090c1b8809b099e08741c484db0b96215e1d48ecf10ae040a2e5c1b3099a133c431888b0cba172c4078ff68b97218c65c810f06ee090c77d838906e20de45fc8221031a220c2e58de709fa369c6b98b4f1f6d172ea4093b11aaa219429d8a34836708740d986c50b9617647d7867b8cf619fc00b45cb843a218c0d986c51a2a043c0868faf002e413428e8ff68367087443181b312da32e20d9c21d0366171e3b582430e7d06ce1c485fd0366520410e88631df614cc2e585c70bb1172e07381091e9a13f20d9c21d1a2a0e2443185cb01ce043c084810d09fa466478b87451f5e1d1c3b38efb0a6608841b68017197201242a9860304d6048c092830f035e05b422f8457118222b41ef86c51dc221ac0d9853b0d4a187619c87188b9708742ec88630b8f3ebc3428ff6843b172c356821d0ad2218c08785c68b971ab410e8569021e33522e3cbd11fed08762e38cf90439171e10e86ad07122244251c4db1d8e128c0828615075e07340a1450f8ece218c56c86d1105a1eac2999108843b218c3fa8ee10b6a1ab43ed838909b632e460387ab1a12222444386c51fee19749808ab70a1e28743b582431b320e9402a821c8a1f015c77d44a389b6218c27e85cb1286462a1c4c5a707120f663fb861c8713169c1c48569181a1da443183d909821cec3ed87f51dc2128c625910d1b3a014a251c86309821da439d87f51dc21f6c25183890ad232e428784fd1a121b142c986130b8e13fc23e8b6d26f218dca368ff68b8f13043b483890ad2164c30984ff08fa4de4662863727bd143e43184c10ed21cec3fa8ee1071215a43ed8c0d022e014c68486c5134a11f488743d98b4e1da41ec850f0d5a171c00b450f981a143c02984fd071215a44318cdf1aea32e42f78b63134a11f45f44b638712218c60685331df61da46628b630f56284455b4b638d8a15a42f78863176a2d8a6bad10d01e22f3c3624cdf8ed2344c0b04cc5831a0e242b48863181a14cc77d90c3276214ec432948110c634347ac841d0cd2355451ac44306221c62287ca35198a30341b88377074e092c00b850f0b26184c0e6886319be18dc36b86791fed33163b48d1306ee092c0b0801687b3169c51a8863181a14cc77d87690f5212946628d750b26367465c8da5074e38041bb824b0e72005c41a883911560cac77082d505be36ac0ad83d89b5752041fa8dab0f5636d68718ab69b57520450389c314864f2c3504da5946a0dc26cec8bb075e402a6baca35071215a46ba83af06e135d64318d74998b12942d383890ad2218c6628cf91aeb32e47fb80b51dc21c2c8634cf98d8a2f3c0788863128533166628a3510c60ddc7fb824b0cf2005a662c593181a014c27e84a5071215a443185330ed21ea46628cb919f220d441c88c111560c3ca408ee10bde165c2e090c701b603bc3348c5f0e3210942238443023221942d74cf9946a335639c8376998b164c30888bb1ae928d61c4856910c630343b487a9146a129426284c1198a13f402980b119aa32e467c8c510c22164c45d8da51aeb4f0c88a4cf990c616146ba8ff699ab039c2f7919c998b041442c8d0098db1b6c41f832723423fda51ac389181a1da451a810500a61cec3ed87f510c615a4636910d134a32e4209847d26f218dca178ff698db218c7708c4b8e16221a51ac6ad1dd10e263b484c71a260e240878a34871330343b484c71f9e014c27e85d90baa19742ed86050d8a18ec354857b01ba0e22606cc0d1c7215a2606cf170fea218c77087db0f5230340c68e0b074a52041d68cb9075613f42f78c850a76222444384250cd2330438c80e719c5303670583a5075a090c90d8769002e1ab418f8839106e49ac2c988c30d2a414a603c4db1112221c32e8af725ce4c049e58c071182073c542829f074a090c02a92b8980f214402b8ab287db1eac3da8a0f1496272c1f68ab689df36b42774c01915a4f72342c6890d0a005a5f3c8371d4220325e7c8631fee2f3c34f80b51f6d2f6658787ab16312f3e43180691fed)))) (q (q (q (ReplayFast.packedGroup 6 0x35432e88510aaa3b8206cc5a7171a036419480d50cba169c4318b8d1dc2221c3ed80d911821ea498d86bf0439035643190bd01a9046e460832909610356460885101061ea4431826f01b2169c2c980d5064e128a06ac26f01b2169c2c9808323aa218c63f8ee10a1e058c77d811b09fa230442887a90bf6035406d85610aab1554443456190a21ea40cf88890aab3fdc3ed8021106908a63d98e2b245643dc51640db810631fc28794bd185e1ed438c866d257a2c4206ac86302ce01ec06d85970ad23fdc30280d481b3020c8ea88630a6631fc770850f02c652f477d811b09fa230434f88510f6a1ea426d860300921e1406c830f064e0c84518826b0452155441a87db110e22245f0819f0e3201644694555859e15ec2c8858b1f0a01ec00b870102ce06347ca40d9823613f4301808318fe218c770850f02c623043da87a9106e2f9c3ed82eb110e22240cf80d90e3112c62c98fd484df09bc0e7832910c63b8408d88c10d3e143c0418c7f185e12c42c9858b0b4e015400b84ef05d652f40b18555162215841ef83fd08b219b41d282c91df91586041886310a2161c19487a90f460a1c14581fd074a26e477e45558f5638ac3ee922b14862f84a67450f81062f62258c32910c6230442880830f52128e2c3883e84df0ca44608863043b117422f83a51dfa046c27e83df065a467a08dc11b10c63fdc32e88c110a2020c3d48863016a008433c86751dc2005c1908c47106d046e0eb88c110a2020c3d4886328d6232405a8ee10042046c03c8327106e06643ed821d1dba2d4c77e411b919202d44318ee10b4e17dc04184ef185e468436d86d90b22182403d8569169a4c3c0b385971002163433640858b163002041c8c910c6020c77e811b0fea3b843ed808519722d4c0aac83301e1046e431808519722684431808519721d9c0418efd171a3b84216811b0d8a055427e882d096252020aac863010a32e41e1876701063bf442985690c0e09bc7fb411b90c602145e78cb8810b218c86180852902218c0418efd070e39646aa808501063964a4088631dfa30e45fc83870f6a046c38c819d19b5046e04280831cb22224a4088631dfa0bec7e24085810a1b14431811b0fea3b843ed815501063bf40c687b5110e22243328433071b39bc38c408590c6046c3fa8ee102aa02140418efd039e23043ed87a910c62d4c443821d0cba31b40b8c1cf118220842c88198823705540c6808510c6020c77e871d0f52046c36288c1242620d441b85330aaa164419387ab00f6283c52581711dc206cc923842d043a49345bd41718d0649da08dc863218618ec4318ff70d3e05540b8886b02360f7c735417182aa0274042886301063bf43d48533071a0ca427e883901fe3b9c2ca85471fad05564318ff70f5202144b38083016a055410e81710ad2218c05a8ee1094612ae356873b099e228208dc86301063bf410e8335085a1b1438e811a8947218c0418efd043a0cd421686c50e3a14cc08dd17b02350bbe2c4801682e3218c77086c5186e3bf20aac0b50f5202144b386ad0876020c0b8856902aa0f5c92684530b1e3b9c2a3863282e3218c77e83811dc21b143da870b0bce34246298df91bf60ce41b48f250e32238c2b08b111bfa1edc78c41558d5a46640718c4910b1021643180831dfa1ed43b58533010a232405a8ee103660bbc0aa8a4b0956197443180831dfa1dac29988c9016a3b840d9871d031a05c4216934d04390556255865d10c6020c77e876b0a66232405a8ee1036621443da87ab0946063473087190cca19a43f186c50ad236dc46081cf02aa39cc22d8107077d128e43180831dfa1dac2998085119202d477081b30f6a0bbe35680170aa60bbc25144ab90c6020c77e876b0a66232405a8ee103661ed4443888b086a12ac3d987ab0fc639847ca44ab90c6020c77e88c9016a3b843b58533010a222c21a888703661c745078a4b0956005c2a98c788957232443180b51dc2020c77e876b1da20874428815f17fe52621c4c7b51cce1872177c86301063bf43d48df91cce15a47fb86c5099e15e20d9c32d22f5046e5fc888b0f6a199c38c805907de06cc0b8408585d61da42d388630ed63bec3a3843b10a2020c77e87b50f522e34770811b0ad20e2432e8ff705de1b1433380850947398438c42ef8136027c9ed859105de13e45e485270ba61b0c316438990c61dac3a38b8d1dc20bac3b485a71df610ec42880831dfa1ed43d4888b1da210d400782ef0d8a17f46fd80850e310bbe19088c127b616440cc924d03ae0efc985421d956e06ce3d58ab282e3283c92340858bfa020404286651736221c84087e30f6e2c4208dc8630ed614cc17587690b4e3bec0418efd0f6a1ea408d8df927b6164473087190cd223041908ed1110e3ec43f184fd156e075c0cc40838f52218c1c4821d036615a45c68ee109463c5c2998171197217ac08d8083031a19ac445819b0b863fdc25285791f5e005a0b8c4a30752518417740838106218c1c4821d0366128c78b8efb087615a45c68ee106ae1ed40b884ab18421c62255c851095619a45fc909300ae10dc47e893c82e31d6c2f587b50092036438c84ab0ab2139a06cc3fd01b221ac0b88c568107218c1c4821d0366128c78b85331df62e3477082eb05de32e4610808285df128c0d9821d0712136c3d487670752) (ReplayFast.packedGroup 6 0xf5c0ac80e307aa0a3c18382a500f6125c28b847b094a12fc2668ae3163e1d3c96f872d151e08bc6378aa68cdb07847358685002e0f5c1ea80e3057235ac360461d8b5a211c29c88e08c374a0c37b801702233a1408845cb8ed600822d3ce93019915f674281ac8ad71b9c19d88468a9f245c108454d84860a1227dd46128a60dc2250ccb1157908a63d88228854f1fcc3d082a7259506060c085a716010ebe65880f083032a3c45d84a11c86212c58b820d0ece21840c08849165613ec1d7882d154e15f456844a18302185442584fa8373073c0cc41819c8604de3b68611025a164c8f2884b13fa014c35d84c10a12318c9ef4133917e3eda096c77d1176164c099812d00f21534695412d826606e4308877d117621842c9812d1e761b5409b81cd03a63c0c886801708ea314461384a0825b04cc308877d117621840dc83af0b2621241e9884b18c62f2c23a80c7221a464409681370baa1b742e5809f0ad649ea099c1b90c221df445d88610b2621246bb9115026e1b7c36e85731096153c0998c6124f6005c3f686790cb201d488b8d2a82671df445d85930c2221840dc9115026e1b7c2a7884b1aee1b742b9812d02660ebc42483d3018e14948c8865900ea05fc695821f222e172c25f867f019a005ca4181812855172e32e869d01363a1493d90af0fb6172a2a7c0790a9e34aa2e5cfc9111d171604f809b0d3906e62c988bb0efa1844029910d0a1211d40dc884b094116de30887831cf503be07780eb1689169e41993608b0f15cc39f40cb87d617d2050c6071a8a183c0aa8d45014218dc065457f8ede08143f68c490d0a37cc00b40cb8ede212c5128c4901961a1400b87ed1be515e63f687a08ad3121c38345618fe61e822aac6f510a23bdc3a48045163d14ce1fd907f2205143e330912c89fb02d456844d9895e2afa251c2e11d2e20e221ec4c70ec61d048a181f9087a128c84385d9115213647db83dd001d128e3b18741228607e463980d910de1a1433f81a91f6e0f74557443d9836183421e445598361834263843d97561d8c08385cf0aee4a220aacfb702a90fe610b828687a70f4c5c583ed8ffa38421e9c8a711250e3671f84a6843b037453341739cce238a0b7c77d0b26184441f88611e1e45f206dc86302de018643180612185020e187883a80c3214404188630b0e05cc2d383d30d8a164c06a94810a1e020c63f87a910c6018477d853323aa0e340b180db084e09a444484470fb6480a030c21d00c10f4e28780d52902496c3da8b9f1e620fe438c40618a1e0354a40925b010631fc61787b500c21d245888a4326061ecc9158e2b1b42109c1c68cbf0e3243dc47a855b288a2ff21c6c0d51a7e5202030c25501aa52040418c7f0a1e058ca5e925b185e1ed41fa8c8526860a84213871911da01846a741df8756077a1c4c67f194d05ce5c688631dc2136c0418173197213bc06a94810a1e31fc61794bd071201f421382a08713143c06a948110c605cc65c8b8d1dc2496c26d808309de31fc136885c85f71cb417d872885cf109c1e9421d81aa0e4ca4041b980ee16442a5910082e7020c5dc40d590c603540b7ccb90106171206ac863217a05cc0b785630a1e218c06a86c501061ed477081b923b505be0b9808318fe143c0b78dad10c6035436285a70f6a1ca42568b8d1dc208740dccd4b0cce0e320b9cb8d0a1e05bc6d688630b4e020c63f8ee104da143c0b78dad10c6035436285a70bfa37ec770821d010631fca5e8c2f0cda05cc27e850f02de218c06a86c50b4e222c733819b1dfa37fc1d38f3d0ad105ce0418c7f0a1e05bc6d6886301aa1b142d385fd297a214461787a905ce1eac21e8b8d1dc205cc4438dfb11161f6c336838907da09a477e86af15f615ec0108453106a20e41ea83270642115450a82b882e7143c0b78dad10c6035436285a70bfa0b9c5c68ee11a961eac21e8a4b010631fca5e8851087630bc3d486671fee19b4010864103720fbc43586b102e615ec25187db10720ca477d8533189d128ea5e87291112137c6018c34887b143c0418c7f10c609b477080b515f50b9e287816f1b5a218c06a86c50b4e430c10ecb110f66290c287808318fe30bc3da826d260633f45168e2b24560be425490f714420fbc76a416f81aa1b14287808318fe218c26d8b8d1dc208740b787491622281c52191db173e38ac915866705ce13f4762843d05f20bd45fe85b70f3110f63da871911da19048ae42e781aa1b144318b8d1dc2143c0b78749162238ac3338b9f010647543a3821d0ad21ed413793ad0cee3bf4737917b0e2909be30680511d72354c0e58f4b1e06005a0b7cb8d10c63b8426d80d50d8a10ec287808318fe30bc3da94bd173e05bc5888a430f6638ac67e922b145a199c17c90f711b20fbc4a8843d186905be06a86c510c62e34770850f173e136c61787b50f561edc52582e704de09a45b3864102de21aa173c0d50d8a218c5c68ee10a1e2e7c10e8569010630bc30084fd1cde19b47338f3f1df909be6a58b9f04de199c5b388ed0c82256ca63426f9bf609ba10ecb8d10c63b8426d80d50d8a143c0418c7f185e1ed42f3870b043a37ec5a583391a123c9438c930304d21edc137d09d0d5d087606a8863171a3b84385850f0e9215fa06cc68f0d2103563d480d501b2164c17387a90106230406c859310c6)) (q (ReplayFast.packedGroup 6 0x299a1a9c071006a0f3a162c071006a0b141a983cf95fa19b42e593b516250d4e01a8ebd06a61ea433680211d36036a162c58b013a230403881fd006a0fac1e182c51d7a21ac3d486371d4220d419387f10aee15c42ba80db12e61c6c03d849709323a9c1a9862f12fe50fc2ec435387d60cbc8cf8a66858b162c460803507d6218c19783c314e20374832834f15160de4194869d107d07c601386430b4a1b1447240158652117c34e81cf0236005402a847680e30cbc1f58353004e07fc75e886b0a7605d40f886f509ee0b1446b9069120e211c3c68070858b0cbc1f5835310d605d475e8dd1010a00d4162904b079e065c05c830d029624144988719165210b420e86908e330cbc1f5835310d605d475e82c5079e02e482581970296240c186863b0f660af40f88dd1010a07fc1cb8cd1070200043bb870b0e3229d45348a6f14ce29849418fcb1016005238cc3c30e321b045688ac3143a27cc9db88b320922b0480094328e3318ec4318b0d160e280c459904927fa47c480094068e170e5c000838115362a4c1fb93f88d830ca435dc8c11db91a4602b83a289ef0cbc1f583530b4a21aa0f8c32f07d60d4c43585a503e1134668287a0871b0f3c218814a83e30cbc4238ebd01b61e1c1f5835310d605d429d80271ba2021401a81ff071a2c4c5038b1720d20e5c9d682c52096000445983cf161e02e437686eb11a22354483892903e10e361f5886b02ea3af429d802703fe0cbc87d90f911ae23a44838929283630841f5886b1d7a0cbc2d280d7108e052c0cb838c83e310bc21881f109ed0e3682a8c1f0d7607c2116d0d920a9021611680b503fe0fac1978ebd10d61ea429d838d09a21e1c3d980db0d2202145d6834f06d61f34033897d0d8227fc19785a501ae1b1683688468d831ecc29d85a518ed02164558379072e00041948777010a20dc3fe9121002d0e3605a803515fa44ac36083eb10d63af429d822d115607fc197839319a2211c5d6834f06d614cc81a81e911ca41a43c38de50dde1e3406d83c9079e106405c88cd141627ac3fa876107191b0605a8ac307d621ac05a8035065e2bf41c993d28d3b116496281828d2300d429845e99426273c5a2424d906a20dc39e873b0b16164c27a85e90499134611688ab016a1a4457d44a18eee484a116c0b50dcd032e16792790d3900d606580351602032c43183d30d89032e425803507d602d40c080c70ede291405a818100d208143b784a11b361fb47bc8aa709a217d47f78a751fae37cc30b8523237501c61e483cf032e3e1a01ac03500e23fcc804407180e222f436080c70ece1bd401a83eb10c60f0c75e94690f521fb411687a0806b01c445f86c1018e07fc197870b1096032c3b3882d10c2176c30886070e32267c4f1803514c6299436885971a42296c6c685b1108e19143ac8f7f01ae44ca38cc70b117e0cbc1f5876710c2181c30885db1096037483286d1246a3e4453e40cb80e21b04063870b0ece22fc42583eb065e20b44308a6b0c22032c186906500aa2a740fe891b15091c2e1f5832f06f20ecc1da834f0e3203747fc40718d82031c03883eb10c60cbc1e18a051ff61d9c45d870b10c20de41a78a1101ba29ec8da8a608e17184430386151d1d1b060388ac30dce1c2c360471987d60cbc1a78a111eb51c2e38587158ece20b2385c3eb065e299c06590651532224454046c18d8240fa373c8630d8b334c65846c195f201c444183eb065e1b844238cf715861b045408011014232c2360c20d0e9a3dac1a9407196a210743d49055051e1b0437a80db08760fac1978ff3218a01c42bc80c680e301c457a91b514cd1b06642841d183e05ac5a8853b065e412c0ff86c1175a23a44bd87b90f0e212c06d46c188760fac1978ff30d821b1442592f68d8b46d480446c1871e3ffa35dc08702951a466748d0519de129a1dec76b242507fe658863b147e28ec1de8a4f018e1a4406780dd143e433c30a91b514462844784837906fa28bc51391c3267207fa348c0c7010201fc03e805d014e016402d83eb065e0d3c1a98691143e212c7ca820d14461dbc448882d144e32b45174691818e0e540658a231122289a1deca3b0c7628fc1f5832f233e287c1de85970b4a28dc1a791b10702289a1dec69114460cbc1f5919f143e3af43d48851147618ec51f88470d76035c1a78353070207f437d8a27148646c41de8a370e3617847bb46bb865e211c75e807f00fa016435d8905124a052c0f893ba8d770cbc4238a2313b6265c02d83eb122a1a746e88cd1070228bc51386c1119a1bb435d46c18dd61aee7048a468d3b1bec86a4691a2b63af4428807f00fa01641f5832f072e015c1a79055183e035c2d2814b108e241c49381f08d1f02d44ff446988d23eaa341c4db240e3b1c6ca44a18c6e02d44248b2b10660eba0f0c891018d04463418111016a21343478b2a8223213405a8637161a02d459584a1016a2cac43583df03c21bdc94181111fdd1a0e3b080b500421a0c0c0468f8c6e02d46e38637016a468432488c1064e1f4c41f86cb03321282341c779004119fe0c08a8f072e2ca2336c7610041078605a8b2b184202d45958833165244c443581e10c3b0d0c34041e1816a20cc5948b2b164a44c443387b313ae456c3d88cbf0be6321456880d51f661a7c50d861d10823f447b181e10cda) (ReplayFast.packedGroup 6 0x2d843948a2d12ee1b843dc834b10d10f3e03e807f00b6020402c805d0222292410c8a4f0ea20c0452980a9014a09ac1158a27044228dc13f8a1f0bf60f3a13fd2a104fd0f3e03e807f00b6020402c805d0222292405480a50432293c3a8826b0456289c11080a721ba0492180c2190602293a1a9c0dd11d509fe517826787ea4d0a10cc111018e28ea0ffd1b7043105ae31b88808223016c040805d00fe016403e816b201e099c527839706a6294c8b38a430ec207fc51581110eb628cc13f8ee90fb61ab43fa8a57110e19749a68a3a84ff07fc51584a5098a13042638a370bc2417c32e8a3b101e3a3442c80e2822305ac3b080a9014a09ac1108741208e09fc25287db0d5a1fd452b88870cba044451984c1101e28ea1c6cc6103610d4e1338a4f072e0c0602d808100ba01fc02c807d109a3e5410687571f05099e133884914a5099e05280a704ce28bc1c6830106a61d9c45e87252302287c6dd8d8886a728dc1808353147d0c061c68267145e0954180438d84ce28bc1be8395144e287c18e8a3706a61c5451f43538bba084a180c767014a029c4168137143e28cc06e85f9024d099e1fa838f268508b605280a70742049a10fc0db10cd084e31d86a68313220c8ad416b842606240b582550fda099c116821f14861efc38d90471ef20b843cf8b4103f214fc71785251072128c30d8327056d0b96477801a845b099c109816b04aa020403f807d00ba016402d822d0fda1efc38d8f79168238bc22984a284cf016c02e807d00fe020402c81f1045b3e5410fc21f0442083405480a504c6099c1c78397072a1d645178a4f143e4794519421f82d64332109c2551402084c10f82e50af1084e12a8a0103e31efc2bc418983123f0a0cbc849149d06260b582551092293c3ab8181116e28bc1ce816b015202941358221219906063f687c10f421e7c41b883510220c0429e832b178a01ec440817f07ae09420b5c7610ece4c745274157891a3dfa0a5c0a9014e106422041118bee029405584e681872224443819f018627fc51d8b42818719a4572408793521aaa042c5f3161901c600a8abc805301c40c085b7005101c64258181113600a48da807114ea181c0c44029805201c60c0877f1cf500a60148849111a185c3058de28053212c014860f109225ac595402980aa00a44258181076622f4194877f178e0a340fa815680532b444248212802b021400a80870cfe3e3c06183eb065e021400a8087006a2ca45479385162e3edc03881fd160219b401481110c8621b2088c529022223043d487b10e362c947e592830df2005c24d867928d64e5a014c085002a00d45948087151e0fac197867f069e01c47b78a1b03fe052c4368003805223a44bd8cbf04023d8c06b88470006405a0a5c0710052021401a80151652021c5478f6f03fe235c48388e9125232fc9c28b17160219b40618fb707d60cbc33f834f0402286c7b180d7108e405c0f886eb164a506c58f87bf029606344b340c3806a021400a8b29010e0fac197867f069e01c454782011ede4e1450d802903fe2b4475e886b0a7605d483484970dde4f82043c0c304aa01c401481ff07d60cbc75e886b059e14ec46b80cb120e211c0cb8087001207946dc40c3810a005401a8b2907d621ac1f7836b161a0e64a1393590d8229d200ac01504aa3084061401582d60fac00a886b1e1a0f3c34e40c39d7a0fac435853b00e20b3c01481ff065e235c06589070185065e038905503ca021a0b5c035002a3af41f5886b0a7601c4167802903fe0cbc5098acd083a415460f81e502d623a465f897b173a0b3c37d878d0f71005601a819714260054038802903fe0fac75e886b059e14ec116835320aa07941c6820d20d21e3424bc07100523af41f5886b0a760b3c0ff8cbf065e2e721c6cebd07d621ac29d8071005207fc19780cb010e211a1a9c07100523af41f5886b0a760b3c0ff8015032e08b446b8933006a045c21d832f085a015c06583a3092d08b601a88630786059c320836b16120de446081d71ae1065e00a843b00e207f401a83eb065e3af443587a9059e14ec0cb864102d60dac1e793bb06f200040f283290e161aec5018af50b963cf41468cb506a62b9c0238ad7166a30ec2a68b0304221c6c48b847d12be32ea0cbcebd07d621ac29d8071059e00a40ff832f11ae241c27b800504aa032c061c847010e00240f2838d0791021e0388ebd059e0fac435853b03fe00a4474892911ca245446b8907065e0844675941b0186052c0438197045913de00a88c103ae0f3c27b829f00011536167802919d61beca0d88471252167c2ce88d4802b00543738015006a153400283eb10d63af43d4807103fa172c362871b08fa1a42362c54d07d600544358ebd00e24b9438086918c76322c534454d806a00548274353874a153200ac0350d2229c487a8014858b1f743c84015806a1a445388353058a218c1e18a8b002a2a8c1bf86c4802b23041d280148d8b0fac19780350d223204538469186a60b141f58863078621ac1e786910d3b0dac27b469191820de49fc8015000113de19781ff00e200a41f5886b1d7a14ec0658497a7a6211a1e7c0711d7a0b3c1f5886b0a7600a40ff832f092d0d4e038802903fe0fac19783531d7a21ac29d82cf079e125e9c28bd5072e0dac8659068879f00d4a1c8a5b0b96))) (q (q (ReplayFast.packedGroup 6 0x4e8a02ec031099a133c102801710921dbc3f690cd047a042c767805d0d1215fc9f887d10a0a196a02ec84902163b3c3f681fb19a62bfc02e85d310aa01fc0a78e371c2e3bb203fc0cd01ca01dc2ca945f1069017642481a9019a266c1d74031894a224402d82050ede0edc018807f0e7a08f48da805d233249d430782bb020e174c0d481a5019a050c07082751c6e1f14292405d909200a4799805d01022b046658ac4810300d464280f11066351203fc0290fb601f675d88330b5101769c887d8806313043f68051076e185c3b782050d463924424884b0e7a08f476d8e3d028207144cd8e371c2e104c3d08031119e488202dc7ff114a224a012c059004a41bc027405980b6294c02c8a4f147620cc01a8a2a80b7065c02cc0a9147e016c02e807d00fe020402c82131f2a02543a48a470eaa28cc08880a5014e0f3c51b84c70be63c9432e85cf0bb218341f740a980b6017403e807f010201641098f95012a1d245238755146602a451180ab14a6089451783291182383c08d86ad0f52073c18040ab80b6017403e807f010201641098f95012a1d545198593015602a45118749148e08f41208747116a00bc517814b106a1f043ea8e7d01a60f5402d805d00fa01fc040805904263e5404a88b50152288c3aa8a33005e28bc0558221024a289c0888ddd1455034e0928a2702220f7c92480d28297016c02e807d00fe020402c82131f2a02543a48a470fea125a069c14b145502560548a2301560884088805b00ba01f403f808100b2084c7ca8095201e456c67e8a470ed608f41208203145e0ca40e386e3024a289c428821914a622dc2028459076206246918ce5146628dc0738c4907aa034c16d801705b20ae210cc0ab0152288c110805b00ba01f403f808100b2084c7ca8095201e456c67e8a47047a09041018a2f038e08643ed87f70d5a221c5c781610cba142c3878a3a8433016c02e807d00fe020402c82131f2a32a431b8ceb07be02a4511876b015608f412083291476086451f83cf146e466434289e08433230422e883d039e08620e3c0ab044204945138111038d025608880ab044204945138095038f28ac359915a812b016c02e807d00fe020402c82131f2a02ac110809514924b0c3ed81251d02342c129409588a602ac1108125144e044404a8a2b0d66059452b40958152288c3b583290f8a3de43f680ab047a09044c4924d00f613dc51f83cf146e466493a8095038e042c2be44f7918213160ea81988603325c4344213842602a45118777015608840928a27022202940538225145e0ca44608c1722b61acc515924d296e0c02112c2030449084e51f884d14a617cc109427f8b163a8c36a41898bee062210cc58b002d02ae13f8a330bee02ac51f8219044b110452b4219840628bc08880a5015628fc0548a23014e0fdc11240ab84fe28cc2fe8219148602ac05386b10c76131210cc27f04310f3e2f383ce898b213452944978406295a13fc27f08a728bc8ad8203824a289c2118202888322ac6ed8e708603287c2fd8d8884ff02a45118267143e17ec50f8111014a029c6c442678652099a017c02f0235080e088820284cf0ec465741df812a01ea092c11104fe04940548a23014a029c1b7837707560fba092c07d00fe016c040805900ba02a45118243149208840928a2f022209fc1338a5303be2144795884d14ae3e543a492c319fa1f6c5258219048b1e042c9824483bf04940548a23147e0c042ed86010bfa179c50f8a3303be28da180c1110152288c05280a71e4a0c0451b91f104490fbe0738ede824b049413fc27f0bc228da13fc0a9144647c42fd8a1e824b049451f81110152288c05280a70d8208966c48a1e824b049452980a701560fbc50f822504fe1aba1f7c111014a029c3008d88824b02a451183a50222029405383ef143e1804621812487df09fc10943cf9e4a0c06330915a83130294055848d0eaa13a2088c18902210896040807f00fa017402c80ab00b619746c88a570cc228dc0848f4b109a17643068f95094a372451941898702289c1cc8a1f044a28fc1bc818914ae0c0433083ee8603089451f8399143e0e045138f2504ff02a451185fd04fe1e04519427f8152288c2f385fd146e09bc5194225844a0e6450f422d8eee305a112c393145e02a41fb8a22843328cc3aa8ef482230e4c51740a98432293c1cb80a90432293c51b827f143e17bc06e822c8153456c03e807f00b6020402c805d0222292411287dd14961f6c05480a50432293c3a8830114a609ac1158a270442095475680150f7e28ac7408e0d0f3e44ec1bb810d0566147c00b427f80fa01fc02d808100b201740888a490152029410c8a4f0ea209ac1158a27014e09fc2238a2f074e0f3c1f7cf3d146d0f3e8ad8219149e01f403f805b0102016402e811114921d4413f888b0cba029c0548447145e16d433083ef147d09fe03e807f00b6020402c805d0222292405480a50432293c3a8915b0602294c13582250e4e08ac5138221110a09fc8638a36844b01f403f805b0102016402e811114920864527875122b60c0452988870cba0f3c2da8d09147e089450f8267145e0fbe460946b0bc216fa112c07d00fe016c040805900ba04445248219149e1d448ad830114a60f3c5cc88870152029413582251f06276c05389970bde08b409280b70b76) (ReplayFast.packedGroup 6 0x2b0a3e6ca0121651ee64dd86248f6b21447b247ab844a2ec411947a3978a391a3c7c7d511011e365d0822486db254c0cb40cd86da03323c1cc490d5a38fc00b477d874a23da3bcc20907f626e23b6c9d7138e1f744e5473f96420e0455047318f661ec40cb472f8a6250c238ccf0b15160df45514715852a0892387caf919222b52386c1b501f11bee13581968df308640cb4095a49a116201bc037191d016601b8094800700dc02c80028bd301642f440cb80b2032a379c05920d10d6601b805906b1047601b80590239019601b805900c903be01b805901dd08a602c82288dcf00dc02c91748d9b016401b8bae82e700dc02c81728d8b016401b86cc8d4f01646af46a380b200dc70e46a180b200dc486469d806e016461a469180b200dc5b3438380b200dc1c1403f806e016401f43f3806e01641f9437b806e0dea347c03700b24f1a346c059006e365a33fc059006e405a338c03700b2388209ec059006e04f2150c059006e0a82336c03700b24492331c059006e30ca312c03700b24a92158c059056104c602c8130852f016401b82968c3701646164617806e0164338460f806e01647f1460b806e01649324607806e016433145f980b21f3220ac059082917be01b8f208bcf01647a945e380b23ce22eec059006e32ca2e5c05923dd16fe02c803716a916ee01b805916b116de01b80591ac1167601b8059193d15fe02c803711a515f601b80591a2d15e602c80370e19158e02c803729a5153602c8037248d14fe02c80370d41147e01b805923b1146602c92328a1f00dc649450580b2323227fc059006e44a227bc037228d13ce01b80591359139e02c8a2089c3016462d44c180b243da24bc0371fb5114e01b8f62887f01647b8441380b200dc37943ef80b200dc7ab43e3806e01647d043cf80b200dc7dd43cb806e016482443b7806e016452c43af80b200dc1f14369806e016478c431d806e293216cc03700b23c8a161c03700b23c6a003c059006e001a15dc03711a9003601b800c856b00dc46842a7806e2daa14ac037119909ae01b8b60848300dc02c8b42844b00dc02c88f08433016401b88ec842700dc02c88d8840b00dc02c88e6811b00dc02c808c8407016446b41fb80b223a2033c05900cd071e02c88e4838b01645b2419780b232fa0c4c05914a905a602c803711c5054602c8b7c829f2b142878ac082971d4c5f04125839a22ec30a814310c220640d586dc822332547a78a848217500455c40e58f0213fa069cb77079502f602c8037066a2d4c768842d1e5e45ec8b585631e36023406080bd1252211c70383d105861e3a054c86b15fd029e01b83391bf646e2052c4e122d500f68cd8af080770f241e88169207900e60eb868c806f0294509810b014e282c01c89e7022202ac4fb8037140e010c01d4037814a284c2fb8037007a02a201dc9eb06d202941c08a12807300e44f180e501a500e601d80a514261d6c4fb80a7141600e401e905d133904460528b4d142503960528397142500ee0528a13169a02945098397007627ac85a80d313c63cfc4f9884d142e3f7409240d3814a284c01b80390bf6434a01dc03b01c902ae3b884c70c1a1e9a054c7551fd5029601c80a913f602940558a02814b02a44fd83d31436029c50580a513ee1db401d8b6f0bc6278c41689f3089e36744f540a5815202944fd40ab916202aa054c0a71416212c054803100d227fa054c9e7014e282c8c089f71096281c3ac80a913c60e5485a40a9814e282c069803b00720c7430789eb065a02a44f3837d06cd02a63b78c64814f029c38e80a8814f284c05580a713d60e0401d80a713d6039601c8ce4814f042c05389fb01ca47c44f340e58222042c05389fb01ca05061bc8f3c822304442f98a028223042c053811113f504965018111a36227fa072c75101ca00ec01b803d04d62ff4608872f061e283c50387db0f7e20dc41d877513ee15ec273410b93c617ec1cc80370072434a072c0ab1106034c50980a713f600ec4c7803d17fa283c0858749140e213450b801513de04444f988c301ca1cc44ff87db0ce6260a088ca17140e283c4608a030c7621ac1ef861b13fd042e02c80d3142600f401d8bfd131e3044a5e8a071082213450b8c2101ca27cc4608a030be618ec651886b0b5a0b4484c40e580b230841c98c8516a214cca5d40d3909222f445d8a1713e63f7450140ab8d1e286a054c0c713fd029e4ff8295142600e401e8d92814b16d42ef8b6e812b016469780f31002222c19c835d214902062f085f715a501fe15a82ad02b6054428c807a80bb22dc3e0805d012a01fc44080a50f3e1e946828f65167e020473582d9087e444c5e940a59eca22dc3e0805d012a01fc4408b3f0ca23b2415380810c4a0c9c00b8b691cd62f4c21f405d916e1f0402e87ed0f3e01fc44085411eca3a6c59f864b0b2a439204ac849116e1f0403f88811eca00843278b3f0c964232040c8b7109200848148b3e80bb1fb402e407f978a3d943278cf480fb1e04909405d916e1da43e09213030100c602e803107661dbc3f6917f117a3de419484f310790176018884b0ede1fb445e8f7906521b4402dd4090ace20f201ac03501e100c63b780310e761f6c448805b00fa00a2018c84900b62244014876f00620174866822100fe20cc54c844f158501fe0788fc9006a)) (q (ReplayFast.packedGroup 6 0x3ecc2d78af7091211fc4208845166e1ddc731835107f620fc41e81c70f521efc3ed829515f607943c946c58f521f043e78afb1eaa2bda2eac6050ba91a8e0e28d108bab131c3b48d1312de04342ea46158d8a2c6a2d5c20d0c7a1a9c2d586a282ef05dc2e5454991560c8440a84a687a70ec475243b9909215243ed83d307723b622a4c5490fba1b4439245499092409c45b88830a9241cc37d88b711061f54440840522324e0c14481d70c2a43ba2a4c849116e1f6c19483b111962f142a4802115f11c9642488b70fb61c9483983290762232c5e2854900422bea392c849204e220c45b82550e4a1f544408405000a4462392c8b70df72f1444087a90f9e476c63f91568da3212481387db1106075c30a86d10c421bec87787a30f521f3c8ed8c7f19411bee0eb88b70ca626f45e290ea8da3164c89a86c3a6f626f230ac7db0c2a26f4361937a8c2b182430981d71092409c44188b70eda1f6c30a85290faa16444408df1194a1b6c1ef840500420ca432e911919ee41cc19783971e3e37441a78f6f03d24f9437783828c2b220c30986211092409c45b8bc50f461ea43e791db18fe13bc239915520e511ce19494b687d7115c414845a87a730143288ed8877322dc0108ef3167d0ed62c983b4858f1d2492282c717250ed645a86130dbe06bc0e98c05107622041878efe876723043bb8329220a484a1beca871c562a22039c63f00e5078606e8a6e82ab0ee4239414380f23d4209bc7a11d2e20ea099c1cd020a050a00ec01d1d25031e24687591da501a66ed80d9112900d600888330069008e01186c500d20ecc09b406980d22b3c1be86c5165604cc0638891267d04ce362802306fa197482892f2818f0df4595800507a501a6011884b162a479453980dd00d22a34a48839506a20cbc848406980461b148c0837d00d24bcc5858af123ca29cc4489123154901a670a81368063056c1eb402386fa008c4258b1500620784546883301e24afc06380690ece212c01881e1105a26c2034c37d006207840aa4031802220cc078813300d21854018837d1f6d00c61be80230d8a212c01843b38d8a212c0188afe82670df442586c502661b44546413386fa0ecc12a86c500d20df40788fd9159e0ed407881330ece21821d6c3eb038101a61be83ad154a29cc4258b151f3e2a340088031806201a2368c03100d2008a362c37d0759184628f81968ac3156410c8fc087d7081448743d395760ece4198022875b031c0114307860e2fc21d4c4a518250e0e06b80df0df50df605a801080b70ca43b5805b0e750b9656b8def16090b7600a8ab084a7094c4a78560849b0054007423591fa0892096c1a1034e050a054cf030b0a1a540d281428143173469f85970bc22fd464282a116a2109436240119096212457f8011158602847fb8b508143008c4528e748023008c00889b515f500460088a8110962bdc4248aff2502212c008802315022bdc452874d17b62be2011c0a115ea0b74054802900222a0442889bb1eca2bfc0118ac320820e3c29f402381422bd401183ad15f1008e05480f110a23d9457f83eb00222a044258af7041a028457a86e1049a2a641d48023024b2e5456a40a98f6a2bfc0928ac307660044540884b15ee028457a88bb16a21ea4054823507a62be40968a3d15a908d616f8d35082e05f48f541258152100c92680a115ea22fc1ef83b300222a044258af7046a112c09289711d9a1d9c1268321049e0dbc54c424d841a0cb41be834c824b00440118ec715aa2a044258af71a0a04941c142358f86164445f80111502212c57b820d263634140e78d8508be0ed48a840a98f6a2bfc0508af500520044540884b15ee0b9454c823501521ea44638af90ece20b477840a98766093472880a8849b00a43da8aff05ca08d40508af511760ecc68287ed039e2be422e830f0c2102a600880290f6a2bfc172823501422bd445d81b9061e184457c876701520932308c01115020b9454c837d01422bd416e884b226e2bda0dcd31b0b1616440dc801685cb028457a88bb00220ecc3da8aff05ca2b0c5a887a9117638a41ea83d7055a0acc64e83d3049e0ddc0d38d0517de005a1e9c7670fda20da172c3a906e20b941eb43b38f6a212c57d8aff01422bd40088a8115ee0b7494043ad80222a044258af7026e1d9c56a882d070700b453342dd80222a044258af70eb21d3456a813715f108d65618011150226ec54c8eb3070502864288f65014105be2f88d26814305bc572869f1e0e2bfc66980a11532212c57b8c8522462b0c53391e51bb248320b7c69f01422bfc6698a9900222a044258af7065a08341be8c85158602a457c86e10e9a047a054c8bd0022212c3b387252135028634f80111502212c57b80a110922bfc6698d7914ce00b43e88ad507523e4a050c02915ca1a7c4248aff19a64e543e8401190a23d940b78af90ede02a466983d300522bfc42591b514ce0044050861115ca015416e86d1153208d4561401182de2be40548cd307a600a457f889100222a643dc8ac282df02a466983d300522bfc4dd877f117605bc57280a10022218456183ad076505be0548cd315fe22ec8da871d0b6a1f4c56a8e1502de1ea45f947d38152334c4258af7236a471453343b38c4a2a62054c84915fe1f4405483df07660ca445e84588153212405447d1990a) (q (ReplayFast.packedGroup 6 0x1ec00a8f47155d0db617a836c8a93194c57f88c1012e055c61381d508ba1524580882710560c843d48787002a219c55786370db619747158af907aa3a1473e80171c82161a0abc65315fe2bdc3438ad502ae082e3318afa82af194c57f8af7002a2abc04b868304161a1c56a809711821ea470b81d508ba0ca40ab8a808d0f082c04b865315fe0e147078a81041a00549408aaf15f61a0c3d487051efe219c42186fc8d0738a41ea83d70cab01fc3cf420b80222bf43aa875715aa383c54040978ca62bfc04b8591249a108204bc3df04161ea4329809684170f7c3298aff070a230441a883b0e8e0ca422883211502129c580886b0c6e1b6c36f88690cba19ec2ed8ae50caa082c57b465580222bf4445874713761dd43b08ad515f21c3c6ff906b183a12bc420859f0336062439646539ee6077c46086530d06195435f882b08b91a0e32988c100222bf436188810f521f046028afb03aa1b8c22e832922ae2a02329c8c100222bf41ef8405178a2abc2c887d510760ca48718a8083bf23040ef8bc50ca616443ea86db08a220ea0efc8c103be1954602882b1cad19562c888c11be21e8c418938a83bf2304361888112e6301203fc2b3055a01fc00b85152162077a296cd4908a50db63c987950dde14b42ad836d0a190c8e45c8655137a194c20583228cc71b8c0088afd15ee036c650458595ee1d2457c408792c2021a2aece1f18b90e160088afd0732299c1c08a9906f23cf41c244c58cf642521c2c385093f004457e8393158611a61cb8a8107022a641cc86c114cd108600a8aae870b218c6698ae500222bf4435834923350d8658088ab00d10d56210824084b70f841e1801115fa0e4c21d825b160241041a0cda108263d6212dc3c30682197412d4341802a461457f42d9887e1ac216bc92b062902e60088afd07262abc19783e1069e10ec58090410cd6110c2228d3902da13dc05c8ba4856b0ad4487425b955e005457f8f5916022abc44f8ddb230a03645728bdb11262be43f7849f15f507be3fd8e250b0a06a412d41e780222bf43ab8749150222cc57c40b380222bf45618a6703fa079c1fa8b5115aa322c3d48775016507a661083df07ea0d041a58ac303d2351432186d111ba242c0f790e714cd07be4dd801115fa30840e3894703f6245c1fa8ac306960d040f785b108d215720f7c3b7098a2a040278fa9145107a61fa8ac3184226ec4338fb303de16bc2d991610b3214e479f81c714ce251c262849081332a6404c8cc903d221940f78f3f043a1eec1a841ef80222bf461089bb15ca33dc9578c5f1a32071c1a1884708d21bb414a41e999922a6404c8b01184226ec4358355069a351432186d1019e169406e821d066223ec7ae838315ca12cc2c6868681330054557801115fa30841fd886910d60b3c31b8d4506aa033c2d2821d1eba198c01c81d7074e2b943418ad4809b2be4196804d070a004457e8b01065a45ec1648ac3184226ec16b822f013209043688fb305b1026656182d7013226ec0088afd16021f44540832d22f60b246108163173e21040f78af503d20fdc5334099845e08844dd801115fa2c043e88a8105920cb45618c210e9e1c8438f8ad51112211c13383610a32114c10e8a6702422e7c04c42d79376004457e8b010fa22a04196917b0592308467287d3183a1f9c16b8b9f0abe4b0c3a78af517fa2bdc56a88c115f60ca43df84b08fa708641208205032e1b4447f8c5f10ce3ecc29c8dcb01f11f46196917b0592308400a87510ef208ac64d82d70482246436882a31f664b7c16c404d80222bf4580832d22f60b245618af90bee17ec3e88a810ea208ac16b821911b624ac026907c8fa3004457e85f30bf6299c1fb8af48f87190c9bc85391afd1ee610186f3126e219c1ff47b581ea0d940cf8d2e84b32fd462f86f883df0d840f7888b17f208641f1819718be15fa0f4c32d01ba27a42d7812304b207a2070c3b101c204ea3bfc7ed10711dbe0d588788ecf10dc34e89411f8e24440df40a79b02029a392c74f1ced096e8e4825b06ed1bee118841f06c51b464dd8643038911262108b750889064622181910891032e32286431376211c065886883d3191432185b106a20d3c37e81e907f646240e34663865223041d286c108b2299c10e83df249a1c4c1aa8663045a2bda2aec5fb01ba0e642d786450c86207c2d883f50682211c37e81e90aba1242036c39901ba35640368355066209ac1fd819683cf03740088afd073217dc26285af0b6211fc322881f1b1a26ec36881e7108607a4528834f07f607140e3890b122a15761088c57215249b20f3c64500222bf41cc89bb108e079c1a0833304d60ac443444c59376004457e80dd0da22bdc1cc8841108a16642cd8b371cc60d441fd84c50912157433f8777150115760fe89bb08fa122438d81c700ce1ea43df829512b22bec0f287930f2e157429544c580222bf41cc80dd0bee218c4dd85b10b6621142cc859b166e334c321864514a20d441ef8ac30cfe2a0406e801115fa0e641a881fd13761b4457b84db022e015446083290eee305c14384c50b1611741d981cf19551b462fb848d0b6237043228358898b0ca406e8015155e004457e85f711821b442628af7091a244c2d88865166d131619488c10eee20fc2628c268da3004457e839901ba17dc4dd8dc10b66) (ReplayFast.packedGroup 6 0xdc411084a5078237a41218af88173000c54c88b51e562c0403680072082213457b8171212a08740198a671586109c21280b91bae1bdc57d80c315aa164c3029170818722d44268af700222bf4362848d045a277c64540b980222bf453385fb02e201b44dd85530b1609048b884970c0a37642d84007916a3cac580806d02e22b0c34f88890fb6001c57280b90dce063413480c315f248ac57d87c104b62abc37b912f22ca1a5c4de851516bd030e0018a99116a01b40088afd1586175456a85f70d8a111c222830f07be20ec41b88810af61d1c3b0876b0c6e2bdc5408fcd091a2ce205cc00315321f6c45a8f2b160201b40b88ac305d6496c3f28af915f61f04459912f026e16442c585251bae043c2ec400780da22d47958b0111121f6c4458ac3000e1f941788afb08861f041ef8881137a262405c4007819601b4561801115fa000c54c85e1232e3cac58085cd11121f6c4dd884d15ee05ac57c854d1e2e2a040618ff1000d05ae57b806d1586004457e85e1232e1f6c4dd922b058e0fbc6f48afb1502091479640cb80da00440018afd1e562c045fc8ac30b9a08945d885e1232e165c44489bb109a2bdc87c82370f560b1c1f74003865a004457e806d15860e1c34f89bb04b62abc0018aff116a213457b84411602108c0658ad50bee1b142468f8d23fa0d640b6816b0b59032e0368ac304b62abc2208b010846213457b88b5065a004457e838706ae05c44dd85930196362c8fe80e718122b9467b8ec10c261b5431b89bd10f61b3413082231501032e2c988b502e2004457e85db0bc217ec6d186d515ca299c0e9887f0ba6006c1eb400380da2b0c1fa832d00222bf41c38c8510d219143218d4101a2169416780030195112610c92190af10ece3018c4e8647096c561416d9b160cb41ef9249088a0d3c2248529023205b4351417188822c040368ac300222bf40b8838507662b944dd869f014105c60368ac300222bf41c9846b08d22a6457f806d1586004457e844116020ecc57281710cba26ec4268af719ee431c69784a501ce0c8c1bb82210a922b54387906b091a113c9bc94030b62443c540902b041a3fc47bf806525c616722a4c01100da1104580865d109a22d41d985c502e2164c7748af91c562bec3e08245026d11ae0088afd07661784572446988822c040368c4d1585113e0088afd218e34bc25280e70e761d1413c8221089e2a621f6c8370d7a20e21d9c3b3153201b4561867d160219ec0b8865d04b62abc6858afb110e1f7457c8091a7ae092c04843b380da2b0c33e8c4d16010d860e084448647004457e87570e922a042e38af882e33dec1d940c39502004457e87571ee5025e1d384fa80db025c0088afd118201b43d4881306462bfc0b8863706c21b6c4b981cf0186385c61386ad15ee31fc434870515f24dc49044361812e19741b083b387da2c021b0cc47012d0c8e40a88c10faa30145e28e5682e3321c03640c380da025c0088afd03aa073c61386ad0b0901b6036863701862b5408d817101862b542c980970fb651bc309846b0cba17420b8c01115fa2a041cb859314ce014c10e8d510bf616cc4228cf708fa35643028509041a1dd457b406d86462be41d980c315aa164c4608e7f02e22bfc08d8a8106c2299c10e806c86c3030c56a85931182025c3ed860506c22f7436a406d80222bf42fd8397012e1f6c4dd8ae519ee2e648cd87430c861914075867f00d90c8e0618ad50b26230404b87db06450ece0618ad50b26230408d8a81012e1f6c0088afd0ea22be4191c7f50d5a2c040e78bdd0db505c60618ad502362a042c988c102e2220473f83df080a299c8788aae82e3030c56a811b1502164c4608637137a102c193883f0e8e1dd43b48af715f21b84106801115fa0e5c04b87db193235445c38a67215a2a62061c01115fa030c57b875507662be43708171196e2a020b8c0c302e22bfc2348af711820c8c44083df080a2abc19783f7043a0d3a191c01115fa18dc1918a67091a4e9a234c01108d22bf21d9c01115fa11a404b87ed15f6030c0b88aff15ee230411688810f460f7c2028591155e49647c08a80845b004457e8755137618dc4de82bd0bee12347888cf30ac5082e4608e830f4505c60088afd15ee1d5404b87db0d3e05c45808887045a2be43f6820a845b22240cf87550dc235f46a581630afd05c604b87f50fde2be41d98afa8187230404b801115fa030c3a3875b0e9e2a0457c8329109a1ab441f8aff02e21082061c0c31e69055e194822c8187055c57d88c1012e1f6c21d869f13760e141d98af90fea1d844b38b01031a073c443865d002a404455781710db61b7441f86370652219c4358a810f620f7c1fe81c508b6242c0e1835314ce0e9c3048a990366030a1d9c6e9012e1f6c34f8e7717da1ca457284ad06c2221c444819f05f215fa0abc6f51182025c3ed843b13761e1c42687ef1a0a2bfc58081cf110e197400a8aaf02e21b6c31b886b07be0ff41fd87b908b611742948329064e3d1c03d40978ca62bfc04b815707662bec3df80150d062aba253c5930eea20d21d9c5490b0e2be404b815707662a043298aff118210ec0088afd002a198c5808897094e3df435f8d6c8cc71d4495e86e902c6326c9158e2b033e1a722c3c09702ae0ecc3298aff11821d844b38835106e073c2c8832708b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bfc00d8af915ea2bf44dd87570eaa2a0456a8cc1153205945808693110e458c0b98afa80ff1974001806d15fe006c57c8af500fe026458086990aa6133c0598af701a61d1c7bc80d51945034e00d8af9000601b457f8af51376222c44382fd21f6151473781fb038a26141208e671532382454092810fd502ce00180990d3215dc03f801b15f2133c1cf40998036059457c407f8006006c57c81650d2501b6426801b15f201fc0368ae501a6004457e800315ee22dc0978afb0dc6026434c86ad01662a043ab820d22ae1ea4242812481670ca43b58ea2813322dc00d8af900fe01b457280d3160202640d280d906523e2c22f8405074a02ca06cc01b15f201fc0368ae501a6000c7db80d9155d04be45b801b15f201fc0368ae501a6000c3f687c122c6016c7db8aaf080a1a0a06cc4051d09034e8c680d880db000c00d8af900fe16d4036869280ff04bc1ab80d315ca3644580816d013210ec0018af500fe21141978bf7067216345fa869c80ff004457e801b15f2034c5728d911602026486384a500fe2bec8f988870dc61f6c1cf8af680ff04bc00d8af91b22000c45987ed0f8244bc7db8d150f422abc03f8be2825f2a646c88b0101a62b940088afd1bf202644dd8cf7109a016457b40d39b222c040b6809900222bf41b6812f15323b4455780d315f6221c16487e3048904be0088afd02da218c0018af5137604bc5408f3f109a087457b8d3d108a0ccc3408f150b5504be00d8af91c72090c187837700aa04bc7a54099800619746c88f0701320db600d8af900222bf41c0839707322a645408a6704864a82187c01b15f209861d282432571026632e816d000636447838af516021994333809915f609167b9801115fa006c57c800315ea26ec371824504c22a0454c832d22f6211c1208497040e00cc68d821d01562b52130c01115fa006c57c800315ea26ec1228e0915010916371820d0eae32643838cc91e221f249df866c8133197400d8af9000602641308f068133197400d8af900060984580824501322a645578e09000909864518dc4848b0cb400d87870cba000c57a8b0101a6199c557842d034345ec2a6416d80062bd400885f315f9026600d8af900062bd4782865d00222bf40698a991c12026479f8a8114ce0e5c42682db043a2bdc07381211a7a34dc352861c81a7101400d8af900222bf406984cf099a04f2069c3810bb2039c67282210e8a388c069413d9c520f5c1ea815b0566375a026cafb0dd2091200dc04d15fe04f40b6840500222bf445b81710342197442683d707aa2bdc14787490dc209143e08e29110201fc0bf879f00361f6c1d485d8848b2c040018af50cca2bec3ee88890a5e1e645168bed05f211b4286892109cd068609e804d15fe05b40b88b01116e10140088afd1c562bec3e0884d1c52220457b83d707aa05fc3a4807f00361e7c3ed8d0518263a145de413d8006013457f816d048a2b94202813d07ae0f540d08e291a0a01fc89741a180062bd4580947b15f504f60268aff02da10141eb818d00222bf4001804d15fe05b41228b011e0e22dc57284050e3a26ec0d0845d08b60ca41bc884d150247548638af7041a12cc25a86e1027a047a122c8b7080a46144498e851c4905b61228af702da12340018af500222bf42fe86e10e922abc4dd8b95041e081c02588db11ba114c21f85ac80971d243708b95041a1234130804b073227b4663835884c31d243708b95040e083c650848d0bfa13a427285350952158c1c1863d06b216c20b6caaf065e091457b86e102da08b667b884682db004457e800315ea08b457d8ad5048a2bdc3708749155e013457f85b502da2c047db8f1f1df239945cf85990426254445b87c1096e347c03e422d848a2bdc3708aaf065e211c0088afd00062bd41228af70e922abc1978cf7045a05c45804245809a3cd2116c7dd0dd2211c3948e2b1df239945cf878d08dd088e17c869c83d31e7c77388388133000c57a801115fa18045978f3f14cd0136122801115fa000c57a83850c76088c2f9871d087626ec433886b07f608b467b8171009a02640f48a98848b004457e800315ea18ec2f9886710d614e42d992af069605c404cc01115fa0e140018af50be61c7421d804d013108b642385af0dda1bac1c142238c3a21aa0f3c43324ad02de05b82a682e322b48d48ddb01b105b6451880482d72bec28f888681870bf41b640b3955e3b4454c406182ca0184561800315fe02866698c8480db228c5ed4061913e2f6a001c00308822c02003c4270afd000e003838500da0044561869f15fa26ec00180a115c9000e0308af7000e01b40018a9902e22b0c84a8a6701662cea030c01100062a640b88afd00c217842fd8ae5212a299a030c06d1586001c1fa86f5070a00440018a9915fa26ec64288690c8a190c3db8061032e079c81a8f1108a6211c199866d017312ec2d8400795fe127c00188b51e562c04036801115fa05c456189bb000e1094213884d15ee02e45728cf70bc2200487c8225043223f406181170196035c07b82950b82121c69984b3255e2b5457c8637076a4fdc35640cb8bc2466c8a285b10a6e121c0cb829506663e32061c01115fa17840368ac31376299c10e8d3b221e451429b8487032e03bc67140b980062a64036884d15ee00440b88afd212a02e408783770bb2) (ReplayFast.packedGroup 6 0x424c3f387e9046902a63c08eb900a204cc5628d47165e2b04054814f03ee15ec2c486af002e06bc082812d035907de028878103ee141c04e84a51b0e4182099c7811d72014409985931d3222d400b85750ae620d47a08d8f0daa1f046354603a12a19ec11f85e8806b1e0475c88ab00691806403835e8bd304241d583728ba320e441a8321070904be552932d10cd008e011812e81b3008c06c45c58046409a2e1c0230e7d16ae01187188b3b008c3974531804614c2085c02302150b6e01182da8b0f008c2f445858046406a2a5c0230d15011601180448a93008c3cd415d80460572292c0230ee514560118cb88777008c1dd40218046008227fc0231ad11396011932289bf008c9d444bb8046523a25ac0231661127e0118b32890b008c9b5446b80464e1a234c0232735119601192a68147008c051444f8046423a02bc02300ad0f0601183c08883008c545442180462c221f8c023139d0fbe0118acc877f008c59043b580460efa1d4c02315450e1601188c286db008c427435f80462c9a191c02315bd0c5e0118aee861f008c59642fd8046187a151c0230c4509ee0118a7084cb008c589425b80461e12122c28707620152116cf310672086210ec02302ba351c96b415582aa1cea0fbc7811d5507ce3c080510c2635320f7cdd5182a28620d2c7cd0e35061632a87a082e7084c4c3403580a21e0405a85930c26384436e86d50a1206142a586588047212401a802282db2d5c563416b82e634220adc1f7199d03c606a802881c727345fe40d5816a000a05cd111000502ce071800281330804153406da8ca2c12030c0f1157100a60148b28809b0e4c8c1401b8d5209ec7ba819680230fd41c98c8510d2190431f87b30a7e071479884250165000e001806d15fd000e0088afd00362b0c1c9809900c2000c57a8f3101aa2be45cf925b048224647b986e1009a1e1c0ad80b90662081c0f9921d054502e6030801115fa006c561815b1376000c57a8f3101aa2be492d8f730dc237a43a48b9f048205b40b5884706660a9c23280b882d726ec24b416599ce13820adc04d0f0e004457e80d515f23dcc3a4800315ea006c56180611e62496c5cf822511fa05b443189bb02ca222c61c88870e4e05ac0ad87ab15ca13fc816416b8e921b841c983310066081c44e921d20461c1c29c85e682cb004457e80d515f23dcc3a4801b15860e4c788800315ea018433088831e0e004457e80d515f23dcc3a486e100362b0c798925b173e08945d8824104320e4c4dd813d02b6103c44481970e4e0fbc7ba823313e20cb46c5835f01820b0a0adc22100362b0c008800315ea018406a8af924b62e7c7988eb308461eac1bb836f04aa3ada09ec7490dc20e4c90e82c7041e0ccc4428707054e1194609404d80222bf406a8af91ee61d240018af500362b0c0308f3124b62e7c12089190132220c57d8e2b0f9233f4179804c826b08cc0f5800b19b104be12a875107824cac67e40d59ee601844418003025e3c1c572801b15860354211842500222bf457a8f31072626ec6978cf7100243e410c8225019623f406b80dd01ed04be00d806101aa3acc04c8aaf02da218c0088afd1586000c57a89bb025e299c8f88a811f9e2b54066865d109a2bdc10689d114721234353412f8b6a018400d8ac301aa108c212816d00062bd479889bb037a302c120822511fa343c0928fb301f90496687843f01fa0fc48f640d580062bd40308099155e2fdc4458ae50cba035454c80cd14ce006c561800315ea004406c40cd82123d2c2ec84cd1e7a0ddc7008135019a056c77540d9822e343c07382da81ab0044030800315ea006c561888b0cba2fdc5728d8b01ce0b6c030801115fa006c561839300062bd419691fd03662fdc4448bf9081e3cc44dd8117017b0b0c00483e28133006c191406997f20cd405e800905850186580806900c22be2034c06d15fe2c0404c878700362b0c001825b155e03541968a99113e461403481ef11250356374889f00d208b2050c59b0b7d026657d806d15fe3334580408988a6211a03fc333052901b6431800300360284561401b80362be403f806d24ee2c02036c06d15fe026457d801100062bf41c2801b15f201fc00a8aaf1106022419c81b31e0e2a647048a8122ce2bdc3b0878318d2043c70081608113000c57a801100da2bfc57e838500362be40b680991cde26ec57d80732022019c4b081fb125e071c5d881c508760c5c059818d0112199c733826911162a64357819b1c12160454091670eb63cdc57b84df0ec2170c3c18ae48167034c33282408133000c0368cd300362be40368aff002a2abc3f6886710d61ea41ef868280ff01fc04c8b0080ff01b457f84210006220c349806d00fe063432e8aff15ea26ec0598afb01a705a444340b38166006c57c876100fe06a43df94830fda458c3cf811502f6416c38d40b380fe063404e865d0022000c0368aff070a006c57c843b15ea2bf44dd8af70166005455780d32502083457d809916021a4c2a2888b1e3a43ec737888703f61f6c4978941062e10dc13289b904420f7c942813c81a7006c57c8a8101a6059458040d380da2bfc0018015155e2bdc03f818d013a197400d8af915ea26ec44185450d2643ec7378887032e1f6c0b583290ed61f148cc924d027902ce57b807f03561974008800300da)) (q (ReplayFast.packedGroup 6 0x10142b2832307a200b422044bd8dea14540a480610a6200a41df87af0f5a1b8c21087a9097a15b22f8c575046a0c322baca2504960f041b7456d87de0fc44448bf90ada1f6c3f281b5032e126490b456d9e62147c44444bd880a12f42b2832307a23d7c22045659fd21ab426cc15f07ad12f666e86510c9e01ec1938405116e07f41069305088208d41e885091d2a2da4356446381ba0e447c68d590066065c38084530b610fa611a87f91c7d0f4645b84050a12496444087f7115d0f16210815d0be24174191430d884209ec14dc2db032b039c68741498dea0efc29880290a2a1ebc3d686e308420cbc0ca865d0b3a199c332830d078a0efc1f8814907920f441f4861082930f0c1df83f105360a7412081c502ce037c1f48485028e052431881f70b0e193c231807b0a4e425c2b2937b09320d3a1e2c42d078a0ea2186c59d00520efc30a85c5061a48ac21683a909b23eda1e8c3d10f32051c28581f6875f0a8c2e7430d9b420fba0cac3bf0dea1454298832f097a15b401487af0f5a10841f8830d0d0a1f8c3f28575062e0c3c2cb93bf1a5a07141d78241032a0f422bac7db0dc61ea41e286f50aea1424220820d1fd20c8c29287590e0d1a162b680290d0e223c1e2c41d07de13642208f3f04f600b419187690f0619e408782da861b15b40148685078a0c34343cffd062d0c3620e83ef09b211041068f3f061a09ea342c78b111e00a22bac42107de3f4c784827b09ba11020b7cfcf02de0c8a2b6c0290f5e1eb43d483a9085a15b43c5888e8adb0ea421683f11c06223c3ed87e30fca142422085ab041a40140e282411f320f42284c8b7077912f61df85310052185425e8eb1075112f637a8515077e1b8c29880290b8a185425e8f1f07e21ebc3d68597062e15b422981970aea14242204575841a40122b6c50908821d3483a4509911e13661d28329116e2cf422f807723e20dc408781da897b00a41e188748377039c08488b1062d06d60dd81b50df1126624f844f1e2e11021e6c3df0799112637487df176d106e07982a683a74fe41fb85aa816b0e64300801514e502a6124836e80cb18fc00b40358042127c1cc8a61006a2b043369094806b008424f8f0d016a2b241cc8a6106f216d42248abf0f02014420d86130b2635342ba84bd1dca02a46c7803515a2298420d856d0aea164c30980510f0214242da862303a6165c03d806509321d2456341d383a6193436b406594c2184c0328a2d0b822b2c073898b03a638da224c021093e113c1cc80b515923c3453080650bd61d3c34f80d515a21364420816305f61124341c66b0d9e37fa26cc5eb0e9e324490391df033a2ecc2244065894a477420d84d91581017e02f80648c0f0cb430342e98cc20ba201fc4af007d19fe27e8eca830b122c0c2438b97ca0e2a319c0750f8d000e31980028c6318c4001467da7e2000a28ec51d0005194632880028c5318a4001415382a6000a313c627000505660ac800282bf057c00145178a2e000a327c64f000519e634480028ceb19e400146738cea000a336c6730005193632680028c97192c00146498c92000a290c5210005144e28980028a47148c001451b8a36000a032c53700c90a5e1978296856330f415841b3870206ca01fc5eb007d135604f8de0896b12d426a465982ba432201ec03d06bd0ece0c58f0087434f941df421d843a0c3a1c1c3a10765009e01383828cab0e4c38540ef977e03ba137c78104dd0e2e5c0838a81ff1dc407f402b805619b22f7c02b0bdd12563b18494805f22e40174101915a0402329c77b280909c63b182708c831e0475c431980f20c6231fc605200d18d681783f089df136c27745558aaa00a2022c0d5008918be61d84208c5b24e418b462393220fba30fc6d300c118064ae80608b3f29041af40bb81760c8a2b9d3ad04c915be9ac802889fb509c01444d79dee00a21b9c4751c5d00060008440826731041f840b586f2127c7058f0c814f1ab478b4021893e3c341c980211592090c1cc8a6101273c5c6cc86ac80430e4c053802102662b02010c02107262b140498abf0e9e421405a80030fce13f2099c393073229840998f0c816b00841c98ac501262afc3a78399093e0d5c2578dff2216000c420859f016a0beca1386cf0829029e1c980930e3a0e645308f0d093e2664053857323e2135a053c0210726029c5679185284e38ac56587c11ac5029e0108393158a024c55f85fd0732005455480d5284e029c715863715862b2c2b789e480430e4c5628093157e17f43a7871d0732298424f83790cba053c08485d9094a266430f80210c0221ac1a485af06e621046de402181261c7432e8393029e127c1cc8a6102123c342ec8999094a2afc3a79185284e28b456580030f8200843168b3f0c9e0c944398eee8c3f18dc0eec62d000505e631780028267127c30f85e881271c7404980210005024e786849f07260e645308d470c46024c786849f0b120e4c1cc8a611a8e2b04028814f165e0de404e8597158a417c252850308fa37ac2d88637019e0cfc001813b108e07740bc86e925de2b2a049c6351e1a127c11f8133012518d61c9839914c20de424f8f0d06e6351c311cb2f01ce053c6968ac08c3f3c3424f823f0212141e2ec82358d0a000a0fbc635000504ce24f839307322984082837906e104b63a784af2106) (ReplayFast.packedGroup 6 0x19d400b83210d7620fc35a80b108f106e62c585771069069e6f3846a8333162c4b940b1800a230406887a919ba145405884d907ae0f540ac819900f60c9c15281b9002e15dc0a4419981620f5426c88c10b22069c00b86730a260772058c0d5118249342c8819907ba057c0fc80b10cda0c240ee86990a26005a0fcc59111820dc41bb844b089a1a640fc86da82af23040ab469986420c2c41d4309a49a1644460836f06ee113487785c90db507e62c88c171076359c3b0880c833349342c884011182069c15c819903f20dbc1bb844d022606ac36d41a786420c2441d419988020ae433d81f90db611341b741498ae20772068c0d1000a069c34c88c10f520664324864d249a01ec19386a70eee0522353c8c1076b4e2c41f41998752035401480d1000a069c34c884d06be036c1df87a9076a06642fa827a8d47057c33a8630833323040eb85470332005c33a84d90db61644926419980720c8c0eb88c1064206642c890ef182e4f6c30487470c2a39dc18b45478b1619cc36d43b581aa00a41d486a3086a10cc0688005034e1a64426835f11820efc1f887a907be0ff439882190aa60ed40eb8d6d09b2005a1dac8c10d4e005c2a381cf076a116a353c0d5064211641da8a2508f51a8e0688699109a0d7c06a802901b61a8a1bfc3a90b560dfc1fb827a8d470354444802884571bbc115469981a2069c00287a90a2a192c66e40d1877e0ea400287a907de127c19686990a2a09942c2864b0f5a1ebc45a888107be3e3419683f1032e03440444699893e0354272802924760fbc1f8853e8d2f35b400b469388660862345c5931b3d036e00288c101b60efc1f887a90fb617143b08967106e20d40c683270b22147c03d81670e61151e3bb88c10652073c60b8198834f069c240448586fe09ea240c35f08f30054030441988f240320bec66d03ba18c40be8d651812176423c8999099e149a0d3c1a7000a230408587a90832161432588810f4610344238597062e19b410581dd0c62145c2898d651eda077c3fc84d28833218c91d422b8de2009a0d3c061034e086e00a835e834f01841f783e1093e0ea408583bf10c648f43d687af034e0d3a068c20701a1069e03083e108320fc406f81971202120481e848482df3e94318414988ba11640eb83b4800b03c4115814904ca1d841df816f034e0014030821b1892091416a815f0cf212e60fb86310a8221c216ac01710b20b8416a43e98cba19e411a86a90d5a15ec2e8424598ce0fa4634421b862e16742cb88470f12221a002c1a7000906a6328807a81c3074407041a78292099411584b908420efc1f88547034e0c5c91e8e0902d60ea20d3ca250eca31240218017075210b4030821b047a05845ae84cd034e06a42ec421b8eca2e8c3a084cd043608540b0421b8652091410d4547944a151c2ce888a8a8f0ca413287a90eca312400b88890fb620e45d591990e7a165411e85470cfa132611a8630897308ac0a482650eca0fbc2648f17075212e439e44c991061f6c35684c90d0f139444444c987de10841218d9906ee065413d422b829208ac343842088f71ddc5f38c25106d08ae0a48265109a05bc11583bf0c2a14bc345842106be1a4c1d483a506e234742ff810f021a08d45ae80170a3a056426481dd1a5211ea349c7b10f660fc461081c524562e7c733843304811a2e0a48265084221341af84698c7611a2115c149084208ac343d23d09bf137c8e0422b800a11041df86150b8a05bc1158de51c560d5c21d84210cce1994343869d24551a1e2cd83f1084219942cc866703122dcc343875319f91a1e5fe85990b360fc4237894d25be0a9a297d333062d08ae1d4814902de08ac21984350c2a0efc21083f1247a18ec7368731173e0862115c4410c2a0ea411585ab06c508b6294822d0a5d15b62be922a87a31944343416f829205bc91e42d581660f72116c28f24920f520b7c16f03770fbc7ee842082ff2fd4116416f82fe05bc21083a701aa00a40dd837082ff0cb41d4416f82de0d7c13d8845103e10820b7cb9102931ea437a8515029201841e8816f116e101466e832d07522f8c0bf83d50a620e9c70f845d05aa1a1a298c3d506de4c2c22c8e4112a905be1e883bf0a6200a43d787ad084205bc915856d0c291a2644487e50d091a1e327807a8d0b3cc45fc824088db176c7a5830e88c7026c0ad83d482df00a41df84e508da0fbc2138425108a10841f8833106661a1418791f10882118c10683f10b0e0904243843f02de40dc30a4685884e10942318219277e065a236c3ef084e1094422842107e209ec644843f0482118e3f1919287a31bd428a814900c20efc29880290f5e1eb41f887a907a218542e2846d0b2e0c5c342862707de1394343827b02ba118a343c10923e20ddc22082210e9a3862313c8b7080a33748d283d70ca2193c4ca815f0c4e01ec98292fb064e005c059845908ba13240ed81290bb11a161df853100520f4491586148c2322dc194848317cd11b61e883bf1bca1852005c24112421b8c5c48cd9001611b45168bfd0e9a1eaa2b2cfcf01ba09ea1e8c3bf0dc60f4425ed1f3062d0f4637a85150292018429887a9097a159482e85f109ca101466e91a507a20f5c328864f132a0c1c0af807b260a4bec35692988be3033408493d7046915963d4827b0aca0fbc2f884e48acb))) (q (q (ReplayFast.packedGroup 6 0x28b45fe879905e607ac1f2841d04660e6c12e844282931ec43d986e907e215b469f8da11112221c045855b02731cc426080e381c61e6206dc0d5005201e406d865d01e30efc715861481b701e41df8005008602b442683ef01b622ac1f8861506be1ecc3d88317005215b4800802881b701e43d480050086036c056813900c203c41f785c51b4104e618b861501aa00a42e28139077e18c40ac81dd064612bc08a8d6f0e8e1d4c38d8441042e085403d8517025504e62c98775094e1b6c36a883f2116184c182944b02f2005a095c0b30c61034684a838924e61b62056c0db0086034400287a90a2a22d444080ad0ce6162c04e88b50db61b54939812b02720dc2056c0790f5200140218515116a036c44080ad1e5620340a48593107620d416f87810655052603c80d1000a145479580ad101a005c01485c50f52036c45a83bf04ca220430a804307de0c8c3a5815b0292068c2c88835050209dc1b741a385be0f7c924807b034e077c0e4818704f609cc13a911e82931ea4002804300f2145406d88b51102099430a83230e96034479580ad101a00a42e283bf07be1ba41f7883b0b2249240d3827b098a06aa056c07901a2001428a8f2b005217143d480db116a2204132861500860efc094815b063e08fc3d48129064622d4056809b11020f7c1f781a303be4924204859104f205241b7865d075627d488085c9062d077e37481a704f617a40d5cbe1062d069e5e0806083470c8c45a83df107e16449248061065e127418b91f10345056e45a826507de110412d814324923c240304129916a164c0ad84b110760c2c094415b863e0c0c094c593116a0ddc1b783c10252394a056c74d0e961104191831f096101e63d4800501a2010c05685150ec201e40d3835f0356026c0ad81b187aa11e20d3c6ad1e2e38fc00b858b1c8a20e203cc0ad0a2a1d8402180d10f521c6c0ef80b1036201e40d341df815a1ea428a87610e3602745b6835f08f206ac06d8e8503b906ae05685150ec2036c02180d1000a1ea40d5871b0822216c0d8809b03be07e4689815f16b907e623a83730e72126c1bb84ed0edd077e3b08f17073e34d41b9883883631d84356839f1c7e06c487941ab815a145406882e303561ab478b8a0d208d06ae02180ad05c6026c0ad841122ee105a0d3c7610d5a3c5c1cf8e3f03624d3c265926682eb005c3568fae815b036c3d48005116a220402180d1015a165c18b866d0c624254a2586db0b2249240be40ad81b61ea400288b5110202b42038061109a161478f40ad8f52036c00288b50086220406883df10c60fbc05685912492018419781a70882113c0ba41a79c160cbc1d581a3a18a09ea0bacd57247902b63d480db000a22d40688175107620fc3568735185202b436d41758f52001402188b501b6220409380d102ea0c7c00b81a3035633020d1c6db034633020bac7a9000a010c45a80db110203441df84411a560cac3b087691036026c125826506461eb43d7814902ea4a547d7417590c61a7c1f883170bbe1264693880902ea172a0a4c6db0daa49cc09c8374824f027c2c587f7107620d416f876b0655036e06d835f0c6e010c080cc8507dd036e325800481631d843c1404381b6001446080d10086040405886db0b22162c22e845b064e0c841d3807b002e152c0878153035902c602187a9000a04040eb80b100c22304440821a820300143258043000a23043d4851502021d844b381cf02961172080c5150086001446080d10f5204041918149024e052c1da4127824e052e193818a824f1ddc22083231d8e427c13d80490a92230406e839508ba06bc0934149877e18543748317034e05243bb844103be1f6c0a541df918243940c5c6490315069e46085910d961174193818b8c9a01ea0a4c615062e0efc37488c1107e20d419487db02961102080c515000a23043d485930eea129c41f83210202035440641018f5219341524043800a010c8a6835f0202100423c4101831607e2021c0d1034e036c00288c10f52052422681010baa1e0c0e7810f00861b6c7008c690b2207fc8764101889a069c06d8005118203443d4810103be42541d2832907bb046c02a847717cd077e22680d1034e001446087a903be20d441b858b0642112c184c013002d077e00280d1034e110408083df2116077c190830b0d760c241ee827a83bf069c06d80d1000a1ea400b8f3f0162077a226c149034e0f7c00280d10eee1dd42208ec7213e09ec05883dda1e201820efc8c10b1625cc36d844d08a20dc498d8d6502f315c40bc414981a2069c06d800511821ea428a8bc5041616440e781d7089a114436a81df107e1814356825b00aa17fc8fa8283029232aa152c8c11d420c9c0fcc64900f506e60a58322834f036c0688005077e1ea40dc85850dd21b8c37786f10c2a07e431b923d0ec20c5c3d487b30f62259c0d380271a3107e63b088c112ce073c6f3854a83730c5c2cb80db000a3c7c030924d0372192405841b98b2223040eb86490db5036e00280d10f52036c28a81f907be101403081b90ce6005c6f390e904f60de464141f9918222044de86b921d506e619086bb04f6037446083df080a2f1403085910d324e4c9ba40db909a0354002835f03721dd43b086150eee1104336802901b60c8c1df86e902960c5a0dcc0d10f52001446081b906be) (ReplayFast.packedGroup 6 0xa1a0efc3930069074e03d924905520f520e8cb0d083a2ac20e5c28905c905ee28e817a837f2b441ce8a8e8363107c1aa416b8c2a05ac42681ab864609943a5878700f21ba40e9416b8c2a1e1c03c802f08822134463826482c30ee4443411384920dbc1bb83a70225041e3cb87930fc6143207fc283050a1e0402a40c38a361e9203bc49f0b5607d40df80c30652041c18b80d50ade07fc21080771e6603fc3c082670d36185411c825328f6170a03bc0c3020e07fc2ce80d50ade16ac24f8329037e07d403b80ff0f02099c34d8239110e094c2e240bb83960a7a03bc0d50ade030c03b87db020e07fc2ce888680ef030c08381ff0b3a03542b781bf017616ac24f80770b8603c4284816b06bd01de0ff80d50186127c02e835f020e1674210856f062e0fc40df81f5022e02ec21d85ab00ee1ddc2b985451bf643ec10f8bf6820f03542d5849f03ea0fdc061849f0b5607d40df81b102c206ac30a805d06be15bc1f880bb0842041c03b87770ae62e7c2a28e6f03ce399c12090fb03890726291879e80ef0ca403b8838820f01741af8d05002a072c08380610cf20a9203bc3291dce072403b83291c6e341440e85b883933b9c777881d0f3d06ae194876b07ee3de43e28f290efd05860fa85ab093e07240d581d102c21ab43fc8107046a0a920b0c5ab039206ac3b59199104622846d4816083a3072c14041ab893e16ac0fa81bf0392030c03081df077a06ac0e841df916e086a0e8c49f0b560a7c0fa41c9818606c40e48061002a030c24f835f0b86185437480430646213491e85251c990726061849f0b560ca41bc81c906be22dc20284588393030c24f804319460dfc21041b18b56127c19480c3037e07d41bc80ff0f0207e4133807d03be1a6c65a8839129e08e445b81c90b1e0d7c00e91f503610076329807b03a200720efc1cb03bd0c2615693ab0c521ada182c63d0c720ffc1018936860738c43958729046219c2171d3fb002e0b7e33a81dc8347148431981a2854b057c0d6428d80de122c3cf85210a46146c00b924d00610a063b584aa84ef09dc3cf40ff81fe02740e442798f3e262413bc51b00f506160af8d05030909d60fc807c84e722e4325888084bb20046fc82408497221c69286a8837f02ec1c081ff0842127c2d581f5025e06fa10fc433086a0da20b5c42107e205ac18b41ff893e16ac1fb81f4825f0ca460288b7025d07d605d93f90909074e2928702828b309c0e8840307d50076306805103a6077c0a28017003a061c47b41df820e074e3068e26837f1ea4651835e834f14840ee412f881a0f4a061c381017744e42d580c30eee127c19481a7134e06fc55281d30d3e04bc05d87db107207d454f81df114216540c687c502d2170a0fac1d30d3e069c09785ab01861ddc24f832901761f6c41c8ee70fba1e7c2e141df825e16ac0618777093e0ca405d87db03bd02ee0e981bf0b56127c1bc80bb03e9077e41c8567071502ee44483a927f2127c0e581a70176074c2fe81bf154a0e6421d81df002e0bac00a8e6f0ece199c44341df83a616ac061877703be2a7c6248d090c59077e09781a701760ea40e985fd037e2a941cc849f08761d3c00a8e6f110e067c3b382f919fa170c3f881de83eb0ca422b83df0d3e2a94996886a825f074c0df87a90d3e04ba0e9c3a9037e2a942d580c3093e0ca49fc8379153640e40ab924d03a506fe42680c28347062c290817b8ce60772061d13903ea127c1d493f906f2068c2d5832903fe232c55281cb03a205ec68280c3043d05ee2b983a927f20de40d1849f0b560ca40ff88cb154a05ec0d380bb07521d543d48e1710d2170c1a391f881870ea49fc83790346127c2d5832920722a6c0ff88cb154a15cc2a289a721f639bc0cb88f9002a10ec3ed8d051112221c2e18efd033e030c21b417b8ae60ea40d380bb27f20de40d1849f0b560ca481c8a9b03fe232c5528015152217f41cc8e6f087615144d390fb038a242c0df8fc7032e23e40bd86af11160ce42bd84371072066c3b58a9f1c5637fc2e1862d07aa0ab4159807b046a085628d81dc82f7269c1d4865d0cce0774348817b153d07fe2b983a9034e02ec9fc83790346127c2d5832920722a6c2fe89a70c6e07d40d781cb1f8e1aac35886670af6316455290fb10ce39bc10f87a90d2234146228a9e83eb0de40d1849f0b560ca422b41a3875215cc2d581a30ed6195424f81ff080a2a4489c83a9034e02ec54f89a7173e399477c821911b6012a0d1c573034e02ec1d4875527f2127c2d58379065207fc0d18bc5081615ec2c88cfb1536011c2fe81f483ff2a941ef849f19d6170c00a886b10d22a4431b87a9249a146c9ad800283eb1234274401d8a0200720efc5210f3d069e1d493f9034e16ac0ef8379093e07d43e787a9025d07d632981f90f020ca42508839116e163c552907100f6074422b84031e4d077e24f85ab07524fe41bc878104ce0144194828d03ea47d44ca81de83f3099c3c0832906161a6c3fb80fe83bf316455283d503a7005454841c98f020ca404f858910061a6a0d5c1cb0d59069e1d481d3093d068e45b832922b21f546028bc507a505e61cb8000829312cc13540db8c960772056d461061101e600280db0cda01e4455889480f301e401485c5008602b442683bf06be18540a483ee82b7022c374855f0ab6)) (q (ReplayFast.packedGroup 6 0x1c0c2df868f0bba0ccc31b89df069d00b609487c1010622d401685db00be188c01ac64b0cda0344440402d810604a442688b5005a0e0402f89af158e2b2455480350e921b84197811f1e223c7c107820d1f1e165c229819714f6192c5608f750c0619b4a2091d080bf04a41c0805e828f0cbc1f090db19a1017e3e088b5001e10747ac8da10cba1f6c7d68146805b020c094884d0f821e1c45a88630fda0dfc45987a103023c3414787470ed2003c0ba89af158e29ec55f8f8f041a3dbc0168f9d1f9a332402f85e682eb04a43e088b5083a3d6432e81478c9618c44408147079904a64268175164a2b440418b170dc60b142ed85e10bee2bcc5718129157a13f46a183e10b42211a162c175162e0b1458f8b2505fe2af43a486e313ae13f46a188471e220c1e67987c91f1e114c0cb42ff82ea2c5c1628b1f0e922c943718cf30f9213f458b8ad113ae020c34f886305022b8c44d8b95040e158c2e58f8d01be30aa162c175162e2b440418d9b151e049c7848abc824f049c0414175909a05d212dc109004504a61c488b50b2618fc00b825b0dbe04a4602887d1c35096e4de887f223907d63e4819683b31ea460287050e06059c279417582ea31fc04188b50c96076433682390c62510484a850b13320154a2585d90a8e1b6c08780170b22149c00f82df02fa22043d48c7d104a20ac0fa8a0904b60b1456542df8c9622d40d58b5e83b305d463f81d905be2aa499b8ac085bf07640ba825b8c9621d432e8631001e051c20e8d3883b3192c0ba8083116a06ac06d888124920a040a181d915962b1c5648ac1157e1f743a48e7683b30f7c0ec414384b6050a140c64b116a06ac44092490b22036c1ba86730252005a0ecc5910502077c2c881d885031e042588375106a0c7c339880c83b331fc04081d9084e109416f865d0742221c7158aeb138e0a048f942df8c62077428993ee85031f8c44287dd0c420894575906b00fd076644582ff088905d60ba808283a7406455b4175824e22d4325838b03a619b411c90950c621064a2585d90a8e043c0ba41d3824e2d6c45a81270c960e2c0e98f0d0e3a1a7c007841d07c20cbc0ec8da117f20bb422282f104d21b9c638817283b307641a08ab283b307643718db5151107668ab8a7f20f247ca0e9c64b0ed6090c78b87410d5a106416f4127916a192c06d86ad1e2e06ac4409249024e469c2c8814328ee05d439b932908ca145c2a841ab980a21f4085c15907ad020e04184e502160fbc1c0806107c201841d4832d02df1f041e4816f051e19d4268410b909a020c1df858503a606ac08581d88357020c0d5861483b30aac18b41ab81060ea401482651b6611041bb81aa83a7020c2c281d302160a0418b410b821647ca0e9c083075207640e9831683b30cb42c291f28107020c15581d90f82020c45a87ed06fe458c3d08fc9051e213412887470ed60c1c3a284a5001e01dc1cb8ac7157e29ec246820d193243e4404911b1efe3dbc6e48535004d0e5e0078dd517990e4e3ed84a70c4107660ec8083050322d4325866d047218c41c5841905010e2e6f6878e83b3020c0ec82ab916a192c33682390c6251044cc828186d2176430488a883b3020c0e9c8b50c9619b406d863109f2056405981d30b221b5436d860903b1020e426808300ee1a7c140838b1f9237541c98ad1162e3f445798aa7163e47f46c585550dc217845bc82aa872737547e4888b0cba05be3e088b50c9622040b7800e8717020c1c0c7c1116a192c0018b5e8503020c3c3871d06fe3f240528ad1008a2c5c8508abc814b375403b85a917f202945608281152502966ea8077014a05cc178917b08860f84548437f8fda1f0445a806f131226f444092490b2225c409bc76b026d020e426808304932c5c5798aa7131a2c92041c2490c96020c2c988b506ea19747b343778f02164c45a864b01b60dd43398017063e306441e924918490dd636a86db28a218c2124c0830ed2164c45a864b07b2318400b867527ee1b6ca25863081b7192c35140838d3e0dd406d808315c62bcc5538b25163e27d4277844923464a44305408380ee036c1ba8f6704922224041911905070f84209424998fe5294a458423110a52246d68be1152d036e040869f10c6036c4eb8ae3162e226c7e88b2524021d543e48cf30491036e1ba80db1f923b5c32e864b0506003a06dc37501b6044404194a508462a5454e8a77091a4eca041c07706ea222444587db0cba22d4325863102b2301444083df2492110c2c8808286eb2b2c56389c51581036e04080db294a108c54a8a9d152e25e47c88755091a1b8c383834523e5036e3b5888911161f6c32e815501b50dce30284c706d10dbe1f78391089e09ec30184408447067c11143698cda173a1aac44718461112155cabd0052178456889d71f922a9c8cb82ab038a242c63d8cac868f2c7c3708af31a8647ca195c59711121634691822285cb14e429d8d2083db07b411942a99a863d82152c3e1068102de2fb859720d634b47c8856b016d0a7e2cb8058850b005c0af86308507150c31840a585060e1c05242838b9a2a5a052c0a50cd603d469742778f9609da140c7b51cd205ce0b987ea84a745ac3734249a806172a11cc66d01b5087e23f807f866201fa10dd033158107fe26e827a83a3074456240038a36061400141f5847e) (q (ReplayFast.packedGroup 6 0x2acc3ed87e3040a090447f81270b6a03e42f88a6a824f008410288ff048217cc4e8835713862ba409384b51162045c25284150b8e00246648a8504120f8a065c00b015a032c7ac8129012300b40da8091046904a6005871d02522bb444383391e6220040b9412981b617cc4e8888706723cc43ed87e30a3e081412088ff024e1b8c1ab8117025206043ab8f1714fd04a645891f3017e03da093c0db06ae049c07c8a64824f22c482f80e7094a0dc42e383c081971e742f989d1019616d43718c39110e0ce479889a70fc6081412088ff01f2297482e8a9506b2346c6768f9081f304946ae40cb8f3a17cc4e880db0dc6221c19c8c391e62086c3f189791162017e4238f15017e017c20a8ca1037a158435740ad8016221c016800b13022c0c58386e30fb61f8c3f280ad1116074420e81b5017b17c42ba8234815b00b4597901515ce0d5c42385cd1a5a417c07380bf094a0dc420a85c7022e0f02005c0ad0cca199c05e8c7f019626bc5658ac715921f743a4872917da4d7c17c84e701a21a7400583c7053a125c42340d18a320d6a065c0bd18fe034405686670cca197401680210be603e40658b1123b62c3c92d808d0426089448f895911be04848ea84ef0ea247c40278a6b02da3622090c3570e522fb4252813504b61762065c02d015a02f401086650cce034407c8c7f019604844e5813d163104866d08357111210940468213123e24a44ac8121024e4b0a090c425044a17cc4e3943302de08b40908a488197008407c8c7f0cce19943b6888502521f743f2851f01961a2207cc0f916222c3c66b8a9c81f318d463f80f91112522c09ec749027903e631a80f902532c643a48142824f04d400589f905e5032e49585f3019647542f687571a8e52141aa40f9910a17cc33386650cc21f743f2851f153e0904495838701961d5c1aa81bd029d02f606880ad0cce1994330865d005a02f44d78acb158e1b8c01080f91112049c54980cd036a18ac1e58599092e248477141278dc610cc19682050426090442388ff12b2166424b8cd9040e00cc0f589e91fbe0d9a07cc021158e2b2c37189af0cce1994330865d110a1f94102824111fe03e454980cd036a18ac9c1832f092e137410390fe81f332f46d780e7024e03e205ec0d1015a1974016817d1622008405e8da111122acc21180cd153902f633386650cc2197444287e501b229ac05e812909ba52c205ec5f302de270c54e867723fa02f20bec0d1015a199c332865d005a05f46d081b502fe5294444417f91121094211821902fd06d606681b509ba3f3c0e941b585b6039c32c40cd819a0b6c2ba810f0d5a005c7f484cf075d05fe01085f30c6a05bc0bf905d152a1d540c0ccf303e905fe8de80e705b505f638e80d1015a199c332865d005a2214010817d02e60bc40d980d905da2a8453780cd156d05f62f988850fb6199c33286610cba1f9428f868902fa05fc0c084dd1f9e3edc0e941818dc6408416d80cb021e1d1c3c1417f8dc617cc06690211fd23c5c08880ca82fb24ac37185f30c6a032c3aa875706aa06f40a78a9520ba29720a7cdaf065a0b0a09fcf2f00d2039c093c11705b5034605686670cca1984016814f15da2ba47cd80d125e21f743a48bd70e522fb4915925b1b42139c046800b1232248448f82f313f204d2068c661136e2ba4016814f165e199c332802102de03446d08889285210941128219045a065c090c04d0f5e211403f80df890e00d2068c14f004219844db8b2f0cce19943ed87e5110a147c1028241125623fc06587550eae16ec81883550d4a3ecc07c8d8b1e2e04fa065c95b19e6231421f8197024e06d42c08445091a38ea056c02d158a2c1c58180cb0b6a02b458287492456109c212857f0abe28b2056c0cb005a2c0c5838ac5004202b455881d105063682056c0210b6a2b1432e80df1112109c21284230afe2a6c2a985590abe03340568dc901a20f0206fc5b50cba1f8c3f2857f0326067476180cd14d205745bf8120819700b4583802d15ce2c0c371882f005a2b9c3358669202a2c0c3718ac5137e218c0be802123e60cc44448425045a0814112821912c601fc065848701be191c9bc417d805a2b9c3358669202a2cbc3718ac5137e1f9428f8885044a242401091f30662032c8cb80dd06860d820bac64f042905be5c293be827b1b842f987291e22222492d84e7092e04f49df8f150981050e3f487e70cce2214788840f058e0f8a099c9af1cca4e0c1978f8f1e2213741f1820f21fd04a6066829b14d5049e0da82d881b704cc4db40d19c722b5a041c5f31589017e33087af02fe065a016c02d07de00a402f808300c20f84197841d02dd020e1c0805f805a00a402f806101060efc30a86e90b8a01e40688e7904710346197852f0c29020e02f802d00c2192c1f78083116a0e2c426826501a219b431890951e1205f4a25844111023ef478b40d1805a21342c29337062d017e01680290c96020c02f85c50c2a218c91e884d116a0a040d582df01b60c8c4408591028635f418b866d23e249cc36d405f909a049a01ac847204a1c22016c083116a04a43e0802d00be176c2f0803515e5017e094802d109a2c5c2aa84fd15a2275c3e08787010622d443180d1157a350c1f08f8f1e1250540268a8f1b36180c58f8af300be0b942f340d1870204a202fc6e10e0a) (ReplayFast.packedGroup 6 0x1674333804d0106021403083bb07c20f242218da105ee0afc35082d6810b1f040c292491f7200da041c0050f8200b43f680bd22c61e843cf80611dce3edc3b58a251b5220e419282b6809b19740ba401b800a00b400d8003009a26bc5688ac5158e2aa402f8ac91cca3be4010832f01bd0136002801b00061e1c01688630106275c5868b17010a2af42aa805f163e00849b08d43009a3e341f0834f282a035c2df85e71e2a3f441ac8d4715c5020e0028083000610740074083800a000c3c38091014a020c00740a5800a006c001802d004202941528ab4814b000c02f800e812300b400280031562222c6d080210505020e44586650cce496c0468929028d017e4598fb680071f040c280af0c9e000a01bc175035218c200dc005005a006c96b830f010a16d48b1805f01060e1c21180370c3e0cd42f98b0503ce094a01bc02d0036017c0428423006d017e2f98a9a806f0014016801b0196021200dc005005a00dc5688b0d162e2a9c02f8b1f0dc20e1c2aa89d70f0e218c196816f243a36bc7888847012216fc24b84530bce14d40d8801b0abe2e9a048c387065a0d8c1178b7106ca1bec303921d02de1b846d788470b7e125c1ac85e71a0623ec2dd870c80bf00140168045017a4d8201bc0050f0e00b40108635014a02fc7e48dd5006e2b145638a9315522b2437083631e3e39945cf8518806f017c2d48f3117f202443f48241006e24640a340bf814a00b40108635000a02fc5628ac715262b2419680cb086610d406fc6e10e922e7c7888847092e090205fc005014a00b40108635017e3cc4065948b084a108c5cf822504822a740b787490dc23c4424b83e3108e083c2b4807e81971f04444888b0fb619740e4848b0256194413c40bf96062a6c58286e10846496c1648d230dcd02960168021000a1f043c3871d0fda1e8414780bd1f9216a476b80a5017e19742da8ac515262aa4333813e817f375401085a9017e3cc42a68e6905e20bb454840bf979a2ac205ec0050f821fb43cf851b030a02be92483d6806f2a4455989ab070e1b840f3888b0cca199c34282c7044a10fc01b88470a3245ca01bc84504ae00da048ca9f156a0e1c19a8ed10cce068202fcb0315362ac45828387066a1b840f391f304a500d631c80ae801b0904112892117620482005c4231b5e22243f2832d1f8a103c8fe82c30c1e078c4f44005909a002c01483bf005a003430a85c5000a1a1c0ae827d08d900160058029001a171430a8265077e00b421083ef000a21142cc859b0a5e00d405e80911c56199433380dd072200cc2c34005801600a4006861504ca16141df802d000a108402f83ee817b09ec13e81091e96176430684a51af60c8a02fc8471c56199c332805f01231094915405f86620ccc06f8586806b1a1c014400d801600b400683c5061d00360058585077e00b400283ef001a165c18b803500be018405e80cc80bf00a4210841d1f6e3f4c0ff40358052139444584e50b2e0c5c132802908420fbc32e830d20ba149401a82070e1100d61f884970d11003605f800b0b0a0efc016800508420fbc006809104ca211c87c803500be4efc1998525005609ec2b283912289003638e802904ca00b418b83ef0842407461c83f1108e43e401a8f150666121c24684f3005601fc00682bb04d61c144ab8975123e1d74083844f06260a4c346823722da098a05fc00b005a167432e85850122033478f806081232fac1d4405fa0ba137419180c70881002e005802d161a17cc58b8b2515a2275c02f89d10042024458f8749016f06043e486e31e2202da048c00b005a00845688b0d0be6017c4e88b17017e02442f989d113ae21141ac8ae320ba29d40de8d590b763ed41db4091962e2c9437190f9108e0cb404840bf801600b45688b0d0be6017c4e88b251fa22bcc58b86e321f2211c691809186662a9c6cd84d701222a3a02fc00b162e017c58f8749005a2c342f98b250dc62b444eb80211e2205bc3e48181016f114c4238333005616c41a292e280bf19740058b2515a200b402f8d9b037e02dc0669360816f366c54784d7161a17cc58b86e31fa2211c0b790f9066602463e4820d00564b8a02fc65d001600b458685f3162e2c943718ad113ae2a9c1c3805f065a211c0b7835915c6131c82e85d9032a29d202fc2490017002c048805f159638ac564405f8122002ca3e80b70b6a00b4005809118fe3d9c056805f16324cbc3a489cb0be627447ac83571e62058c10282250482008448388ff01f23c440a680fb07c603141078569052902de016800b012231fc7b380ad00be2c6499785f306ae2bb497e85970cbe27d478a806d9e62211c2b080bf0d5e06f420a405f8be627441ab8e2b110e0ce479889c70fc6147c102824111fe017c2da818101f247548f88a6c80bf221c3f18e2b138e3cc419c85f313a22bac036859700bd02b65838e2b160902460658357015a2b1c56586e3005a2b144d7800b1116221c19c87db0fc602dc560809100423edc09984dd04861d549358fe6816f0ce42f985970b1a22c482f88471e2a090434e833d067602dc20a837b0ac2046435740cb815a2b1c0058a9315961b8c0168ac5135e221c19c8e670fc60a7c120821b00420cb442384971e22081c3aa875721fe2afc0558a7a815b00b400580ad01962c44a4e835713863d6444383391e62))))) (q (q (q (ReplayFast.packedGroup 6 0x31fc0318025165e00cc44180770112036c04880bb0e8e1e0498781cb01564efc05b8aec817700142028611015f042c60240ab8e3a220c0e5866128f60e82048c07701b6211480a89790b2e2ba48bd82c901bd02264418dd5001e211c4bc804b242a2d4a03ec033024201f454f805f004a04849788ed1005a2ad203ec07d00bf00143e0864b04e62eec02f840d1a0a09da03ec063004a00cc03b802d1baa003c03e901512f2012c4db8ae91da2199c05e407d805a003c01980051baa018c01281210f820ca445b807d0f02306413a8bc5110218dc0f7842d1f2d01f659788470dc24b9c8a5404ba02a30dc4bc40338066001445b8329074a448401780250c96397400b858b0ce612ea019c07d00c6009459780a11106001404480330096476c1dc92150fba165c04840a19c120012044c02500ea00140078e0918fe4cdc575404b8e3a31fc0128075001e00cc0448ad315ce26dc57486e51a36211c103804b092e2372044c71d0bda31fc6848be115ad00ce00283a5065222dc019407d800a0e9419488b700fa341430c845e80fb02ec3e08005065222dc41d807d1dce44ba03ac005074a415a031c00500ba1614031800504ca0e9403a8e0b0c2901d600283a5004a0c5c02e83bf065222dc3ee8d7d064600ce3c08c190065018e01283a91a460c5a012c84d015e02ac0748005116e0094097806318fe01d40508b0d00522c5c571889b25ae17b48f88b2513ae2a9c19687c9172a33cc10385630c7a02240c040a1815e001445b8025025e01d405080ab00c647c42f692d7000a0ee4074886301da041c3138db6820f00141dc85ed00ee2f0c0b088890cce189c0078dd516a610bc06f8a9e81db2f0c03b8b03160a2c1c56b87331536304c3e48cf31e220cb425480270ac605dc1a740a18156018c0128005116e04bc0a7807584de09d2031c025015e01d400283b1028608d40ba8033978a3162012c0af015603a4002843b10c60574031807518fe04f43d48c0502ce00945928b0d0052275c58b8a75163e0e6406e87490d1e041c90487c9069e168c78f8304804b03a405580af00c601d409e8c0502ce1f5c00283290f0222dc60c8bc509b605741e8814701da003c0128033153a4c0c5a940339baa01dc60281670f5231fc0508635108e166c0ec8749153e00cc53640a1960a205c3a480a0804b31fc0ae8265004a09ea076c3a51cba118411a8e1f0c61009621083f104aa01dc1d48025006603b20a3c00502b2120c2644033865a03742fa835100660b3437f84531366065a09ec00506521e0445b8c19178a01f4440908b138103b612a8421077e00942cd8615000a0fc4076806103b21842076c5990b360cb4216836306ca03b40a886651d61041e19981d880eb00141948781116e30645e287c100fa45646828b691f162f4a031c0ab01d2001445b806300522c5c571889b14ea2c7c2f689ed274e0e6406e86e10b3618dc09e4063815e0a8c0ae80ab000a051c0a78063000a22dc1d28107048e08d42e985cf133207740fb86511ac9018e05585ed00ee2f0c057807516062c3c54e8b1114d619dc98189e90bea47849488b5300c501d605585ed178631fc0578077000a22dc03a82350906375400788471e22047c7c7859b08a6083c2798181032e1c0c58381e10c7245820a7c2650646149402183bf0c2a1d2c7694147815e0a8c0558143046a174c2e78075021e2664682912e82871f0400287f327f63b9c860413d83b2360c44040e982e20012057c0e9000a00bc0558329116e04f41d280af2242192c11c86311332176472e813f1aca066400b413f800a1014298413d81560aaa093c00502d60efa074c0ab055602ee00287c1065222dc1d28e5d2242341400b858b194902ae09e876b000a0ca445b80bb0156131c60c8bc501d21ab441e8fe505dd03a65b48f8b05b5009606e8c890c7218f42d889e9041e13cc01280e9024502ee002813d116e049c097850901761ab2093c00502420ca43b5812705461dac5129063046a133416d88a9097104f63b58a25189219ec094801682670014202845c825300140e7864b0c62082c0a98c04824f0e9426e805518e9048600288b70fda1f041de40658c0a019208cc39921a5018e16680dd000a10ec431830519123ecc7d385b31082166410c8225042624d44bb829512b20ffc0f2852b00c61ef43cb4109873229ba083c005074a10145f18e1f234a1df438885ff057103ee1978f8f01ba467c1f383ce81f34b9c76840cb846a02fa02cc5971cce016205ec1b301bd00b60028405017a394405f82351d0a3894016916504ed02fe0d3828480eb173c2e98999115207da01bc5b51da22d4c216865d027d00b6002840500ea056405c80370a4200b205ec0050ca2193c3e5830900f501961c48064815f001472e867a814b001445c864b047219b41b486d50a7a1062048c1e11f222b72042ce5d002d020e54e8d2315d1017e002867502ea18c43d181530f95013602483830246070c07582b4800b0354002402d9d0a1a52002c84d0009006e0f88a25119d0016002801b07de00b400180611eb200a2016c01b005a108401483ef000a01340018061083a3f4c13d865d0b3a04247a585d90c1a000c0308029083a017c4cc854303ed017e001805f00c1013600d802909ca222c00d83a9065a01dc2728029005a10841f780050cba) (ReplayFast.packedGroup 6 0x23c4434013823e0ba4556400f85ba04ca004c02f0dea003c21d82550026005409e815302e61ba42f98b9f1cca3be49158b53020e0234102822502da1d3c48b88ff11be0024097401382de047c30f89ab156a2adc6c086e902d2034c332813710d648ac07d894b043218743a782f919fe211a007c02f0f7e0ca43bb86f5001e0cbc00a813d0be62e7c7328ef9011a08141128917120e23fc46f803b074a00240f480131a09002612a84db009e002201dc14f02da3cbc5a98dc30075002619785b504aa0d5c137813f233e04646ac83e701fa002410841379cde01cc09b41699cde05a20f7d4a505422b2a0f2cb05160e198c54141e382a6326c07d41db9542198c53b41d99cde2c6454f8169a02201cc0b441d3827a05dc715815283971efc0f44137a022065a07dd22b1c56088c67e406f8fda01bc3cf80fb1dce04da03cc07916a106fe28f8e91043105a60cb8e6702d2221c44486650d2506f65148e5d1bbd000e00183e8816b000c05a41b5800617420d8c003270106ae00193ec807b000c01e41a98006248a0d3c0030cad0686001867e8333000c9c84195800644c20c1c0030305061600182d28303000c2cf417f80061b1a0bec00309fd05de00192f282eb000c98b417380064d2a0b8c00326dd05be001943682db000c9e7416b80064fca0b2c003277101ae001806a82c3000c75741598006274a0a9c003164505460018384829f000c552414780060d7a0a1c003159d04fe0018a72827b000c58e413380062c2a098c003165504be0018ae08253000c57841278006196a090c0031519047e0018aba8223000c240410b8cba07da083c003163a058c1128bb104262564591934b026a33f2063c8c11a0a20d441b858b018d03fe7048a9681f720d4773879e81f32b1454d84230a7d02e60aa80b881db000c5678abb27720cbc1f08da11eb20bb417382f10d4224ac8fe831481bf1fb406f87a0806300c400b40e98566032a06fc5930ed2128a063c321002d030633e81ac817b15741eb40bb9e7e29a2049c26100aa090c04940b78c760cfc34040afa0ba0572055c0031c122a92053c8c103ae3aa426240a58652383c46083a5224203fc11f8cab0cf63382050c6370cda41dc0314089945a33f491582f909c1020e0ac8e17030901f63218489274d01d61cc85f7184236346a889ed108e11fc198833300fe09ac0e383fb056221a2034c5f70b2e363497584af18420e644f680eb08fe09ac07781970a660bea031c66d0c0a164ca2086d70c622304a25405f8b2e211c19983311a46059420a8d9280bb163412c405b80b22b0408e8a9680b3165c62f88010b1a07142db824103662a4a020c7a7008200ce33685d2805f000c1b6402b88061172013c8c106520e9489080a6804b057c00cc6a3000b441c0c54003909a000c02f800504ca161400180bb024e1ab40198061003211041df80791e3e165c18b8fe9018e0c8a002c005000622e400c8033001e02ec0158025150a2a2400089a3004d00ae3a391d502221ab42c9838c804f1b8c78883071e3d0096001802f017600943258005117200ac4e1802704e630140ea804b8a8e1a5a013c0030066003c34f800510c60f7c5e28529065e3dbc7c7834d069e08042e58027076e3efa017c01902f100ae3ab80030066003c0028f111f1e08347b78dd119920f7c01590b704e5009632580050bb6029423580390101000e42680d50006001402e80030052099401283a9065a00642208079077e16146d98615097a45541068759064641744f4827a8007213400c80d50006012c59780d5004a01dc00c80050876218c0178059162e275c5538a8f09ae3f44592832d041a123c78a86e300b50166012804b165e006406a802f0c6a01645748b11153a12d497385971a5a179404181b308e20cdc07988010e29016600c80590eae2a2453b898d14fd016603b8b2f0c6a006402c8063277e02da02ccaed1542198402c4063a46a083464c405b82621c12025c01901aa3edc0078005080a02bc313402f80ee2c0c5418a9b160e08343ab832d0dc6047a012c02f00320354012802c805f035400c8003800600b67db800e804b001445b840517c604fc0ac815f074e30140ed8cdd08ba0c9c1e84019909a0064017802501aa373402f80331fa200b200cc02f004a175c025802f000a0ca445b802501aa373401489d7161a2a9c03b8fd100322c9401684830156018c02d8b1e80c7181c3a49290805b0aa4592401981aa2c344eb8029008a00b400c8abd0c0e08c42148bfa8097028403a802f004a03541a38dcc805f012c0178033800a10140d58272805f00cc0258005005e022403b802500fa018c6ea8069136e2ba454b8aed155a3e6c5698a650eaa211c6638f2f23c203046798f110b320a5a034c07d0066012c0448005005e0ca445b80250c96375417e80690ed6289413f8017017719d4094408987ee0012034cc7f23e5012e019808900fa018c0028329116e0094025848300d22bac055805b8fee0f6402d40ab800a10140998e87002d01a6031803300fa0224034876b0b2e02445818b070dc600cc5f58a9a8123198471a90c680d331fc6918a9e80973754007804b00d202447cd88468123375442386e3154230dc583406981f22a72025c077165e40544bc804b085a26dc5748ed10cce19945a9917b01f601a2044c07d0e3a)) (q (ReplayFast.packedGroup 6 0x1ab40898017073e00d45ae401382be2d2400f84b8801b04cc00d8015156230844df876100163824583801315364044573901503660172001c0030262056421d802f00121d8400d800d1f6e047c007802d02a604a40bb819900d620045fb83390b1a089434e832d066e03cc8ca8294801b04c40ac87610016054c00680ab023e06cc196801302520664035919504ba0cdc20d4013944a08d4009400d9cca003401bc0910251003601b80aa800700bc0048003001a003c3b0801b005a01140ca8b251fa216bc43588670f620d0c168822b108d011621d801b013600bc022863500e6023e6c0808e81370ba4576408f82d203240694073a65a05a498940458ec218ec43583df07ae0f540af82e10d5a044c00b839f006b132c059402d9892091416a809b0cf2004a00dc30f015e4b5a007c7ed0f7e0a32006c02d000700bc0048761001e00340ca8045196221ac4338c2107f618745928abd0f521ec47048a25154e000c4eb8fd115e62e0c19b91950c2d000e0018012801b00bc007832908761d84005800d1c1218d431d8ca305d21ea4512824b0cba004c576816901fd004e624801702be07dc31883b30a82049a006cc551c120032005c3290ec21fb43df877f00160a3400d871b09d6330a007c30f25ae11540ae400d802a2a440b48ab680171d843f681ca801300bc0048fb70016051c01484210c7604042108147003a01843df842101a20c5c0098d088017002c00692b10261003600580091f6e00bc37a800d160a04cc4df8ab1158a2a0c1fa875110d6190c32292db24b60b9c1148b070de601b4104853315ce2cec0b1805e801b00240058fb70be6003c0ba813d028604845cf925b1e621d4401a803b00da054c0b986e91c561974006403b835205f2007c5f30c76023c0d8400b801210ec0058b1f02622c344eb8195151e4d843a88c2110ce21ac16883df0c3a003c59280731bca4af439881c508a60edc49690de801710ec0048fb7005e002c55880bd03c9002e0048fb7087600bc0058175027a04845cf8751017a078a005c0091f6e10ec01786f51946002c31d886b07be10ec17485f317be39bc007803b15d62c6454381d91e7e1cc453680dd0a5a207a01dc43b0dea00ec737863b10d60f7c16885f31f4e10ec1748bdf06ae0f5450080ad0b5a16cc0458f3f246a198c57640ad8f521bd423e85390e361bcc3a380fa811703740f0866314b5002e2f9863b10d6328c1688fa71b022f7c7db8a791fda1d443318e6f0de614e468185ad0b66210406e834b13260c72004c009028e00a421084df0842051c017800b017a00760218ca280271f6c018400b884211a40a3400980122c7c0988b0d13ae06547f98c85157a2b4461081a710d60f7c30e800f164a1ba43988de511f2254c22985991fa2004c553822f06c633940cd843901161f8414c8cd880130954004801d00162c1409989bf158a0fd40678c8510d2190c32282a1023a496c17380cb05122c1c05686e920221cc41f984c111e6156c5fe879903d608ca065c133158a321432286430c6e0fd443489bf005e1bd43c380830de647ac0658533059e02fc573901523e6332432e85bd06621382067cac5137e04cc10e86251535002e004801d04aa17cc0478159027a050c5cf925b1e6209040468213040a248448f895111fe00d42da80cf02a605cc374922b001638ac09a81a9020e2ff43a78dbf23e211bc2d68125027d033e0a1925b006a01b604180ca806b2e7c0948177033201ac61f905f13ea221c01a872300d9032e8f580cb02c20f5a047c02f0dea328c31d886b07be0b447d38d8117be0f0c7ee8c210c3a2b241748ac1010e4dfc9af86e90fba023a043c7870de6020c29a853907b61aa42d9865d019e03740fb8a610a46169a00ec01d026626fc0e8853f1589007612a891d01d90026017843b00120f0c00e830f01b6021c582813315ce40546108c5f100202f41448b070dd240446f2832b038e33c403f40fd8b1a30840f38d230a660962043c01d00120f0c21d802f0dea021c07e803b03a503f606d80fd027a04a40bb806b029e2fdc19c835d0c3503f631d886b07be003a043c009003a0c3c06d83c3087600bc1ab80bd03a618ec65182e910d63e9c1688aeb15da0f7c1fe80fb00e63174033874f035e021a05ec7bf013f00c404187db27d2221c28d810a803b002405e80fd160e0a244df8133160a10ec01780ad1112067c00e8c21052240441018197121e070c04f8a9b065a079c6f284c10177114c1178bfc813f3cfc51480bb16fe482a00ec3290eee17ec96b815d01760ec434d81f9028a027c0da858f003903f601780e98f7e034604180310fe608d406580fd001d00c604194830f421e7c13c81c9056614842018030817b16d4194802f0eee1bd405e8159027a2e7c07481530dd238ac915866702de053c196917b01a2211c1098cfd17fa16644a8874f096d05be0de80131cbe144492640e98be61efc04180e90cba003c31880fd83ee150492640e9910e092c3ed863701d21e8205ec3c3087618ec43583df001e004c01dcca30c7621ac16885f31f4e36045ef8c210c3a076401d86e90fba48ac047cde502d204dc34e859912a60bd466c403b8be62f7c31d86f3154214e468181e70b66037418e40139e7e02f2007c08307ad002621d800f0012004c187832f002a04f4094817720be) (ReplayFast.packedGroup 6 0x4e008800f000600bc0d186f7002e004c09e8ac9190a18dc3514013800600bc00781a30dee005c0c680110026020c34f803d02b2050c09481990302400492d8205042608644b1896111b600d409781ab0e9e4bac72590a70b06138c23f85e301de053c02b813e806b06040a18003005e1efc0d180830eea00d401d805702d6520c23e81a4806b136c0c0869f04aa00d4027813f030a05ac0db85370c8d00f601f8c2101b602040d186f7002e19d4041803d0c62015c0c582bd00b500fe37a81a30dee020c01f8059007b068c00b8675007901663c3811700ae036c610805907ea04745a88c8524b60b9c54b853b0de62004299805e80b3308406d8ac10c4629ec549877900b1015e8f580170cea073408281ac807f1dd42c987bf0346497c00b8675006a00f601f803d190900fe5608a611a7600f631b80be806b164c0f940138f7e068c041866d0c6207dc326818b0a4609e41568d05258e134a008c00f0786000c34f802f0dea10ec022800d0022271c09e8b19150e004c575859718be17844008c21202216340e2819700ce096448589010a3e06fc4a481c3029a222454f82f5006a3b1c56d875b06a63c74536820100ba039c69980c504d500d626d803914da443c4a284910dde1e62009c13d008a2c644e3843b0d3e006c00f8adb14da3084148901100ad00460178003001e01140068035007a004c76383c30876036c00887510cc62b74576803f0b2e12bc975880103b6392c073805d00d229ba02ec8c103ae0e9c94f8ea90276116c12781870a0100460088ff4807b003c0178003008a003401a86f509b600e4235805d027e04a40cc812102e6054c06e87510dd200f4423816b1a920ccc5cc85370bdd01760178003001e0114006803900a600d423587750b26136c1e1843b11821bd4045805d0ea235243318aed14de165c62f8d19221e18dc23e87430a0603ac25285ef218e2e6432e839312e6309a02ec0db06fa41cc53f9235151219ac334888901fa16c4374869d128a0bd43cc4039918251bc0eb80390ce619d40c58319002d01163df80311a0a1a8c3248309031500d621d800f0786000c34f802f0cda006c074801f0a92003401a8153027e048409780490ea228b46e98118806b3084810808b006a0d3c1fd805d20e629f454480450e9e1ba41648daf060501763318add14de01f402bc353038a242c278404594fa2a2401bc74f0dd2058c07d4035a04221142d7863703ba26642ec80e7006a198c56e926d14dd00d6422884314fa01d452d401f8cda23040eb913d0c121b642c8818b249a43aa007c00f003b01c4098400f801e0442004c8c10eee0ca48908008801f000c34f801f006a007401b800e803b0204017824d027a04bc0948199023e06ac3a790a71f1e004c4fa91df0cd6047c0ac8ef9003a09040908f6f038900d600f8003006a01140a1811f02ca0a92022c69f006f0054a0b8aa9156a26ac5568c5f0362400443486450b6e0b3c1658dcf1676064492d83ac806b00bc126813d0332047c015924f02a500ae46087750b261efc004868b039e19d4193818b0db5007e001801f049a19b40a1811f01da0cbc1f08255233e00ec84a813e803f00bc001801b003e00ac0ac813d025e047c0b981530dd21d3c1978f1f0b32166c395826d044200b4763812102e2062484f8431027e223c0c98352805b006c460866d0eee0ca401681d70c120ec436c8e9d031500b602a813f1ab60a1a015c02f0006006c00f843b0056005455a8a790cc62ada015c003118200bc194802b0f52309c0ea830080570ca40178777000623049098be706160fdc02a828b050e0e940fe80151baa356452f401b918219b4a20801b0c9a309a00fc02f00061efc00d85b50d3e093409e812f023e3be400e8ec702424f6402b814f0dce427c1348353027d00763df88c10eee0ca490980090fb6073c444816d074a117a00dc8c10cda51040a5868a802704f4097812902e61c940a940118e9e29f2007c13d028604bc094811f02ca03b40d58ef90b9a0bb43a785eb2002334412f8578801b0ca40ab88c1249a11ec61381d50055002e00a8ab515562ab488c8725156d00263df80c68007000c21081470c7604040018147084200bc004800b1f6e0184007801c8017051c210802f00160072001c00d0266000c56283f5161a26fc004802f003632144348645002a03e429f8ab105ce10940098ae7202a200412c82191b9e242415881c0801b000c00f8009001a000c0178761002200dc7db811f02a21d846248013087a06a426a88890fb6040a008c009001a000c017891d002218ec64282e9158100460a88013087a18d496d87a900de07bc0b480111525004e3b0806d016219e4009400d8006003400fc42b02610036001802f00121d8400680370012000c006825501da006c0a18f31005e1d842da8c49144a005c11a815f019a18c40d4814f0c6e2fe4444832d1f660364161400d805e1d8437a891d001a006c48e802f003e00b431a8073011e07ba016c761181e18ec356886b02be2ffa00fce6f116618d431d805b07f621aa006c01b1892289411a8017019a057c31881f70c6e05842a0812702ce219c43582d10c6a32140438a9302d207ba001c003161a26fc099802f00121d8400d801518422ac4006800f005a2c1c57390152022163412c82eb03660ce454d865d0026))) (q (q (ReplayFast.packedGroup 6 0x10840a3816f1fe61802002c00306f201dc017800d02f2008419480130eee001402a82a308ee08d42e785d3021e4d42002c00300ee00840bc83790652004c0078007021e0434002851d0109004e11d89dc800f001c283400f897e397a006c003028201da003c02100ee27640bc400381aa000a002c4bf1d11000e001802f000e1d840028111005e001c3b08003001a00160078005002619d40af80190d4607dc31b864d217e04540c2886b184e1c6c1ef80268033057c33a809d005e00642c986a30c9219340c58c2703ee006c02980df04e2149a00dc761064a085c3bf8b6d0e35004e00287610d5a004c00d864d0316309c00f8025002d006e00986ad0046003c3b086730039004e35680190ec2164c009818b055e0c6c1928d348027164c00d805304e2004a00dc8a1243619cc0bd823d0255001600c800f0ec2006c33a815f000a1a8c0fb864d217e0454613871b02fe009e7bc8462800b07340af86750b26184c00286d680371d84356801b003e005c011864d0316309c012c31b106e1b2441c40238d5a1d8400b800f003a02e43b08c2709ea0fb200fc00f0ec2162c339801d031634c4157401d82aa077200dc5930c261254009c3d90025006601288c10ec21ab400c81d50035006646087610d5a006400dcc27106a20dc2c884c28033230432684030095003e3b0866d1892003c122801302be1a8c25c864d0fda1efc13c40138ec20b52007c761189219b41b98a25002e057c35181f70c9a062c08a8c27259d003600e80070e3a000c006800f049a05640a18129023e059407683e11eb236842e6832f05da111418886a109ee15344848013027e46546e887130131004e34f81171f1a0702007c003000e00340178761001e093409f8143023e0f849c7400f8c120102006c69f005e10ec006800f049a0564094811f02a606640c08013025e006409f801b0242024c0a7816d10a5006e06e832f1aa246541b58d4924c2013200cc24d005e003c094800d023e004c097818103320cbc0a981590d3e006409091951e3e3e3c7b786f123be007c31b85cb0912006c2d8814f01ae3cbc35982a701ea089c120401fa3363484244822a80370e9c0eb88c10a8e13ea00cc11f005e00340a9812902b2230437a8255012611cc0a7816d07be2d1c1979195066e37441e482bb0582153a009c8c10ec2164c1ec8c61002e073c33a86db0c9a062c6139028801f00bc126811f002605b40178013029e1d84007832f06e604bc336869f1e5e1acc073822100661764823802d0c1212943ed86ad024204fc447818d0eb6012411385570af1004e3b0866d004e02c412281cf021e3804060400f86e6176c0208548801b23043b0825103e1001e001802f001e001c0a3800d07de01e4008c08303461bdc00c8016801b001c30a8029001e000c0178045077e171400686e90882004418b81b900220c5c02283bf00861bd426d803904f6165c3748de5221e34ec3c88331066614dc23385ee8023011402183bf0cda006c00f854904f603743748f490f220a3c28581dd0c6e19340c585af184e25a44228d5a800f003c001869f005e1bd40038b1f0262275c0088ad107ea004c5798fd10f86178464288690c6e19140118b250dd21ecc2fc87311bca348c47e891512ca0cc4199807f0966431c2e0819d01ee19bc59d8ba90ea20842011c7a90dea1e1c0d182e30dee1bcc28d8523002e0af433a807b113204aa009c0030cda04c456883f513ae321431b863101062c943748013212a028453a8ae301ba2cdc03a4013954e068419685a51bc9004658f869f0dea0114592800d0dd22a3c3a8801115e63f442f08de506620ccc95e8ba900262b8c4fa860b033a481a009cfd115e604c434f84db007229d46f180dd221e190c43b85ef0c163e22008c751008a2c944eb869f0036007c571854914ea03740248d49257a11241a98123031e15e412082250952125c03f8de4800f003c1e18003005e004400980070046271c09e8b1915922bac1fa8c5f10d21ecc400857d0541008e0118159028604a40a990010dd2348c8f983310666496c2e6808909c202343a88bfd123e07b2011c69f0dea008c1fa80db18422d44642925b05ce047429d80350fba404471582290bf21cc42b681fb04061d445d888f5125e243c0ad81c110bd00d657686f3007a20046e781170759008e4d78ac10c462b2c62f86e90fba40048f9833106663084808832b032e05245fe400780260044001866d000e271c09e8b1915920fd40118adb190a21a408e86450bf22a7c84a8a6d2822087c6454023959204f44e3811d190a028454f40078b6a004c00880030d3e00d40a1817302a61ba4011812f0e9e221c39484ad24b6001c9154023800600bc3028775028619b466b814f20ee008c019813f00c6019409080e70bf604640c5823f063e011c1fc40358006004c008800f078600bc37a803b0cda16d434f803506ae42546108549204200dc6428b5124b60a8431b864303ba142c01e86e90fba404409c8e2a807b29bc37982cf167500de55f8037159500ee001800f0022004c2da83c30d3e00d41ab80a126fe32144358065052248ac71589af05d6067c282403598423d9c01a83f516a2496c1738c3d0dce15fc0f788850ab6157c374901101c61cc201acf67184226bc5498acb26be0cb40d982912022379426080bb032d) (ReplayFast.packedGroup 4 0x3c2005c4db08761bd408b8029028e0d5c12a826707460884499893b0ebe33f41df80bd08f1001e002800300420e64017800714ca29a453a8a6d0006002ca3d81088017000c1cc813f0f7e027c00a8600800f000c002807700160034009839906ae001c00c801702ee04a409e812f033248c200ccae70c5e2c1456b8b07051239da00bcb2f002e143c57540178c76393c06d886b051e0d248cd85af0b662bb456992151082166424481370f322e7c745400d805e1efc005800300ee00840bc8777065200340f4400b800601dc0028021005e002c00b801382622c7c5868fd100262c9200bc00300ee0014010802f0016074c001817900ee19040108267047600bc329800b057201443bb801707aa2d74926815f092602ca00bc005002e005455a4017800600545588ab7262a004e05b8de48017002c007c7bf006200366f38d0480171efc0bc826704761ddc1948cb500a2194c4e480c3172e01ec2918d0101c1001e0058b2f02ee04a409e812f0d0604b2002c00300ee0014006836f000601dc1bc88c1014e09ec1ca8007088100360018379000a077c4608077014e05e4003c329224200bc3bb8157000e015423b8db10cf6005c03d858b0c9a25ca003c5930c0a046c00780a50e2e0392002c005005e0034001807704f60e54220839107de)) (q (ReplayFast.packedGroup 3 0x1e001800500ee38240bc400581aa000c03b8379000e002c002827b072a0e4422083ef06522304017800902ae1ddc1ee88c1030500160058147000e00141f7802f00f2051c00a801100c10016002800b062e000c003802f07ee003430a800106461d4c2578029001e28b41df400f828e00540228060801b001c017800500160c5c30a8597001a0184015924f077d003601c80068017001c001817903be0fdc460832906f200bc0ab80950169001e0028007028e108418b800b04f64b8406e8d068017001c0a381bb000a001c2ce83170c2a002c4fa8322801700bc00280070b3a1854014800300ee002c7db8061001e) (q (ReplayFast.packedGroup 1 0x1c001800103bd001e1f78499071e0e4435684410146366413d4001800e000c00280771c1200041ca827b06f200bc04b925d01521fdc68084cb073d) (ReplayFast.packedGroup 0 0x601dc002871d0002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h26 h42 h45 h58 h59 h61 h64 h95 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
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
  have u106 := (R u42 Z2117 42)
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
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2844,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z847 26),(R Z3962 u45 45),(R u26 Z847 26),(R u26 Z847 26)⟩,Z1509,Z2242⟩,⟨⟨(R u7 Z287 7),(R Z3208 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,(R Z4039 u45 45),Z995,Z995⟩,Z1696,Z2416⟩,⟨⟨Z503,Z3441,Z503,Z503⟩,⟨(R u71 Z1139 71),(R Z4139 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,Z2560⟩,⟨⟨(R u70 Z670 70),Z3820,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1379 26),(R Z2034 u56 56),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2895 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3980,Z898,Z898⟩,Z1540,Z2274⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3293,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z4072,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1744 u106 106),Z2436⟩,⟨⟨(R Z550 u140 140),Z3517,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u120 Z1198 120),Z4159,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1892,Z2601⟩,⟨⟨(R u71 Z714 71),Z3904,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u42 Z2121 42),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4000,Z931,Z931⟩,(R Z1608 u160 160),Z2345⟩,⟨⟨(R u1 Z383 1),(R u120 Z3310 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4092,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,Z2471⟩,⟨⟨Z577,Z3611,Z577,Z577⟩,(R u26 Z1274 26),(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z761,Z3924,Z761,Z761⟩,(R Z1427 u90 90),(R (R Z2194 u59 59) u171 171),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3103 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z4019,Z964,Z964⟩,Z1639,Z2388⟩,⟨⟨Z448,Z3372,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4111,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1812,(R u57 Z2490 57)⟩,⟨⟨Z625,Z3696,Z625,Z625⟩,Z1339,(R u7 Z1977 7),(R u120 Z2674 120)⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,(R u26 Z1482 26),(R u42 Z2226 42),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2849,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z856 26),Z3966,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1517,Z2256⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4043,Z1001,Z1001⟩,(R u42 Z1704 42),Z2421⟩,⟨⟨Z510,Z3469,Z510,Z510⟩,⟨(R u71 Z1152 71),Z4144,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3854,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1383,(R u120 Z2043 120),Z2701⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2900 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3986,Z905,Z905⟩,Z1545,Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3297,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4077,Z1035,Z1035⟩,Z1749,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z559,Z3524,Z559,Z559⟩,⟨(R u120 Z1207 120),Z4166,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1905,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3910,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1408,(R u42 Z2132 42),Z2753⟩⟩,⟨⟨⟨Z161,(R u122 (R u121 Z2973 121) 122),Z161,Z161⟩,⟨Z939,Z4004,Z939,Z939⟩,(R (R Z1613 u64 64) u160 160),Z2357⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4096,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1783,Z2475⟩,⟨⟨Z586,Z3641,Z586,Z586⟩,(R u26 Z1281 26),(R u70 Z1947 70),Z2649⟩,⟨⟨Z769,Z3928,Z769,Z769⟩,(R (R Z1450 u61 61) u157 157),Z2203,Z2786⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z975 u148 148),Z4024,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1649 1),Z2399⟩,⟨⟨Z477,Z3378,Z477,Z477⟩,⟨Z1105,Z4125,Z1105,Z1105⟩,(R Z1825 u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z641 6),Z3754,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),(R u120 Z2679 120)⟩,⟨⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1487 26),Z2230,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2887 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3970,Z868,Z868⟩,(R Z1529 u90 90),Z2266⟩,⟨⟨(R u71 Z302 71),(R (R Z3258 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1005,Z4063,Z1005,Z1005⟩,Z1716,Z2427⟩,⟨⟨Z521,Z3473,Z521,Z521⟩,⟨Z1168,Z4148,Z1168,Z1168⟩,Z1879,(R u122 Z2582 122)⟩,⟨⟨(R u7 Z694 7),Z3896,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1387 26),(R u120 Z2051 120),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2904 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3990,Z916,Z916⟩,Z1550,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z3301 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z4082,Z1043,Z1043⟩,Z1757,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z563,Z3583,Z563,Z563⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1918 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z745,Z3914,Z745,Z745⟩,Z1418,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2761⟩⟩,⟨⟨⟨Z187,Z3052,Z187,Z187⟩,⟨Z948,Z4010,Z948,Z948⟩,Z1627,Z2365⟩,⟨⟨(R u26 Z424 26),Z3323,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1077 6),Z4101,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1794,Z2479⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1952,Z2656⟩,⟨⟨Z777,Z3934,Z777,Z777⟩,(R (R Z1454 u61 61) u157 157),(R Z2218 u105 105),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3195 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z4029,Z979,Z979⟩,(R u1 Z1656 1),(R Z2408 u45 45)⟩,⟨⟨Z484,Z3385,Z484,Z484⟩,⟨(R u7 Z1120 7),Z4130,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1829,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z648 6),Z3773,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),(R u71 Z2000 71),Z2683⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u26 Z1492 26),(R u42 Z2234 42),(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2891 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z892 u90 90),Z3976,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1535,(R Z2270 u106 106)⟩,⟨⟨(R u71 Z310 71),(R (R Z3262 u95 95) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1017,(R Z4068 u45 45),Z1017,Z1017⟩,Z1731,Z2432⟩,⟨⟨Z528,Z3498,Z528,Z528⟩,⟨Z1191,Z4153,Z1191,Z1191⟩,Z1884,(R u122 Z2587 122)⟩,⟨⟨(R u7 Z701 7),Z3900,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1391 26),(R u57 (R u42 Z2072 42) 57),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2908 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3996,Z925,Z925⟩,Z1558,(R u42 Z2340 42)⟩,⟨⟨(R u1 Z373 1),Z3306,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4087,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1769,Z2465⟩,⟨⟨Z572,Z3603,Z572,Z572⟩,(R u57 Z1232 57),(R u6 Z1924 6),Z2639⟩,⟨⟨Z752,Z3920,Z752,Z752⟩,(R Z1422 u90 90),Z2185,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3092 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z4014,Z954,Z954⟩,(R Z1635 u95 95),(R Z2380 u106 106)⟩,⟨⟨(R u26 Z433 26),Z3328,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1091 70),Z4106,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1798,Z2484⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,Z1328,(R u7 Z1968 7),Z2663⟩,⟨⟨Z786,Z3938,Z786,Z786⟩,(R (R Z1478 u95 95) u125 125),(R (R Z2222 u105 105) u123 123),Z2804⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3200,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4034,Z986,Z986⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨Z496,Z3422,Z496,Z496⟩,⟨(R u7 Z1127 7),(R Z4134 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1839,Z2547⟩,⟨⟨(R u70 Z661 70),Z3811,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,Z2005,Z2688⟩,⟨⟨(R u65 Z830 65),Z3956,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,(R u42 Z2238 42),(R u120 Z2839 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2845,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,Z3963,Z849,Z849⟩,Z1510,Z2243⟩,⟨⟨(R u7 Z293 7),Z3211,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,Z4040,Z998,Z998⟩,(R u42 Z1698 42),Z2418⟩,⟨⟨Z504,Z3443,Z504,Z504⟩,⟨(R u71 Z1142 71),Z4140,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1380,(R Z2035 u56 56),Z2693⟩⟩,⟨⟨⟨Z35,(R u120 Z2896 120),Z35,Z35⟩,⟨Z900,Z3981,Z900,Z900⟩,Z1541,(R Z2275 u106 106)⟩,⟨⟨Z315,Z3294,Z315,Z315⟩,⟨(R Z1028 u5 5),Z4074,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1745 u106 106),Z2437⟩,⟨⟨(R Z551 u140 140),Z3519,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1200,Z4160,Z1200,Z1200⟩,Z1895,Z2606⟩,⟨⟨(R u71 Z717 71),Z3905,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1400,(R u42 Z2122 42),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z4001,Z933,Z933⟩,(R (R Z1609 u64 64) u160 160),(R u42 Z2346 42)⟩,⟨⟨(R u1 Z386 1),Z3313,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),(R Z4093 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1777,Z2472⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,(R u26 Z1275 26),(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨Z763,Z3925,Z763,Z763⟩,Z1428,(R (R Z2195 u59 59) u171 171),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3158,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z972 u148 148),Z4020,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1640,Z2389⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3373,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u70 Z1100 70),Z4112,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1820 u164 164),(R u57 Z2493 57)⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1978 7),Z2676⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,(R u42 Z2227 42),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2850,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3967,Z858,Z858⟩,Z1522,Z2257⟩,⟨⟨(R u7 Z297 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4045,Z1002,Z1002⟩,Z1705,Z2422⟩,⟨⟨Z513,Z3470,Z513,Z513⟩,⟨(R u71 Z1155 71),Z4145,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z679 70),Z3866,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1384,(R u120 Z2045 120),Z2704⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2901 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3987,Z907,Z907⟩,Z1546,Z2317⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z3298 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z4078,Z1037,Z1037⟩,Z1751,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z560,Z3545,Z560,Z560⟩,⟨Z1210,Z4167,Z1210,Z1210⟩,(R u6 Z1912 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3911,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u42 Z2135 42),Z2758⟩⟩,⟨⟨⟨Z162,(R u122 (R u121 Z2974 121) 122),Z162,Z162⟩,⟨Z942,Z4005,Z942,Z942⟩,Z1624,Z2358⟩,⟨⟨(R u65 Z405 65),Z3320,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4097,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,Z2476⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3642,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u26 Z1286 26),(R u70 Z1949 70),Z2650⟩,⟨⟨Z771,Z3929,Z771,Z771⟩,(R (R Z1451 u61 61) u157 157),Z2205,Z2787⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z976 u148 148),Z4025,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1650 1),Z2401⟩,⟨⟨Z478,Z3380,Z478,Z478⟩,⟨Z1110,Z4126,Z1110,Z1110⟩,Z1826,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z3755,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1994 71),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z804 1),Z3949,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1488 26),Z2231,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2888 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3973,Z872,Z872⟩,(R Z1530 u90 90),Z2267⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3259 u95 95) u123 123) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1008,Z4064,Z1008,Z1008⟩,Z1720,Z2429⟩,⟨⟨Z522,Z3489,Z522,Z522⟩,⟨Z1174,Z4150,Z1174,Z1174⟩,Z1880,(R u122 Z2584 122)⟩,⟨⟨(R u7 Z695 7),Z3897,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1388 26),(R u120 Z2054 120),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2905 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3991,Z919,Z919⟩,Z1552,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3303,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,Z1760,Z2462⟩,⟨⟨Z567,Z3585,Z567,Z567⟩,(R u57 (R u26 Z1226 26) 57),(R u6 Z1920 6),Z2626⟩,⟨⟨Z746,Z3915,Z746,Z746⟩,Z1419,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2762⟩⟩,⟨⟨⟨Z188,(R u122 Z3089 122),Z188,Z188⟩,⟨Z950,Z4011,Z950,Z950⟩,Z1628,Z2369⟩,⟨⟨(R u42 Z425 42),Z3324,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R Z1079 u150 150),Z4103,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1795,Z2480⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1958,Z2657⟩,⟨⟨Z778,Z3935,Z778,Z778⟩,Z1462,(R (R Z2219 u105 105) u123 123),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3196 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z982,Z4030,Z982,Z982⟩,(R Z1661 u161 161),Z2409⟩,⟨⟨Z490,Z3386,Z490,Z490⟩,⟨(R u7 Z1122 7),Z4131,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1830,Z2511⟩,⟨⟨(R u6 Z650 6),Z3797,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2002 71),(R u120 Z2684 120)⟩,⟨⟨(R Z814 u145 145),Z3953,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u26 Z1493 26),(R u42 Z2235 42),(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2892 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z895 u90 90),Z3977,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1537,(R Z2271 u106 106)⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4069,Z1019,Z1019⟩,(R Z1741 u106 106),Z2433⟩,⟨⟨Z532,Z3500,Z532,Z532⟩,⟨(R u120 Z1193 120),Z4155,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1886,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3901,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1392,(R u57 (R u42 Z2074 42) 57),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2909 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R Z3997 u45 45),Z926,Z926⟩,Z1587,(R u42 Z2341 42)⟩,⟨⟨(R u1 Z377 1),(R u120 Z3307 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4088,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1772,Z2467⟩,⟨⟨Z574,Z3606,Z574,Z574⟩,(R u57 Z1234 57),(R u6 Z1925 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z755,(R Z3921 u45 45),Z755,Z755⟩,(R Z1423 u90 90),Z2188,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3093 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z4015,Z957,Z957⟩,(R Z1636 u95 95),(R Z2381 u106 106)⟩,⟨⟨(R u42 Z434 42),Z3351,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1093 70),Z4107,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,Z2485⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,Z1333,(R u7 Z1973 7),Z2667⟩,⟨⟨Z787,Z3939,Z787,Z787⟩,(R (R Z1479 u89 89) u125 125),Z2223,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3201 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z4035,Z988,Z988⟩,(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨Z499,Z3424,Z499,Z499⟩,⟨(R u7 Z1129 7),(R Z4135 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1841,Z2548⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1376 26),Z2011,Z2689⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3959,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u26 Z1499 26),(R u42 Z2239 42),(R u120 Z2840 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2846,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z850 26),Z3964,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1511,Z2254⟩,⟨⟨(R u7 Z294 7),Z3231,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z4041,Z999,Z999⟩,Z1699,Z2419⟩,⟨⟨Z506,Z3445,Z506,Z506⟩,⟨(R u71 Z1146 71),Z4141,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1849,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3824,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1381,Z2038,Z2697⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2897 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3982,Z902,Z902⟩,Z1543,Z2304⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z3295 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z4075,Z1032,Z1032⟩,Z1746,Z2439⟩,⟨⟨(R Z552 u140 140),Z3521,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u120 Z1202 120),Z4161,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1900 u69 69),Z2607⟩,⟨⟨(R u71 Z721 71),Z3906,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1406,(R u42 Z2124 42),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4002,Z935,Z935⟩,(R (R Z1610 u64 64) u160 160),(R u42 Z2348 42)⟩,⟨⟨(R Z391 u137 137),Z3317,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1067 6),Z4094,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1778,Z2473⟩,⟨⟨Z579,Z3632,Z579,Z579⟩,(R u26 Z1277 26),(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z766,Z3926,Z766,Z766⟩,Z1430,(R (R Z2196 u59 59) u171 171),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u148 148),Z4022,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1644 1),Z2390⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3375,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u70 Z1102 70),(R Z4123 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1823 u164 164),(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z3750,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1988 71),Z2677⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,Z2228,Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z860 26),Z3968,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1523,Z2258⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4046,Z1003,Z1003⟩,(R u42 Z1707 42),Z2424⟩,⟨⟨Z516,Z3471,Z516,Z516⟩,⟨(R Z1158 u95 95),Z4146,(R Z1158 u95 95),(R Z1158 u95 95)⟩,(R (R Z1874 u5 5) u45 45),(R u122 Z2578 122)⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,Z1385,Z2048,Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2902 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z909,Z3988,Z909,Z909⟩,Z1547,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z3299 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z4080,Z1039,Z1039⟩,Z1752,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z561,Z3546,Z561,Z561⟩,(R u57 (R u26 Z1220 26) 57),(R u6 Z1914 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z735 u95 95),Z3912,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1410,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2759⟩⟩,⟨⟨⟨Z163,(R u122 (R u121 Z2977 121) 122),Z163,Z163⟩,⟨Z945,Z4006,Z945,Z945⟩,Z1625,Z2359⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3321,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4099,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,Z2477⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3644,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u70 Z1950 70),Z2651⟩,⟨⟨Z772,Z3930,Z772,Z772⟩,(R (R Z1452 u61 61) u157 157),Z2214,Z2788⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z977 u148 148),Z4026,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1653 1),(R Z2404 u45 45)⟩,⟨⟨Z480,Z3382,Z480,Z480⟩,⟨(R u7 Z1116 7),Z4127,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1827,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,(R u71 Z1997 71),Z2681⟩,⟨⟨(R u1 Z806 1),Z3950,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2232,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2889 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3974,Z875,Z875⟩,(R Z1532 u90 90),Z2268⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3260 u95 95) u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1011,Z4065,Z1011,Z1011⟩,Z1722,Z2430⟩,⟨⟨Z526,Z3491,Z526,Z526⟩,⟨(R Z1186 u56 56),Z4151,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1881,(R u122 Z2585 122)⟩,⟨⟨(R u7 Z697 7),Z3898,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1389 26),Z2059,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z88,(R u120 Z2906 120),Z88,Z88⟩,⟨Z921,Z3992,Z921,Z921⟩,Z1553,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z368,(R u120 Z3304 120),Z368,Z368⟩,⟨Z1048,Z4084,Z1048,Z1048⟩,Z1763,Z2463⟩,⟨⟨Z569,Z3598,Z569,Z569⟩,(R u57 Z1229 57),(R u6 Z1921 6),Z2627⟩,⟨⟨Z749,Z3916,Z749,Z749⟩,Z1420,Z2170,Z2770⟩⟩,⟨⟨⟨Z189,(R u122 Z3090 122),Z189,Z189⟩,⟨Z951,Z4012,Z951,Z951⟩,Z1631,Z2371⟩,⟨⟨(R u42 Z428 42),Z3325,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1086 70),(R Z4104 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1796,Z2482⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u7 Z1965 7),Z2661⟩,⟨⟨Z781,Z3936,Z781,Z781⟩,(R (R (R Z1476 u89 89) u95 95) u125 125),(R (R Z2220 u105 105) u123 123),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3197 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z4031,Z983,Z983⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨Z493,Z3388,Z493,Z493⟩,⟨(R u7 Z1124 7),(R Z4132 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1833,Z2541⟩,⟨⟨(R u6 Z651 6),Z3800,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1373 u95 95) u123 123),(R u71 Z2003 71),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z821 65),Z3954,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1494 26),(R u42 Z2236 42),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2893 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z896 u90 90),Z3978,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1538,(R Z2272 u106 106)⟩,⟨⟨(R u71 Z312 71),Z3291,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4070,Z1022,Z1022⟩,Z1742,Z2434⟩,⟨⟨Z534,Z3501,Z534,Z534⟩,⟨Z1194,Z4156,Z1194,Z1194⟩,Z1889,Z2594⟩,⟨⟨(R u7 Z704 7),Z3902,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1393,(R u57 Z2078 57),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2910 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z3998 u45 45),Z928,Z928⟩,Z1590,(R u42 Z2342 42)⟩,⟨⟨(R u1 Z379 1),(R u120 Z3308 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4089,Z1057,Z1057⟩,Z1773,Z2469⟩,⟨⟨Z575,Z3609,Z575,Z575⟩,(R u57 Z1235 57),(R u70 Z1935 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z758,(R Z3922 u45 45),Z758,Z758⟩,(R Z1424 u90 90),(R (R Z2191 u59 59) u171 171),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3094 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z4017,Z958,Z958⟩,(R Z1637 u95 95),Z2382⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3352,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1805,Z2486⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,Z1334,(R u7 Z1974 7),(R Z2672 u56 56)⟩,⟨⟨Z789,Z3940,Z789,Z789⟩,(R (R (R Z1480 u89 89) u95 95) u125 125),(R u42 Z2224 42),Z2817⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3202 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z4036,Z992,Z992⟩,Z1693,Z2414⟩,⟨⟨Z500,Z3425,Z500,Z500⟩,⟨(R u7 Z1130 7),(R Z4137 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1842,Z2551⟩,⟨⟨(R u70 Z667 70),Z3817,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1377 26),Z2016,(R u120 Z2690 120)⟩,⟨⟨Z845,Z3960,Z845,Z845⟩,(R u26 Z1500 26),Z2240,(R u120 Z2841 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2847,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z854 26),Z3965,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1516,Z2255⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4042,Z1000,Z1000⟩,(R u42 Z1701 42),Z2420⟩,⟨⟨Z507,Z3446,Z507,Z507⟩,⟨(R u71 Z1148 71),Z4142,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1850,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3825,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1382,Z2042,Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2898 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3985,Z903,Z903⟩,Z1544,Z2306⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3296,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z4076,Z1034,Z1034⟩,Z1748,Z2444⟩,⟨⟨(R Z553 u140 140),Z3522,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u120 Z1204 120),Z4165,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1901 u69 69),Z2613⟩,⟨⟨(R u71 Z723 71),Z3909,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1407,(R u42 Z2126 42),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z141,Z141⟩,⟨Z937,Z4003,Z937,Z937⟩,(R (R Z1612 u64 64) u160 160),(R Z2353 u45 45)⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4095,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1780,Z2474⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,(R u26 Z1280 26),(R u70 Z1946 70),Z2647⟩,⟨⟨Z768,Z3927,Z768,Z768⟩,Z1439,Z2201,Z2785⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z974 u148 148),(R Z4023 u45 45),(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨Z474,Z3376,Z474,Z474⟩,⟨(R u70 Z1103 70),Z4124,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1824 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z633,Z3752,Z633,Z633⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1991 71),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z800 1),Z3945,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u26 Z1486 26),Z2229,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2886 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z863 26),Z3969,(R u26 Z863 26),(R u26 Z863 26)⟩,(R Z1528 u90 90),Z2259⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,(R u42 Z1710 42),Z2425⟩,⟨⟨Z519,Z3472,Z519,Z519⟩,⟨Z1163,Z4147,Z1163,Z1163⟩,(R (R Z1876 u5 5) u45 45),(R u122 Z2581 122)⟩,⟨⟨(R u7 Z691 7),Z3895,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1386 26),(R u120 Z2049 120),Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2903 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3989,Z913,Z913⟩,Z1549,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3300,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,(R Z4081 u45 45),Z1041,Z1041⟩,Z1754,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z562,Z3550,Z562,Z562⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1915 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z739,Z3913,Z739,Z739⟩,Z1411,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2760⟩⟩,⟨⟨⟨Z164,(R u122 (R (R Z2998 u90 90) u106 106) 122),Z164,Z164⟩,⟨Z947,Z4009,Z947,Z947⟩,Z1626,Z2363⟩,⟨⟨Z421,Z3322,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4100,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,Z2478⟩,⟨⟨Z607,Z3645,Z607,Z607⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u70 Z1951 70),Z2655⟩,⟨⟨Z775,Z3933,Z775,Z775⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2217 u105 105) u123 123),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z4027,Z978,Z978⟩,(R u1 Z1655 1),(R Z2406 u45 45)⟩,⟨⟨Z481,Z3384,Z481,Z481⟩,⟨(R u7 Z1118 7),Z4129,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z3757,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),(R u71 Z1999 71),Z2682⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2233,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2890 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3975,Z884,Z884⟩,(R Z1533 u90 90),Z2269⟩,⟨⟨(R u71 Z309 71),(R (R Z3261 u95 95) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4067,Z1013,Z1013⟩,Z1725,Z2431⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,⟨(R Z1187 u56 56),Z4152,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1883,Z2586⟩,⟨⟨(R u7 Z700 7),Z3899,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1390 26),(R u57 (R u42 Z2067 42) 57),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2907 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z3995,Z924,Z924⟩,Z1555,Z2329⟩,⟨⟨(R u1 Z370 1),(R u120 Z3305 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,Z2464⟩,⟨⟨Z570,Z3602,Z570,Z570⟩,(R u57 Z1231 57),(R u6 Z1923 6),Z2630⟩,⟨⟨Z751,Z3919,Z751,Z751⟩,Z1421,Z2181,Z2771⟩⟩,⟨⟨⟨Z190,(R u122 Z3091 122),Z190,Z190⟩,⟨Z952,Z4013,Z952,Z952⟩,(R Z1634 u95 95),(R Z2377 u106 106)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3327,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1089 70),Z4105,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1797,Z2483⟩,⟨⟨Z613,Z3665,Z613,Z613⟩,Z1322,(R u7 Z1967 7),Z2662⟩,⟨⟨Z784,Z3937,Z784,Z784⟩,(R (R (R Z1477 u89 89) u95 95) u125 125),(R Z2221 u123 123),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3198,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z4033,Z984,Z984⟩,(R u65 Z1673 65),Z2411⟩,⟨⟨Z495,Z3390,Z495,Z495⟩,⟨(R u7 Z1126 7),(R Z4133 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1837,Z2545⟩,⟨⟨(R u6 Z653 6),Z3810,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),(R u71 Z2004 71),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z824 65),Z3955,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,(R u42 Z2237 42),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2894 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z897 u90 90),Z3979,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1539,(R Z2273 u106 106)⟩,⟨⟨(R u71 Z313 71),(R u120 Z3292 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4071,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1743 u106 106),Z2435⟩,⟨⟨Z538,Z3505,Z538,Z538⟩,⟨(R u120 Z1196 120),Z4157,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1890,Z2598⟩,⟨⟨(R u7 Z706 7),Z3903,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1394,(R u57 Z2080 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2911 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z3999,Z929,Z929⟩,Z1595,Z2343⟩,⟨⟨(R u1 Z382 1),Z3309,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),Z4090,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1774,Z2470⟩,⟨⟨Z576,Z3610,Z576,Z576⟩,(R u26 Z1272 26),(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨Z760,Z3923,Z760,Z760⟩,(R Z1425 u90 90),(R (R Z2193 u59 59) u171 171),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3095,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z963,Z4018,Z963,Z963⟩,(R Z1638 u95 95),Z2387⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3353,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u70 Z1097 70),Z4110,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1806,Z2487⟩,⟨⟨Z622,Z3694,Z622,Z622⟩,Z1336,(R u7 Z1976 7),(R Z2673 u56 56)⟩,⟨⟨Z790,Z3941,Z790,Z790⟩,Z1481,(R u42 Z2225 42),Z2818⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 Z3203 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,Z4038,Z994,Z994⟩,(R u42 Z1695 42),Z2415⟩,⟨⟨Z501,Z3427,Z501,Z501⟩,⟨(R Z1132 u151 151),(R Z4138 u45 45),(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1846,Z2557⟩,⟨⟨(R u70 Z668 70),Z3818,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1378 26),Z2022,(R u120 Z2691 120)⟩,⟨⟨Z846,(R Z3961 u45 45),Z846,Z846⟩,Z1505,Z2241,Z2843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
