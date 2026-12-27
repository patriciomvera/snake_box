import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2477628 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375413) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 131956831289446) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969377509408) (lf 1071983720075411622)) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 101715631349911) (lf 16107044871) (lf 101715631349911) (lf 101715631349911)) (lf 828761849185206420) (lf 12617996332616565440534) (lf 1085498367919390896)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 14967070879) (lf 2072825))) (node (node (node (lf 565253) (lf 3440961) (lf 565253) (lf 565253)) (lf 792726454291169416) (lf 125907840311491) (lf 7584129065)) (node (node (lf 10403111059) (lf 139269) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 15906513101) (lf 139104127590573)) (node (node (lf 87421711769747) (lf 12483436602) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552530086) (lf 52233044189211) (lf 8389615707)) (node (node (lf 3422871587) (lf 125356540198966) (lf 3422871587) (lf 3422871587)) (lf 8389107765) (lf 1826977) (lf 3383707))) (node (node (node (lf 237585) (lf 3490139) (lf 237585) (lf 237585)) (lf 129205167038635) (lf 113812943986883) (lf 109411845445267746617638954)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 1080961229026328720) (lf 13893198023) (lf 69826438324271)) (node (node (lf 2214830101) (lf 16644186232) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 1126020867820175514) (lf 16846250171)) (node (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 15369789603) (lf 3162391))) (node (node (node (lf 253959) (lf 3309933) (lf 253959) (lf 253959)) (lf 4094009381) (lf 114912455614601) (lf 8781713157805590528170)) (node (node (lf 118208171532435) (lf 12080021511) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 6107619411) (lf 140203773485231)) (node (node (lf 2214846487) (lf 136349643374616) (lf 2214846487) (lf 2214846487)) (lf 1116994424628740264) (lf 16980353229) (lf 1720444884832075870)) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309487) (lf 130307497435301) (lf 3227941)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6715398561535624495238) (lf 131957099724906) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13356277955) (lf 7584145509)) (node (node (lf 1187977) (lf 3473789) (lf 1187977) (lf 1187977)) (lf 3154468903) (lf 1053955576194228418) (lf 132507057873069)) (node (node (lf 720660063086346376) (lf 16912449543) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835947558) (lf 14899929238) (lf 679987)) (node (node (lf 2214846489) (lf 119858847760436) (lf 2214846489) (lf 2214846489)) (lf 9224227824150619963546) (lf 17114587343) (lf 3162371))) (node (node (node (lf 1613957) (lf 3539267) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 15369576645) (lf 8121098313)) (node (node (lf 29138736029715) (lf 11274616837) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 120409073885339) (lf 14362484822) (lf 120409073885339) (lf 120409073885339)) (lf 855784546461073558) (lf 52232909905947) (lf 8523833403)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 1859683) (lf 3260685))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 127007486189767) (lf 131407546245347)) (node (node (lf 47832446984211) (lf 15704342533) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 16040714439) (lf 132507192090855)) (node (node (lf 6241624093) (lf 17046839422) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 68725718605853) (lf 68726792364093)) (node (node (lf 88255274378863047984037892) (lf 126457259802696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 15772442819) (lf 3162395))) (node (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (lf 11879686315) (lf 114362699776136) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 12482723847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608782372) (lf 6107586579) (lf 9372026984762365821102)) (node (node (lf 6375596059) (lf 100066832859176) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 1826911) (lf 14093884496544365527102)) (node (node (lf 1368103) (lf 128657491050586) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 1062975421309026468) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 8121098343)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 7315497035) (lf 139104127639757)) (node (node (lf 828750302635262088) (lf 10201735192) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579116744491030) (lf 8120885321) (lf 1859763)) (node (node (lf 10805829785) (lf 131953475846196) (lf 10805829785) (lf 10805829785)) (lf 4094124085) (lf 122610245099679) (lf 3227907))) (node (node (node (lf 1122439) (lf 3408207) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 56629748359235) (lf 13282160192310947151912)) (node (node (lf 10268876947) (lf 12214902838) (lf 10268876947) (lf 10268876947)) (lf 3288703017) (lf 6375989319) (lf 62129856929871)) (node (node (lf 120409073868947) (lf 15302008932) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 104576584816600607743361050) (lf 17114833147)) (node (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 6778806307) (lf 3211535))) (node (node (node (lf 1679505) (lf 3457383) (lf 1679505) (lf 1679505)) (lf 1053944579064422562) (lf 127008023044291) (lf 138004616011947)) (node (node (lf 84023517546408279781031942) (lf 16644087928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 114912858317001) (lf 140203907735783)) (node (node (lf 14832345243) (lf 102264782405656) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 16980353243) (lf 14020088513050138345532)) (node (node (lf 99517413499043) (lf 138551887888456) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 7315693667) (lf 3490079))) (node (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (lf 11879686309) (lf 58829979639883) (lf 62129722712109)) (node (node (lf 18143619768341) (lf 14362402902) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608667668) (lf 1802388) (lf 7584211053)) (node (node (lf 86441664369572614550798358) (lf 119858042454056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178115550791936065562) (lf 69825364451407) (lf 140204578824415)) (node (node (lf 88858040197222780681601030) (lf 139652607492186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019321196298414) (lf 61029808365607) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 139654620758136) (lf 97318121824393) (lf 97318121824393)) (lf 11953940561512800755716) (lf 8121016361)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 13758980293) (lf 132507057823917)) (node (node (lf 50031738740763) (lf 12080783412) (lf 50031738740763) (lf 50031738740763)) (lf 101717107859607) (lf 189121771929624) (lf 2039992)) (node (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 9371950412022486253726) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3473751) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 56630151012419) (lf 59930565173291)) (node (node (lf 10537345173) (lf 14362001413) (lf 10537345173) (lf 10537345173)) (lf 132503030849709) (lf 14027448523) (lf 69826572574767)) (node (node (lf 1286173) (lf 15704662122) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 122610245001371) (lf 17114816747)) (node (node (lf 8338730055520019054755) (lf 128655343566906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 851282596235411612) (lf 7181459491) (lf 3326223))) (node (node (node (lf 918828892453732484) (lf 3391851) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234859) (lf 8486466157489704943750) (lf 131407411765419)) (node (node (lf 100615985504407) (lf 1187847) (lf 100615985504407) (lf 100615985504407)) (lf 12148170915) (lf 14027432137) (lf 140203773485287)) (node (node (lf 14832607389) (lf 125354526933016) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 14832853149) (lf 16980484285)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 6778560549) (lf 3277089))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 120410282221763) (lf 68727060930661)) (node (node (lf 2214797333) (lf 15301927012) (lf 2214797333) (lf 2214797333)) (lf 101716973625493) (lf 1761367) (lf 16175194289)) (node (node (lf 10671579287) (lf 131952670539816) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 12913148743045081579550) (lf 17114833137)) (node (node (lf 127004935774371) (lf 136354743648356) (lf 127004935774371) (lf 127004935774371)) (lf 4228358193) (lf 127008828350631) (lf 3178801))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 127005338427555) (lf 136354877866086) (lf 127005338427555) (lf 127005338427555)) (lf 1441184869865881632) (lf 127008761233574)) (node (node (lf 139273) (lf 3391869) (lf 139273) (lf 139273)) (lf 3288719399) (lf 129207314800843) (lf 110016382146554406048989228)) (node (node (lf 101715094462601) (lf 16107233392) (lf 101715094462601) (lf 101715094462601)) (lf 846776247694688404) (lf 122609976533143) (lf 1007715)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 14967038159) (lf 2072817))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (lf 828755251310133384) (lf 15369543875) (lf 8121000009)) (node (node (lf 12013723795) (lf 1187845) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 102815008792731) (lf 13422362641) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530070) (lf 51133398278219) (lf 8389615675)) (node (node (lf 3422904355) (lf 126456051843126) (lf 3422904355) (lf 3422904355)) (lf 8389107757) (lf 1810641) (lf 3178765))) (node (node (node (lf 368657) (lf 3277149) (lf 368657) (lf 368657)) (lf 102816082649251) (lf 118210990497987) (lf 109412288176133265261412394)) (node (node (lf 30238650343447) (lf 15301910628) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 14966972619) (lf 69826438291535)) (node (node (lf 4093911069) (lf 16912449553) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 1126021967331803290) (lf 16846119099)) (node (node (lf 55528894308389) (lf 117661166649416) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 15772475619) (lf 3211543))) (node (node (node (lf 385031) (lf 3342701) (lf 385031) (lf 385031)) (lf 7315234853) (lf 114362699792580) (lf 9224444023324234301610)) (node (node (lf 118209782145171) (lf 12080701492) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 5839151171) (lf 140203773452495)) (node (node (lf 4228128799) (lf 138548666662936) (lf 4228128799) (lf 4228128799)) (lf 1116994424628740248) (lf 16980353181) (lf 1720444884832075838)) (node (node (lf 8412526037914533249156) (lf 139652339056726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015911309471) (lf 129757741859012) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 136355146301546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624713411) (lf 8121016421)) (node (node (lf 1319057) (lf 3506557) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 1053962173398221003) (lf 139104127639781)) (node (node (lf 828750302635278484) (lf 17046683655) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579666835947542) (lf 14430027926) (lf 1666398938913718322)) (node (node (lf 2214830105) (lf 125356405981236) (lf 2214830105) (lf 2214830105)) (lf 9224218816401005428890) (lf 17114587295) (lf 3187075))) (node (node (node (lf 188423) (lf 3293509) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 15369609413) (lf 8121098281)) (node (node (lf 29139004497941) (lf 12080021509) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 5302214727) (lf 1957999)) (node (node (lf 102815008776339) (lf 14630469649) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 50033349713947) (lf 8255266907)) (node (node (lf 12013838499) (lf 138550679928886) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 6913040483) (lf 3293453))) (node (node (node (lf 9887797121271134814212) (lf 3424613) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 837765199746654370) (lf 127008023060679) (lf 138004750246123)) (node (node (lf 47832447049751) (lf 16107044869) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 16040845519) (lf 140203907735787)) (node (node (lf 10805813403) (lf 92369177608216) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 1567303803656044572) (lf 1711436586065690716)) (node (node (lf 95119098552483) (lf 128656283091016) (lf 95119098552483) (lf 95119098552483)) (lf 4228309039) (lf 15772442787) (lf 3195163))) (node (node (node (lf 9961593105864873607174) (lf 3342703) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11611234469) (lf 1663051) (lf 62129722712165)) (node (node (lf 7896026202252887867526) (lf 13422362631) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11363464596172608782356) (lf 14832672917) (lf 9372026984762097385646)) (node (node (lf 4228112407) (lf 102265856147496) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665770) (lf 52232909938767) (lf 17114718431)) (node (node (lf 30239321546787) (lf 131956025983066) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833775) (lf 129757741613220) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 138554572243056) (lf 26940786663461) (lf 26940786663461)) (lf 1017924579749298371) (lf 7584145481)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 7315529805) (lf 139104127639725)) (node (node (lf 1269787) (lf 11274616849) (lf 1269787) (lf 1269787)) (lf 105015777091763) (lf 5839069209) (lf 16779067570)) (node (node (lf 10805813401) (lf 136351522422836) (lf 10805813401) (lf 10805813401)) (lf 8389107771) (lf 140202699612367) (lf 3252619))) (node (node (node (lf 1237127) (lf 3490127) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 47834058006599) (lf 13282196226605658472488)) (node (node (lf 10537312403) (lf 12482723845) (lf 10537312403) (lf 10537312403)) (lf 7583703085) (lf 7449731143) (lf 62129856929839)) (node (node (lf 837756402579759250) (lf 15435874321) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825655849) (lf 104576584825607806998102042) (lf 16980599019)) (node (node (lf 15235080355) (lf 119859250413626) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 7181492323) (lf 3244303))) (node (node (node (lf 1417373) (lf 3178857) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 127008023109831) (lf 130307900137643)) (node (node (lf 87421443301523) (lf 16912449541) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 14027448521) (lf 132507192058063)) (node (node (lf 10805813397) (lf 109961363914776) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 14832853149) (lf 14020088513050138345532)) (node (node (lf 125905692565667) (lf 139651399532616) (lf 125905692565667) (lf 125905692565667)) (lf 8523341855) (lf 6778806309) (lf 3522847))) (node (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (lf 12685025453) (lf 58829979607107) (lf 68726792478821)) (node (node (lf 1677910037) (lf 14630469639) (lf 1677910037) (lf 1677910037)) (lf 101716973740181) (lf 1605780) (lf 62129856946225)) (node (node (lf 10805829787) (lf 125355600674856) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 69825364451359) (lf 140203773386943)) (node (node (lf 88859811084653856798556166) (lf 126459138850916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019321196298398) (lf 13208364209366475784230) (lf 3244331)))) (node (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 101716168335497) (lf 139654889193596) (lf 101716168335497) (lf 101716168335497)) (lf 13490495683) (lf 6912811049)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 14832738507) (lf 139104396091597)) (node (node (lf 50031738707987) (lf 12214255633) (lf 50031738707987) (lf 50031738707987)) (lf 105015642841255) (lf 1794139) (lf 2056315)) (node (node (lf 2885984291) (lf 109963377180726) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 14967087313) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 3178841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361732267) (lf 56630687883331) (lf 58830516477995)) (node (node (lf 12147957909) (lf 14362386518) (lf 12147957909) (lf 12147957909)) (lf 132503030849705) (lf 14027448519) (lf 69826438324327)) (node (node (lf 2214830107) (lf 16107044881) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 1126021967399051466) (lf 17114816731)) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (lf 1135011022429913260) (lf 15504023779) (lf 3195157))) (node (node (node (lf 253969) (lf 3457387) (lf 253969) (lf 253969)) (lf 3288703013) (lf 1646665) (lf 129207851638955)) (node (node (lf 118208171548823) (lf 1187975) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 16174948557) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 126454038577176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 1810637) (lf 1139548160517701820)) (node (node (lf 125906229469349) (lf 128657222615126) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 13134568224772871192612) (lf 3293473))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 3825410069) (lf 15435874311) (lf 3825410069) (lf 3825410069)) (lf 103915996881045) (lf 6376054867) (lf 16175177937)) (node (node (lf 12819095707) (lf 136350717116456) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 14967070935) (lf 2089213)) (node (node (lf 100617059377319) (lf 138553766936676) (lf 100617059377319) (lf 100617059377319)) (lf 4094042145) (lf 131407143297191) (lf 3211569))))) (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 138553901154406) (lf 127005875298467) (lf 127005875298467)) (lf 5033746499) (lf 130857387475110)) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (lf 4228259887) (lf 129207314768067) (lf 132507057873125)) (node (node (lf 88520954912905) (lf 16643981319) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 14899929286) (lf 1007667)) (node (node (lf 8191210140627843104918) (lf 109963242962996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227824150620029098) (lf 17114587351) (lf 2040049))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (lf 828759099802173576) (lf 13758963909) (lf 8120999977)) (node (node (lf 801725406134829203) (lf 1187973) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040452263) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 120407194837147) (lf 13422960712) (lf 120407194837147) (lf 120407194837147)) (lf 828762948696850582) (lf 51133398278171) (lf 8523833451)) (node (node (lf 6644129827) (lf 128655075131446) (lf 6644129827) (lf 6644129827)) (lf 8389107741) (lf 1810593) (lf 3195149))) (node (node (node (lf 630801) (lf 3318163) (lf 630801) (lf 630801)) (lf 129204361715875) (lf 127007083520195) (lf 109412288167125515646877738)) (node (node (lf 47830836387863) (lf 15435874309) (lf 47830836387863) (lf 47830836387863)) (lf 3691421747) (lf 16040714443) (lf 69826438291503)) (node (node (lf 6241394717) (lf 16912621692) (lf 6241394717) (lf 6241394717)) (lf 3825541145) (lf 1810525) (lf 9372081034554964132026)) (node (node (lf 55528894341157) (lf 119860189937736) (lf 55528894341157) (lf 55528894341157)) (lf 4228341815) (lf 15504007363) (lf 3227927))) (node (node (node (lf 647175) (lf 3162479) (lf 647175) (lf 647175)) (lf 7315365933) (lf 110514207752328) (lf 9224435015574619766954)) (node (node (lf 118209782210711) (lf 12214255623) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 5839151123) (lf 140203773452463)) (node (node (lf 6375612447) (lf 139648178307096) (lf 6375612447) (lf 6375612447)) (lf 1116994424628641944) (lf 16980353229) (lf 1720444884831944766)) (node (node (lf 8412526040113556504708) (lf 125358956118106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866551) (lf 129757741858980) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 138554169589866) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15235326147) (lf 6913040457)) (node (node (lf 1450129) (lf 3539325) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 1053962173263995074) (lf 130307900350669)) (node (node (lf 828746454143238280) (lf 17046757502) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437233557518980268054) (lf 122060220711062) (lf 2056419)) (node (node (lf 10625473221738958618640) (lf 126455917625396) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9224227823600260169882) (lf 122610245099727) (lf 3195139))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 8412634141899923931268) (lf 7583899689)) (node (node (lf 10182728842672787832836) (lf 12080685108) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288719401) (lf 6375989323) (lf 62129856929895)) (node (node (lf 120407194820755) (lf 14630920282) (lf 120407194820755) (lf 120407194820755)) (lf 3825655861) (lf 104576584825608357357961290) (lf 8255266875)) (node (node (lf 15235063971) (lf 139650191573046) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 7181475939) (lf 3326221))) (node (node (node (lf 1286289) (lf 3408231) (lf 1286289) (lf 1286289)) (lf 1053937981860438178) (lf 118211393151171) (lf 131407546245323)) (node (node (lf 84022336846697872777953286) (lf 16107217008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 1712209) (lf 132507192090831)) (node (node (lf 10537361557) (lf 98966247473176) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 1810651) (lf 1711436586065690684)) (node (node (lf 99517145063587) (lf 131954818023496) (lf 99517145063587) (lf 99517145063587)) (lf 4228309023) (lf 8634112179769926238370) (lf 3277083))) (node (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (lf 12684992683) (lf 58829979623499) (lf 68727060930667)) (node (node (lf 7896026205551422750854) (lf 13422878792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363446580124630417428) (lf 1802436) (lf 9372022478413690945710)) (node (node (lf 6375596055) (lf 109962437656616) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 17114718399)) (node (node (lf 56628540153895) (lf 136354072559706) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833759) (lf 1892455) (lf 3375401)))) (node (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 139654083887216) (lf 3288670245) (lf 3288670245)) (lf 1613893) (lf 7584145449)) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 7315628109) (lf 139104396091621)) (node (node (lf 32437673631771) (lf 11275477032) (lf 32437673631771) (lf 32437673631771)) (lf 105015777091751) (lf 8120885273) (lf 2039929)) (node (node (lf 725166411895472272) (lf 138550545711156) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 140202699579599) (lf 3293443))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 56630151028807) (lf 1925227)) (node (node (lf 12147925139) (lf 13422362629) (lf 12147925139) (lf 12147925139)) (lf 7583703081) (lf 7449862223) (lf 69826572574823)) (node (node (lf 981871590655615122) (lf 15436226662) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655833) (lf 122610379350219) (lf 16980599003)) (node (node (lf 12013887651) (lf 125356808634426) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 6913024067) (lf 3260687))) (node (node (node (lf 1679517) (lf 3211625) (lf 1679517) (lf 1679517)) (lf 3288703019) (lf 7896134315035445444742) (lf 131407411962059)) (node (node (lf 100615582834835) (lf 17046683653) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 12684861589) (lf 117657945423896) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 14832853197) (lf 16980599021)) (node (node (lf 125906229436579) (lf 119861129461846) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 59930162520101) (lf 3178785))) (node (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (lf 15906250925) (lf 113813212455107) (lf 68726792478797)) (node (node (lf 2214797335) (lf 14630838362) (lf 2214797335) (lf 2214797335)) (lf 103916265447589) (lf 14765555860) (lf 13577312605488510795824)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 69825364418639) (lf 1148555359906676926)) (node (node (lf 96218610196643) (lf 128658162139236) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 131407143526599) (lf 3309867)))) (node (node (node (node (lf 172037) (lf 3375425) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 125907571876035) (lf 8121098341)) (node (node (lf 10403094675) (lf 57349) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 15906480331) (lf 139104396091565)) (node (node (lf 10404224882845128286226) (lf 12215001142) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642841239) (lf 52233044189267) (lf 8523849851)) (node (node (lf 6644080675) (lf 117659958689846) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 1827037) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 3359067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 56630687948871) (lf 109412288176133265261609034)) (node (node (lf 12147990677) (lf 14630469637) (lf 12147990677) (lf 12147990677)) (lf 132503030833321) (lf 14966989007) (lf 61030076833871)) (node (node (lf 1946378261) (lf 16107315312) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 999920078253801626) (lf 17114816699)) (node (node (lf 29139809902627) (lf 136351925076026) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913244) (lf 15772459235) (lf 3227925))) (node (node (node (lf 385041) (lf 3506539) (lf 385041) (lf 385041)) (lf 4094042157) (lf 114912455614661) (lf 9224444023324234498250)) (node (node (lf 118209782161559) (lf 10200743943) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 16174948553) (lf 131407411994799)) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 2072797) (lf 2089087)) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672815) (lf 130307497681093) (lf 3178789))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 84626873552489231146975240) (lf 15436144742) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 846777897163571364) (lf 6376054807) (lf 16175177905)) (node (node (lf 14966579355) (lf 138549740404776) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 14967070927) (lf 2089209)) (node (node (lf 127005338443943) (lf 139653278580836) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969646010416) (lf 130857387704518) (lf 3244337))))) (node (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 139653412798566) (lf 127005875364007) (lf 127005875364007)) (lf 97322144410151951708749891) (lf 1071983720075411622)) (node (node (lf 401425) (lf 3441021) (lf 401425) (lf 401425)) (lf 7449485359) (lf 981897982156300482) (lf 132507057873101)) (node (node (lf 101715094446217) (lf 16644104312) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 122060220711062) (lf 811059)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 14967038111) (lf 139654890193136))) (node (node (node (lf 1351813) (lf 3490115) (lf 1351813) (lf 1351813)) (lf 828759099802157192) (lf 125907840344261) (lf 6778593321)) (node (node (lf 1220629) (lf 10200743941) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 102814874558611) (lf 14362001425) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 52232909905995) (lf 8523833435)) (node (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 122060556337312) (lf 3244301))) (node (node (node (lf 368669) (lf 3342687) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 118211393167559) (lf 109412288176132714901618730)) (node (node (lf 47832447000599) (lf 15436128358) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 6241361941) (lf 17046683665) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 68725718605901) (lf 2072701)) (node (node (lf 88253503491431971867082756) (lf 125357748158536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 15504007331) (lf 3424537))) (node (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (lf 90673421238059478307651620) (lf 114362699792520) (lf 9224444022773874507946)) (node (node (lf 6715326495144419672198) (lf 12214919222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 6107586627) (lf 8855513644349823500462)) (node (node (lf 4228112411) (lf 98967321215016) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 16980353181) (lf 1720444884026638398)) (node (node (lf 8412526040113757855876) (lf 126458467762266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866543) (lf 125909249589412) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 139653681234026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 6913040425)) (node (node (lf 1712273) (lf 3359103) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 6241755211) (lf 130307900350637)) (node (node (lf 828750302635278472) (lf 10200743953) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579666835849238) (lf 122060220711062) (lf 2056371)) (node (node (lf 10805829789) (lf 128654940913716) (lf 10805829789) (lf 10805829789)) (lf 1548349) (lf 140202699612375) (lf 3219847))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 1630279) (lf 8120770601)) (node (node (lf 99516071190675) (lf 12214255621) (lf 99516071190675) (lf 99516071190675)) (lf 7583703087) (lf 7449731147) (lf 69826572574827)) (node (node (lf 120409073901723) (lf 15301640209) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 104576584825608357357961242) (lf 8255135803)) (node (node (lf 11476983971) (lf 109963645616186) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 6778806339) (lf 3162383))) (node (node (node (lf 1417361) (lf 3424615) (lf 1417361) (lf 1417361)) (lf 1053944579064430763) (lf 127007486173379) (lf 131407546245291)) (node (node (lf 84023517438318590189256710) (lf 16643981317) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 62127843434569) (lf 132507192090799)) (node (node (lf 12684861595) (lf 100065759117336) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 14832853197) (lf 1711436586065559612)) (node (node (lf 125905424130211) (lf 136352864600136) (lf 125905424130211) (lf 125905424130211)) (lf 8523341879) (lf 1876069) (lf 3408159))) (node (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (lf 15906218155) (lf 58829174300739) (lf 62129722712141)) (node (node (lf 1253401) (lf 14362001415) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 14765555860) (lf 1974385)) (node (node (lf 6375858207) (lf 117659019165736) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550600218) (lf 52232909938719) (lf 17114587327)) (node (node (lf 56628540137507) (lf 138553095848026) (lf 56628540137507) (lf 56628540137507)) (lf 860289795624386718) (lf 7449927719) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3440955) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 138555109113976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11953832472922519257092) (lf 8121016393)) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 14027432139) (lf 132507057823949)) (node (node (lf 50031738724379) (lf 12080021521) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 8120770585) (lf 991289)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 140202699579551) (lf 3326211))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (lf 96218878664867) (lf 56630687899719) (lf 61030211084331)) (node (node (lf 99516339658901) (lf 13422862408) (lf 99516339658901) (lf 99516339658901)) (lf 91882494582086001678942224) (lf 100949364644900102929465414) (lf 69826572574799)) (node (node (lf 981886983818403986) (lf 15704342545) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639543) (lf 121510733373595) (lf 16980598971)) (node (node (lf 15235113123) (lf 126456320278586) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 7181459523) (lf 3293455))) (node (node (node (lf 1679533) (lf 3359083) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 8486430125394151096454) (lf 131407411962027)) (node (node (lf 118207768879251) (lf 17046741118) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 16174948559) (lf 140203907735759)) (node (node (lf 14832345237) (lf 119856968712216) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 16980353243) (lf 16980484317)) (node (node (lf 99517413531813) (lf 125358687682646) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 7315693605) (lf 3211553))) (node (node (node (lf 1695879) (lf 3539315) (lf 1695879) (lf 1695879)) (lf 12684992677) (lf 129206509478091) (lf 68726792478765)) (node (node (lf 3825410071) (lf 15301640199) (lf 3825410071) (lf 3825410071)) (lf 103916265447573) (lf 14765555860) (lf 16175194349)) (node (node (lf 12819112095) (lf 128654135607336) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 69825364418591) (lf 17114833145)) (node (node (lf 100616656707747) (lf 131956697071716) (lf 100616656707747) (lf 100616656707747)) (lf 1144019320927797406) (lf 131407143526567) (lf 3522861)))) (node (node (node (node (lf 303109) (lf 3408193) (lf 303109) (lf 303109)) (lf 828759099802173604) (lf 13758931139) (lf 7584129097)) (node (node (lf 12013707411) (lf 1105925) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 14027432133) (lf 139104127590605)) (node (node (lf 10404368998033204142098) (lf 12482723857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 52233044189259) (lf 8389615723)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (lf 4094074925) (lf 1827025) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3391835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204227498147) (lf 98531217785703672605851654) (lf 109412288176133265261609002)) (node (node (lf 6641530511650192507012) (lf 14630821978) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 797232803100295312) (lf 16040730831) (lf 69826438324303)) (node (node (lf 6241361947) (lf 16643981329) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 1126021967399051418) (lf 16846250203)) (node (node (lf 55528894275619) (lf 138550948364346) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 15369789635) (lf 3277077))) (node (node (node (lf 647185) (lf 3178861) (lf 647185) (lf 647185)) (lf 7315267629) (lf 110514274869385) (lf 9224444023324234498218)) (node (node (lf 100615985488019) (lf 11274616839) (lf 100615985488019) (lf 100615985488019)) (lf 12282388643) (lf 8855378520966094717072) (lf 140203773485263)) (node (node (lf 2214846491) (lf 131951596797976) (lf 2214846491) (lf 2214846491)) (lf 833265998702641304) (lf 1810589) (lf 69826438225983)) (node (node (lf 6641602578041397330052) (lf 136353804124246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672799) (lf 125909316706469) (lf 3195173))) (node (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 101715094462613) (lf 15704342535) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 52232641470487) (lf 16174948529)) (node (node (lf 12819095703) (lf 139649252048936) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 17114587355) (lf 2089201)) (node (node (lf 127005875314855) (lf 128658296356966) (lf 127005875314855) (lf 127005875314855)) (lf 1441185969646010400) (lf 130857387704486) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p2477628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cfe04780890c4a11a42148930967b022c044832b06620ce448c8911167702ec0884b3990061d3a59bc8030ec12c4e04780890c462c4a59acb0b0d6a24e449a874114b12cce045808901ba0d540874b31858a0ba258cc08b01120cac19b834916322472597c36101760d9232bc65707192c2e3928b0a965b112c49a4b2b811e0224594c44b08cd2c9e1e78aa5164b0c24591c895164321ec4074b1f90f6213a58ec08b01120cac1a18b189637170c32e4b19922203740874a6b91b622942e28a6a962f022c044832b0692043c4884b1583860bc2589c46912492c46045808900da236c07480ed069a0442587c6ab0e012c36046808906a62bb2585c6af0ec12c261028606960f081430145cd8b9a1c4a582c89b10470ffc3cfc79f10452c0e166830a9603138c3c44aff818e2bf61e2830a95f7105427a4af98e3e19cc3a64af786560f3c187478d90fe1e323d8c7b100d52bd6162830a957b1c9435d8abc95e70e441ff4af1867e0b1c1c882e88f471e8c025478b92921abc49e47898f161e22434c3a10e9d0ef603586c70f6e211443443bb877a014c1dd4aef8146039a576c1ff04491286250849f0bc52bae36a82030bfd2ba64fc86ef0c3e287c22589ce95bf114c56f485790ae2ba44b68621138d2ba6316861f12e5215e42b89f695cf16ec2f34857939a189c4bc47538ea622043d0885710e218f4293870a95cb11242fe4ae38e4e1d92570c1f706492b7e36985fc95bb16742784ad7885213da55fc8c90ce6230255ec3cf0ec52ac62d481e90bfd2ab621484f2952313c42ce850891a7170c2fe48a78e96200e54988808003233c000879b86561c62000c8cf0e3200044538a911156007c00e835506ba22bc45482c505da200c3cd881f0f021e143be88d3119623541d082b5079e0ff2552c3cf0ec92a8643d88369523000445388a186b61c6244fc4dd150d211e2de87128fdb076c2de87b98d0a17923cec8470f3301ac3cc87b88f270e641b643f98e22197a10bc40908ad05ae361876080331cfc389400181ea00045488abc800303bc06088a3003222e4000871b153e235455687290e3a1c9c39288b311a622f44648557026204a427880bf0d2203de1d7875a81a31a5c02c40018002030445c88cf0a2e2afc45a401b8d0a1c02000caa5115e22e407b80c1000222743ce816b01a21f143c987b315ae0f0c55888ab114222741e883c900d622cc25482dd113e0c8c0f483531152006c3d0888f15421d8435b87851195006e00f801d00361fb4400821707f20bc23cec79d153e23523cec79d15b70d3c38c4aa5917203dc07a80c1154a0f3c56b4ad994721d3a552caa515af1df446a4aa5954a1e7645587810f0a234c3ce88ca954b2a54454878511960ad4200881d0f42223c552862d11692a4628a8a91119d2b5621485e28d3b1a6c34e4a3994722012569c1ff0bfd2ade16e83e5156d2af606388af0182007c00e851509fa03dc46787810f0a1df455e88d3119623541e183c9156222cc45582dd07420c8c1788353100622a43cd82b5103e100a55ec7810f0a1df446988cb11aa1d9444787a1103a0ffc20083a1056a2af44554ad1889617f2567c2a300fd2b3640f8acb910a200a564c57b0a111a7634e8058954b2a943b288c50ad22b1e225850c958b1aec2f94ac38ab62b0621284ec9017202c448881c957f142c284844b0b3a231427684290c1623023e4c7f910fa1f2255eca9511512aee0c183f695731d9425a8762956f1cf41c347cb90fe1f2a55ac6b70ec11e7600f801d07420bc44008803100a1e843cd879d111e207c443876307fa1bcc3a64ab388560162558c2d5069e0c8a557c3930e9d2ab638d871d0e4e234c45e85510af614fa555c6a100b12aa640087a1111e1d82553c88511052a963c287630d6a232a551c5870a112a862b48508953f16142844a9d8d5617fa54dc4850a852a662a6853e90131e7c4044a9785aa0d2c1924a9586b21c62549c891111d2a463be878111aa1c744694a8f90f21fa2546c36b10271e84409489f85ba0ca4451889f07c60f8403f4a8b803e00741764a898896142a543c42908d12a16225860295070b1c1cc82e8950302d42784a7f858a223c44a87a10f3a200440e880f05d60ffc078830a94fb0a041184a7b8bce1794252869900b129b62648a6c94f31b94264807e94ef09243334a758b5a19ac31f4a738b5a19cc31e4a718b5a19cc520863d14df2204448885694db0a9c03f4a6b8b8e005a534c49d04de0162533c5c10e252146437885094cb06ec2f44a6387d2165c3ba4a61870e060c29f4a5f826214fa52ec0c70615296e0f6830894b3170c3894a5787661a4252ac65f0cce09ec24e805894a70a8c0dc47b18f621e96025878f8f1e1e923c4c789001129462e484850cc9293e004804b0f1221f43d14a4d9122202a525c41f09d91a4e20584ec8d231a4c34880589493120c2c9c5930a75291e3888a32948b0f643b14a438cf229061d0874c947f112c2824a3d801201ac3c6887f0f6128ee3d8806a94731e744434a37881a102c32e4a3581ba142a519c1ff0c0528c621184f2945f02ec2794a2d83b6179a515c98d0c222642514c34712d1289e05e80bb00b22444512c3351239288e4cd85111339288619b833f1301287e50f89f9140618245084a1f943e27cc30889f6943f182c50ec61d1401) (ReplayFast.packedGroup 6 0x2d2a513c5c50bc500960128a2694e31c7c53843f98e820fe25c5c5bd17792b162d98ac48ac700dc2b14aeb85be2e2a53cc5c715d5291601b8a78819f00ac06742b7810e0ada0c6c085031902b600e80ac887f1ca452241c7803e071a0e4c01f0391033601580cc83e700b40f941f1805a07c220bc02f087d0086010841694931cfc5244419804210625e7c71d14812bbe38e876294e71c7c5394a7d811a2f3a10bc037042d29b60198aee88b300dc22c4455806e115222bc03708ad00fe018803e94c71cf453144df811e137a05fc025017d0afe04682be832b022c0ca403b806200ea01ec0310079294612a8a7c858300dc53640e78066039a074c03301d103ae01980ea841b00d41064209806a0822076c03301d9079e04682c0804f009c0f3420f806a083a105c035041510b639f8a50805300a421641e5804e07920f0c02703c1078e01381e283bf009c0ef4b7389322dca5e7c26905812f3616e8b8e9797015c1e04bc988a6181a5e3c4830b861b6c32e486f8072119a42dc86f10b52f162a285690b4d2f0e01c811097830ba4402c87b100921664428858977f112c2314bbd8d1a197424c85e2977705f41c34bb98d0e1a2402c4bb784820e123d7c7af00d52ed6137824c97670ea43a74bb185260a441844baf81560ea41754bad828e0baa3d5c04b108a1eaa5d5c71f175319b43a64ba79616200c5a84ba58e3a1d323c6c78d001120ae422882a8f1f012c3c787fa87f30fe41c24ba3850a0a0c1844ba1848e0e125cfc0a705d52e760d881af0709136626c85a697371aec3b04b9984920e125cbc58f0ee9109e21385e2972b0e341c2814f14a9034634c80d097271c7c53a4b918e7e197a5c7c1ff06412e3616683d906d92e2e10283289713015402986a287e705fc0c1850887e30fcc03c83f08aef15dc3b24b078b8e2c1a2b1c3e314d915862b0856300b12e1e1c989b8970b0ccc5c1c2cd078a0c22439c8730e152e060e785e4959f00d45674b7f804a00a42794b7d84e60ee25bdc2c7058a26625bcc17f0a1d2dde2d585ad13fd2dd6238846d045a1ec23d7c87d0f5d2dce205848890cb21f44324b71858e0ba25b7c2c514b92db638f86730e952dae38e874a96d315145574b6385ba1c4a425c87b10951f1e43d87c696c30f3c59e4b5f86be1c6259ec2c510d20cb459a401b803624c259ac88716572c8418548d98c1623644984b1d8e4a1d8a58bc65b07192c4e2dd8b1185aa1c4a57bc54d02dd20de2a8816f8aba05ba407c33f16322c420b7c16f125a151440788371281203e4988785101e24f4494861f0c122caa41bc08f011624b44a2872102de24c404485451626188c30e860b09d6249449e893508ce1dfc217844b129224a42b684e1111e1d2c443887b106e140428a80c102122442447c08f011a19a433987010d9224e2407c4e1128a1c84498804f00a21e143be893d0d52252433c856d0e962204448883d111e14b43b28761161611ac1e486ab0d6a24e449089350e822c6a3d0c1f90bfd05be59a855d125a251439087a10b3a15140b78941101e236449a4883910a220c43448d98c2e2c5a427c0bb0fd1203e4a089450a0a14242258925101e213c48c480f8a0a112c4928509018221a4443887b101e236428b891101ba24741e78af491b32cf458e891c909f03042dd89451282213c3178914909f023404481db0bca089c1108669069607a43a5891d110e2c8457b47e98a2e24420b7c7850a121414217893d0e422d7c490816f10d22d4448c89390f670b5c5b3416f818224f4390816f0f362d820b7c8811122223c49e875d0e422364040891d05ba2d8c49a86b50ec61d840b783d10ae201ac3d988790fd2213c49c8b678b7a2d963a08712909f1ad4444886f10b6221c43d884f0cda16cc562863f033e18540f84b6385ba01bc03885bb0e261c643a083190dd217fa5b0c8811122223c443887b101e0f3c187876303d21aac35786b5127224d42de85fe96bf03041e48aaf110e220443d8891101e223c3b186ab0d5e1ad449c89350b7a17fc38c81e906560c64187891c8f431e8459ac9490efa1dfc4a08b6312791e8649689290aba251439085450ada2d844a08785127a2cd44408891111e1d9458583c9127224843a087a116bd2cd62ae8b6112821e1449e8945125a1c842a28aaf0e9e2d4459a892096c32d844944b35871e24e43a08b5e8f430e3c494856d0eba13844a28721009e01343a78881112220f4447852f0ec2044c54389250a2225043c2893d077e1e8416e8b3496c718a458b4b5f925224b42b6875d09c215744a287210a8a2d7c4498885110620fc29781130f4221a448c8adb12822d86543851112492d7e49689450e4201bc036804f009a1d9455283c30792247449082dd070a0e1c09a8011108e0932596c08f01121844596846690db21bc4364b11962224625aec5bb14592d6e1e4876296b31ecc0354b5796460c2a5aac06d11b602ec05a80e696a70b5c3894b49969224d25a8c71f0cda1d2a5a7c81f07fd2d36537863e9697108c2f14b498b7624c25a3c08b01120d6c59d4b458cd217925a1c72307321d3a58bca8712492c4619b8349162e247448880d501762c42557c723155d2a1e0478089150d1e8648e89490e3a01bc03683f7154a223c3d088810e9e0e3c1d08393123224845a0c2d7070d2cae49a8b2b1249)) (q (ReplayFast.packedGroup 6 0x30406e88951656269a65bc56d196627aa65aca110c32280428a8a3f13b932ce2a68c60983f1ca41e48765112a226c402879f18360d043158c1e98370e4460d4c1f983e28421cdc39b196319f43a64caf83da2fca656c5c30e661a2c4424cab89da32a620584990051329e05384f4994b155c2784ca38aae3182650c0b909e12eb63998bac8fb31f640c64c6d858e151429084f106da029c6364c9f900a0baa64ecab90ec606f40b4828d14761abc6394c9b954e203264cca391685325e51c82ea992b2a9c6274c8d8a1213c404d8c8c9927029c6384c918792303e1c88c0e991f0e3c1754c8d89e213b463d80bf081214fc29e80550e7e322e260848898ff31fc29d4c898852321e34285e28f7b1ef40564c85941616b44fc4c1f8722307a641c2df1903172c3894c7f82fa15023ecc7a90fb131f6103860698f7053404e80be98f3053427a4397858e0e5a63bc1ed14012eb6345875a872f0e5c5d64c75892a1e92639c7f1046509661cd874d04b20daa606c2cd18190dbe1b5836f05a6047a41ec9190016003c006883c910b22143894c718a8a13c2637c2c718792a36163839916861d3424a8a8d18d604fc0a3836d18db0bac402881698d7152c3cb884298d300344224a8d858e2a32633c6bb1405319606e83230a160c9c16f82e109da102401a4c63885217aa630c42909d9317e0de8a4e98bb108c2764a8d872a0964546880098b716b44c74c5993221ad44c64c57931e1abc4c84c558b6216bc3c64c538b7a1792628c1af0495313e4068893061630bc3b24c4d878a26b2625c2df05c221023e2c20508a63102067c30b17621f140674b33923a24445998928989327dc35789f4988f16dc3e94c45959a0baa621c5cb047e2e42620c00f001600d23dcc5bb0f7130fe2dd85e4987b0bac61dc0a709e130e62618b72986f09dc0ef4c358d9217f2619c6af087d0e56163839498631ad421f4c2f8ad203042844c2d984a20a4274c4e90f2130ae49988fb0f6130a631789c6984f03742844c258b6e308e273882898430e441754c1f95e208541fe4c1d8bce178c13c81de983725ec6078a1098330ad41fe4c1781ba0c8a1cac395182b07041744c1389d2139c08c8a3c98231e7c44d4c0f856a0cec1fe4c0d87b20c2a605c32d05d530262d986bb1052224c3b04c0789921152602c5bb0bf9300e2118412980316ec2f14bff8e220c8a496c11b149d206e496800f0016003440d4bfd856a21ca5fdcbfb023920be394872f13e11f163e28b588957241c20bc8291125002601784ab082e00244174bfb8f9628ea5fcc347067e259a43dc39110f52fde394872713652fd6394890c97e70b341844bf18b2a165c0074bef897a131c2334bed97b210442854beb878a0e4c1fe4be984922e525f3c9a50ce626825f2c9fd0c4a25fa5f1c0d100b210ac2f44be185420a940dc4bdf8406181a5eec2491772197a5edcbb90cb92f6601b80330a152f5e390871f13d124364868bd587921d925e9ca0f0ce627f253ec6ad0c792436552899891af235c504867313ed241e1ec87649207172c47ec2d90e2523e6391871d138123d62e4871291e3060407648ed8b8a17f2473c6210c5627e2471c2d90e2606b417e403f811200fa46dc8db12d20cd44a548db868a0ccc4a748d78cda19e44fa48d192ae031c4cf48cd802a06d42438666918f13cc0ab84ec91870b6c38948bf81c60c8a45dc7210e4626ca45bc40b083e2242458c679131522b61cc87230cf221fc51c874c914b00dc01a86069123197443b86a890eb06a443a48858b7a197c2f281b510e921fe0e18a8290fb0c0417f827703c114d6242847d0a6a00a4276487b858e0cec0e182e890f30f1419983fc90ef1974137866690eb09ac0ef4873859a0f1419981ed061221c640583fc802f233400b4867917621c2424c8b110cd211646888489083235c422483f916e210241ec8ad107d20ce463883c9063230c419481b917e20c2018c8a51035008e011803080ff0a5453e403f804600fa01dc023007500f6011803c801f003c03f400d801a01fa005c00b00fd005e481801690e323c400b486791ce005a424c907002d21164868016908323b400b483f91c6005a41ec8fd002d20ce47c8016906323d400b481b91b6005a03ac075002d01ce0398016806f00dc00b4035806a005a018c031002d01de03b8016806700cc00b404b9036012a004c81b001101ae422806a8f2b21143ca47db908a1f6a3d4c8670f511e5e43387968f2321e43c847e190f21f823e2c8790f891ef643c87bc8fe321fc3f847df90fe1f7a3ddc87f0f751fbe43e87ee8fcb21f43f247c190fa1f023e9c87b0fa520a64428872904f221441f4815910a20523e8c8910fa12096448883c84cf20941334171904a05c240cc825103112de42484b68f6f21243db47b590921ed23fbc84910811c2e43b870a8fa721d438547d190e21c2a25bc833096d1f3e41884b6880f20a420347b7904e101a133c7f704cd05c63e981708f6b1f440b847ad8f9e05c2035c7b700d51ea63da806a80971eb402547a78f4e012a3cbc7a9009500263cb80088f2b1e5400447918f2200225e8c611127a233430c897903b6185c4e684290bce16fc48185c1002e02d427a8711060605642f5827b094e016253bc5cb0e8229da3a9c71f0ea529fe1978a7e972b1d045ca4bbd8b8a) (ReplayFast.packedGroup 6 0x35563b18ab91a4e0a1c51d4d538096218c3414d518baa1c1a6a7c0b5017a04d2674cce90a7d3536162832d061132be6578309061607b4063895a995f276465789b099c70acc3d84b7f96fe338a60ccb7f183133065bf8cc08d3f2dfc34f4ce796fe339a559cb7f156531965bf8c648f8b2dfc3e24c4196fe31025f1cb7f17c52f765bf8bdc97d32dfc5f4407596fe01d25edcb7f17b501ce5bf807280672dfc019407796fe01da01acb7f00692f665bf8bd8806f2dfc01b48a596fe22925f6cb7f17d903465bf80d08ac32dfc2b04b9596fe2e525dccb7f17711a765bf869c94d32dfc5344a7b96fe29ea02ccb7f00b129565bf8a548d232dfc3484a5796fe295a6a5c15902a20e226a4c4a50051351e0a985a69a8b144441f4d438e4e15b43b04d3d8f021e0c00b8d3d1089350624c84869a7f09cc0f34d3d96fe1c4401a80370c2234f2125c26b049534f630188329a77170c3034d3985fe0c0c1ac81e08c03170c36486009a6f06fc16482ec993332645414cfd8e82170c36e8cfc9a6b05e40744d338ada2c2a1cfc39f038a0bc2698c54510d134be072832887530ea405582f082d715d40b54d2d8d762c72695c7270ada1d92694c53b09961972693c16302ca1d92692c29903cd348e151820a9a430ff468fc74d051f2a9c40f4283851e0a0a0d0c1a103320ba2141c28307f9293e0498a4e9a3b031c1874c15873e305268dc39f05d2096e12d83fc9a33091c1c64d178f4e34563f081c89107220c40f4d13951e07ca688c2a707ed343e12383e7071934361d083cf058a0cb444a889b100a2c843cf82e90612342e1098d0987420ff2683c2c5065a0f34065830a98bf070462f4af3865a0f145794d058d5e2c72681c765157215e2680cc970e992e4e3578b9299631afc3d743df87be0c2c0b68764874f0e9c6584cff87be030c18541438802050c1fe4bb18d561d9a1eec3dd17621d8a67ec2470cbd33ee1e7830896b71ca45ad4cf98d922b4267bc71d10d133d626e846899e7060c0be838899e3061c2d34cef856a21e2676c727164d33ae3e8888099d3130c2a04ce78d1e1a3402c4ce581760bfa21ec05500a61a9a21dc43b087a28f2671c3b5076e0162670c1290a81337e26e846699bb102422c4cdb89c21f4a66cc26f0715335e1c3826d07193356144819f0461334e5a0838b053e2ed2668c1db0bc92cd61e782c5166a2f3a667c3a50316100a383c70705d114d639f879d0a9a31ec29f85350a81333639e83e50709332e2d882c90fa530d62e18c3499930e9c340874c998f05e40734cc586160a3c1864cc381520b2c1754ab389e213cc0ac8ab2998300340078032997b15c40b54cbb8d9217fa636c50b098e085a623c5170a26277a616c42b0bc52d162b88760955715b44eb4a8d813602fa456c783128520663c189088a1b1e0c4f743db8aba15344f741a58a1a06f44bc83c911be22a448983990e520b1c0d288ad11260f6c3b18ab90d561abc35a897712ea20644438881100a204c1b5836d02d21ea403587bf0fea221454182ef012a04f419e80ac910b066c12b82329033170c46f88a912260e64394874d103219a433c897112e61cfc44241a59152244c1cc8729058e1d9444a8893100a2a9c40a8b430e9a0e6c1b5836d027e19ec33c8c6b0f2e1eac29287bf0fc61f4c0d281c915060bbc07d8aaa90ff18744b943958af6309a0cec19d039106f6286887f037a0f2419d8394915b0e6439482c7154e20545a1874d073620641b6867b027e31aa1caca8d115a0e52546c2c715162b2c40f8cba915b22b41cc8729125e18544998cbb1042207c2dd8805154e2a0c3a681bb16890e565468cbd111906f643f83c9067624ec465890107321ca41638c2d110e2204402881315262a0c175839506d60db43b18ab9037a029c04a8169051a2d6403587910f3a1fd44f582330a52311a616c93b11962a361cc8729168631b4546487f8fb60e6439482c71202232c49d83c90eca22544498aa7102a2d0c3a6825906d60db419d813f092a1eac43087a7100a0b1c43f8a830d0606f431c8c2d18d520662b9857107321ca41638b43073614842a3854906da1e9440c8a3b11360f6a65fc881104a14b265cc81911192aae08d8117015914362868aab0f0225f2656c5ad0fa52aae2868729058e32b43c089091286284c1e4839106762aaa65bc40900511e762a684f08af31e742bc4cad8a1a1e043ed8a12993b103c26084548fb70cec65b450d8e5214344be897b12f22fe41e487db0ec61aac35786b512ee25d430e8cad12e51f6e1c882c7112a224c44d8805102a1e7c57882eb0c3a0dac1b683ff0336095c09e815f01f207240c687db0fc530662c3858318812aae64e8c1887b71ca41ed86b90ec51a7e34f8aaa996b15742784c1b8b762b42286c729058e143419d8cb9183618ac482893f079232d265ec79f19770f2460c4cb98676306c65bc7290792306460fcc110ec9306e508887b8c5e2732286cc1f0f0e14341e4887b1596207c60d487b8a1a0f243948cb70d561abc35a887a996f1d8c44d879f183718ac60d487b8c56282c501887b195a27e265acc1b07223276410881f103a201440a8a93072a2dc41b68c9d06d530661c88c1896571574630450d8ad232d44af8a11068218944fb83c90ad21ca41638619140216ec65b89dd15a2112c355850d0ec6))) (q (q (ReplayFast.packedGroup 6 0xb1c48c8af7109e13c2018c02512821fa45968945004a250400d89210e462bdc047808b0b4e15a4018889517aa363c4a44031806224740128941101e2cb44a2801b12420e4c0458089100a0134088862f06a22452018c0251282203c5968945003624841c9808b01120f14166803117d620844028b210616030428b8911009a0422018c025128200c42888928809b029c17580bb123100c600d8921059a0f140128941101e2cb44a2872315ee023c045808100de01b4451807109f2360c2d389490f0e15a42bd8907189e1bbc40d8895154e20545908aaf04b22e8c31785470a921e3c15b4025965a251400d892107261c8c57b808f01161df42d389490ad20f2402684f10062247448382cd112a226c4028b210f3e009458c830b009f03d41ff4025923a01bc036804f00e20144012832d107900c6026801b12421df44a483c901162bdc04785a70ad21e1449e8b2d128a0e4c391830702de2ccc48a8031056a307c1fe404d803624843be89490792022c57b808f0b4e15a43c2893d165a25141c987230eca226c3cf804d02de245415a8c0f07fa24640188b47122105be1a98718809b006c490877d12920f240458af7011e169c2b48b2d128a1c8c3b2889516422014038806d09f216643ce80a7072601bc48e82cd009a302c41e404d923a013c0288b47004a3624488401b9b3a05bc4a0879b003500c65868a24803705bc4a0801b009a35fc0458af7011e05bc4a085a70ad22cb44a2871d0036116c037806d00e213c40538761112a224c4028aa7127224744668af709e213b43c28b2d0ef2013c02882d7016a2d54389850b0e821024352803100522d260ea85e492731e1449e8b2d128a1de45b18741127219b45e78adb123101360458af7011e169c2b48b2d128a1c743b08b2d128a01c4037806d12222d1c41e83a1009a013c1e08785127a022c57b808f0b4e1c743ae8779112a224c4028aa714862f3c49886690cda24e43a08b1909f216643ce84ed014e02c421182eb00620b0c1248d5e963301c4037806d12222d1c41e8af7166613c41628b9e82df2cb44a2871d00362bdc047808b00de01b4038816f12522c642d385690ec22254402862f0a2e185c48a8911126a35e448e84f1014e02ec466c83d0f170e84046c2c505d5006e355801b0e361cf43a0894912721abc49e8785128202345a48af709e21fa4053806f00da01c405d878b10790236047808d0cd21c023c5cb2d128a0e8458c8d01058a247406e862f1aee245200dc01b127223344a0877d0f0a1e2a466cb2d128a006c49c871f0d562bdc3bc808f011a022c38a85a70a2224a46c18b1912921e1c35d89350c5e145c48a89110e0217f433485031aed006e35588cd0f0a2504047808d0c46006a466c8cd1b3b25243be89411b1f14446c148cd8d562bdc5968779011e022c03680710eba169c46685990f3a13b4389809f116e363a466c08b15ee023c2d387790af61c4c3a08af7165a1de40388051119a0b942768031116f108c45b4d9b86aa1c626ccc337061d338e1578ce29b2f07a46a64d83811e022c4948af70b0a169a586c08d01120cac1a2833d122a246458689350c12360c4984d958262364e3a1853e9b2307541814d8f85c600c26c6c72307261d32596c7810f061dec59689409b171abc5ad4d89879e29726c3c4850a753606047808b1b02169a596c949165a24f26c1c1db044d36062bd8b48965b2cb45a4c16f12512cb63148b2d124929ae208845688b3104422c483784be0ff23bcc0511b0220dc6bd8a6b128224c404780890ef224a4233844b0c1624d23bcca6b128205bc4a48d8112622d244a287790c3a24f241bcb49128a20dc2764b4995ee29ac4a08d83124a185c3118b489b07360c53589410e8e013c0288c6112621a9c30e893d14d62504047808d0112182c38084670bea24d26c1ca6b1282170c2de89350c1624c2535caf7011e0234044804f00a213b4278840d0f0a24f46c089310052360c2e38a6b016a119c0f285f90442361631089149b0736044988785127a182449a4d8195ee13b420684f100e216ec2e08c6108ae00c449280b1013624442858d7f8a2624a26bec1310a8135ee2068028967f10346a448f189c2105c695488f81461c4a0b7c4f9011e022c03680710eba05bc49a85150a2224444928a8712622bdc2d3861d0e2e2cfc2cc893d122a1e0c4a2871d111e35dc6bc88f101361e726bcc08d011207fc1a882249aef022c044806f00da01c4087810906ae0d44053883d123a0b146bac3a11a0135ce088810f013603b20b7c75d09f2023c045806d00e21444492860b126232cc2cc816f0b4d35c605d84f09adf07e41104cdd88ce337423444218d1a108432e84c9082535b61d782d7070921ce15a8873134a26b435683c9163a226c6b5c79f07f9348e1928d23064535a63a082490cc9358618082fd02aa35826b3c2d705fa35961d583ad00b1358e16c85c106020bf42f285e702aa12946b0c27b00b1294e2e5864d04f2294c5ca4d5f871614e43324d5d86b20d6c01d47f78fee22626adc5bd0b86268430489a2977f129c0ac805889d3139c2744849923a112c26e8bbf1ab635745448a3f0302160c6ab8a791092026c2784d5d8b3a28fa6adc015081a23b428286030daa30625fdc5330a5a059c09f8bfa9ab307f42ff4d57923a0034005800f1091) (ReplayFast.packedGroup 6 0x383c709c0591c2310ac2764e0f80aa054c706c4df0b4d382e2e385c5006538262ff82071269381e25d84549c0b37042784e038dc61b946054bf197e2143a223c4470a0d38061f2873d0ee936be2c08dae949f1b3c15d870084af06641448257149d37fe0d881ab044132c63608cb09b0307fc1924c7589e213b40aa84a500b1084e1d0828307fa0ba468d8213149f07cc6c081c88be31c741e785f10b6a293a12fc3a10e3a208444388951a120ffc5e7886904be35540a28c74959b0ff456682e89bfb0d541a9803a976f1d041d88bb69bf70d2419b894e9bf31cb439589b2949f0e8419682c50ec62254449889b100a2c84553879f06120c2c4348a411a360bac0d08147092a293a6fbc19107da03640c24df5839e179a6f9caa7155d37c60e682fc980f17fc6038602848b09140064b4d89ae169a1d9c3b307620162597c46d0f6120de17e8b2f06050ef62d68af90ce62d32132c76315720ef2130c265106d096e130825a83d70ccc16781eb19f537be09a805902f60ec411e83849bdb02c42784deb9bd625cc30c89f29bd7182c3128974977f27ec312897c8037006c5df4d5d803635726b0c01b1ac1359e00d8d669ac7006c6b14b7f80362dfa60cc01b18311a7e00d869e99cf006c6734ab380362aca3e2c01b0f892f8e00d8be297bb006c5ee4be980362fa25edc01b17b5003600d800c8017006c005400f8036003a5f8c01b17e1034600d80d08ac7006c2b14561803615825cac01b17292ee600d8bb88d3b006c34e4a4580362912534c01b14d129ee00d8a7a8077006c01d403d803600f2160c01b0581016600d805894ab006c52a469180361a4252bc01b14ad37a63698de7889218126f2c9ef1a56286a2acc01b1242002c007800d006e18122aac01b0ab2155402c4de38e621cd44f841158f4e04545ac4dc585ba1cf454f858501c603943ba85050992302c6e282a1071a053c09a4de1867a330a6efc279060531a600d800f18d1377639f865c9bb3006c6ec85970b2a002a6edc78d0f4a0b245984dd98036165c2ca800d17e221126ebc01b0ac21a926eac4a5094e13d26e9c01b03b633442f384a51ac137461e78a149acb006c6b24dcf84ee05641df4dcd84f609e4182428f851e36323ddc7bb0fad372e00d86910cbd2f7e00d83250c062f7c2ff4dc98a12371e04d80e69b8b1cf41f3838505421dd25ddc1831775370e15282089b83006c2ad855f00b136fe2aa85409b7b0f3c3b34dbb9b72286c39089f09b731c7439389ee9b6f284c38e8a149b6b006c2148c610bc6179c46384a704f201626d9c4c1081e121a6d8c015090209326d7c01b08fa01642a981250a7d36b607183289b57073c5f04da980f201f46d3c4551b4b004c0744da38dca1dd260ac1791829368637d85a69b3f054c0ca4d9d8cda263a6c7c2990e0136262c18c269b0b160c22385049b071aec4c74d818fca1f726bfcd7f13090ace1d182b307f935fe288898681c303840394d79912610fa188c3d9059a0c42069c0d300e535de38e8b3716d535b630489909ad309a415f4d5f96b6200c6c64d5783f2088a69ac2070bfd2db638f8b3716d9343e13b838494a7006c242847d025204c402c8a5300e933366c68cc790062cca660ca93104a1d943b0852d052612bc1de4cbd840606e2628c983059a2602620c49b09112bf61968afc985b33ac3a54c2b865a0cec4b44c25937619e44da4c15814204ca605c01b00163302604c0db0a11300e0fd832097eb05541e04bdf82fe0b025eac03904492f1e1528921803624825d1c01b0b2e2fc4006800b1aae00d40198328837b08440de41a58eba0692210c5c908412e3619a8d8896df0cbc5b748bf85c222fa5aac01b029a01620dec75d037910ee017843a834b0b9c0d242598e46096223ac7251811108623a8420966b0cb459a48b7881a22da5a3c8c518552cfe1b48bf496671ca45ea4b3186763052202c69718590e6e391839a801310140044b2d8e563092407c723101d2c6636a8d58961b1d046874b038e4e32f257bc5c717bd241e3948906959f1ca45c64a9d8e6e35b2543c5cb1ad1299639f8bc6944b1b6469d494985ba33324a2c5bf1805250614e8c50804b130401245dd8bba2cfa125c1a9049524f60508cc69273119425d84689067006c006800b001e20ca49acae5114924c60508d34914b006c005800f001a2292494c97b03fe280a492c01b159d24860068c40923b0f645f9491987420cb4598491585c61c4a488c2dd07ca0c8246cc2d501ba0d3419248cd802202fa451c72307323402427c39319dd20f605d83570601203e1cc874c8fd31cf4389478f879e35323bcc2dd16cd0a160d8820884bb07a454e41e183520782088c2490cbd023e05d8302811707dc1904089878a2c0a040c35701762f0a038c3ff08060a1415b406f858a0c32036c013017d014659c8762809b097415b4025881e115a00dc08f01162cb44a28af7003624942d38569004a25043be8785150e252449e89310e3a013448e8aa511261884553891514862a5448c404d803624940128941150e24c43c2893d02de3612012c01b124a2bdc045808f0b4e0094038806d129236042cc804d0896236449a404d80362494047808908cd0096047801b124a02240128468806319a453240258efe24f400d892508521874498401b8036248401289410062)) (q (ReplayFast.packedGroup 6 0x3de610383209eef3c5c7338b731eeb01ec7464ddd80f612e46ee4ebb89be01ec25e8eba9ee7326c5574f7185aa0d3c7618713035a21f2663ccc7155d3dbe557880316b53db647c874f0726270467b8982970b07b45c24f6b87260e844c14f6981b2302a5f8cbf10e253d9e4d7851113613d960638c0c9ec70c8407f83289e233c44623851513853d861e489ae90cf002c4334f5f8eca3c1c35d8f549ebb131c22b4f5b9e8a13c27acc9bb034a26427abc0a1006536766ce8990989b31344e04f55879226da768c9c114363b446c64907920e1d82694c73f1a513d4e05c8e049a53120c6944f51867e265a7a7c2d506960bf27a6c39718d539de39f84831ced059e1b58167023d08ce1b8836d051608ca78fc7231e3d3d2e59088169e930ad44b94f47859a26a27a2c09b00653d0e1b2887c9e83261c79fc51512993cf632e82a10cc9241e79e86b5134e241c4dd4f3d936e241c4d14f3b83ea06e279cc9a113160cc41754f3780163cda78ecf1d00e93cde419800d0c1620c279ac1cb03713cce03c86ea9e6304b40394e4f85c2393a75fc1fb06420ca41a88ebe9e5f1b940fe86069e5b075c17e4f2b8af61412794c51113a53c9e4d08609134d3c962628b729e4709b41814f21879e266278fc39906e12f66285809b17b13c762e5824517213c6e78b84f09e33160429f4c43824a04b462180589c430ca41908e2100653c5e29d8f130a81310e621807298a32dec6284f158e6a399c6528f1382fa3a32788c9550a22254a787c20706513c3629e85a702e63aea785c3c913693c261e489be9e0f0f244dc4f05801604ca781cf030d6a1abc4ff4f0394021aec5044f018482199277fc71305ca0b8c5ec4efd80ea0fda77dc93d0a0d3be64f0899513562dbc4b14ef78b1e1412770c2d71dc13bd60bf8c0a9de7269433689a69dcf1c8c1c98ee716852d464c88b51131d3bc649286069ddf0d2c7614eed93a228143098a129dd70d347614ee982fe05ec03982e101493b9e65c836a9dcb281450b861912f93b8e55789b49dc335941814edf934e25e468689909dbb278c76dc51512c93b1e0bd853e9afb327c44a4a5f8e86297c763853a9a8b1d0c6be48679a8a219a76cc1a104253a8e4de8a0b142e284475189929ca70b1c7294ed79382286c4cb8ed1101d229637488a498af315c4cb4ed5937a28640d289929da726f44c982c706d93b46507866d14293b3e4d88ecd8a2a2542765c2c707220db2764c07d07dd3b1e5b9840b00ed3b162888a189d870b541804d839b062632226c5090a0a302c071844d006d3a9603d8ea49d773aec29e4ec18812115275fc0a101d13af64da89bd0c3a26ea75dce8d09e1078e0f1827c9d73002c00b4eb78e861c4a75ac33f065a26a2759ceb30e521c944dc4eb393821cb45074e8d813a3a32758c8d70e993abe02a8057077d3ab61d0898a9d570b8c73c4ea9939e277c28989609d4f274428889e09d4b060c0bd853f0a7a1cfc5b94e8f8e1a3a3a751c66d101d3a864e9851113c53a6e46b8e9b13f53a7e12181b89d3b0f9c1f4800c9d3728343358a129d3327f474bc61d14293a1e73d8e869d2b18944b74e9391f21ca44df4e91854e0a7c32f4e879d0e286a747c70f03713a360a681329d1701ec03e83f4991b32342824793858e1e4a744c51312a13a1e38e87251419319e6338a0a9d0b27d435d89f29d070d646f84e8193a2278473fc51312c539f6289896496ef2ddc4fa85b313e539ee38e871f141d39e62e387129cef15f429d4e7587661d6a739c511130939c64c98e6f932218744c54e6d88521192735c12902aa0e2a6eecd9f0b4d361e2538ddc8cc705fc0bc838c8cc3198c386866097bb1d045ee43d78e7e361a1eac3d507ae28ea734c5bb14d7142c28484c714d521062c38583001a2102733cce91ccb2dcc2a04e63839a355a72ac6d91ca9398638982d905b600da72fc2db05b238fa72eca2f017613c4251856116fe396e0eb83049cb3141428484531caf036c6054e558e721dd271ec0d70a1d24b62dd85fe822f045c4964e3b88961812717ca3f1512165c2ca8c0a9c4303541b34bf185c20b7c69e4bbb8b7636d25d1c17d05ba0e345dd826d04991db63b685970b2a1dbc3b58af717461c444524af78b2e16545f8820715ee1c4416f8e3f0c0d2bde10383291c76140c57b4bf185c2002c1038dac8edb1db40088e2f17e20fac1f68e2297e338bc17087750bf636b23b6c76d0eea38f45758e3f0a1d1db61f583ed0eda3884711855900ee17145f8831f0c0d394e1cc880f1ca332e41b64e4f85be01ca726c40d09d9392e0fd83289c9313cc46380be864f07ec1934e47888a291a721c3511c8539162ce84ec97e3003c2268bf09bcf1b8c6f34e4387da390606c83269c7f114401b4e3d81ca380a71dcd2f065236b47018e0b1c6a00ca697c3ed1a5d38e61d083fe9c6f0d4401f81089c6738c47194a338b7628ca71ac4510c0d38ce0c184cb054e2106005800f108138c62658183054e0032717c0e30a1d38b636e86db181538ae36986d5181538a63f087a69c4f165c07285fb0a1d35ae6b5888c9c4b0b541a58b8e9c471144229800b006d388610285c7001a1b8c5e44e1f801e002c00688669c3b0b541a58d809c37081c3e2850e972f1cec5cb4e198076119a0f3c225044609c40f34e1785aa0d2c6014e159b82) (ReplayFast.packedGroup 6 0x25d431689c89883150c620853ea0f7284c310897c98070b741f08c02a0f30cb41998966a0ef0cb457a507587ee0e12839c2c5129941868308f8720c22e6c7c8507183b217926dec7470e3a2ce46de506f85360892836c3e107c62484192506b84f60f02570c0dd15c12e8613b8ba0a0d324941924b25964a1d8a64bcc970e9d419e2418540a0cb0b443c8506393e627dc30a8972a0c33c0c3b3505f80aa014c352505d80a6077453d505b99ae0932826c0c900dd3ebe162832d209a40f2586cfaf05ca04c45864faf8e861b841238faf0b9241662428666a0af1d943b083c30d562fa281ec71d058a0f3c196903c9ff73fec4eb50558f0a2802829c7230e52286a255c729059a12aa828c1db1ac6089c1118297041d321e2de8c86864f0d44193504f93fa1a2c507504d8be233ea825c893166540663078978907f002c007800d107d3e964498b5a90df13744374f9f8efe284209bc011026d23c639388f0914b0b944524f158aae3c5257bc3eb15ed2e8e0c18ba29cbb0d5c72e46ad8dde1ab27cec4851f3d31d600d8c749b5b0b846d64cc18e4e330257ec3cf15f93e6e2a68fa49e6f003c79b4ee78eba3e6a2f8c02d0be135560438d5490e30cb44384def858e3b9a09bcdef026d229638888a497531c7c5d44ebf80f23afa78acf151f692bde3728af6974701e45d14e0f82ae383a529c65314a5334e16b8cd2837b0b9c0de4ba18e822e827bbc0571f393b1e2758f769d3f060c7634e3785c63a7a1dec71f0779042e71b810a9b5f1cfc6d74dc587ca3712451c2c711453ebe37090188d5b17b43564f9f8b923e7a780c7411e0111fe39d847e9e3f0b1c78f47938e461e4a741c2d91d0537de2c58df698eb09ec63a4e6b8e8639aa584c5c71611375e2538dd69b5717046d54dcb8e66372a3e2c2070f892f762e58bdc9f0b0da47d746a18b821a825ccc74117313c463a08f849d271c5478848418b0a21026d8c07d1b6103de39b80f6880b16ec2024e338eba3a4a3b9c7731c6535062058d40803709ec00d5049810a021c20150478d16314a822c09504653f562848fd50a09410e821861b0c2625e2821c9cd0c2a25b2580c1db1e9d13962728b009ac707546b15041865a0cd44a64ec99d921dd257ec2cd065a2bf257fc2cd066a2bfa81fc175032940f63e9825e95fb097c5908afc993f327c12f503b865a313a81cc35d0e3140de4eb862112dd40d64c590338c42259a786c39114fd3aee75d8f0ca0630ad4566502f899a33c2438c8711a9940b6151820ea057284c35a8a1a9e6701ec79946eb85361baa814c4a70d5123f62e088fc8d5b3c0c3568a0e9d73003475c4497892e137a813cf4510f940961388273060520c60058830a047004c0734d839b06265a35dc9cb0d76274a810ce8513f9361e6c388909ca30b3439183931b1a0f1472846a18d42074c2f4501f95e2263a80ec1db1ddd3b2603d8ec8a0371324262841300ed1b9e03d80790dcd3fc60c985a694fb16cc53e4f0594aa09b41df4c258e961d3c1c98c249caf395c2844d8788fa361a729c7231ca52e165c28a0282e705cc0a58f049f931c8c7e44e8d8a7e13d40bd8e8c970b2e144d4472d8e5a3fc2418c00d001e20c280cc3e717d201d23e4c11f0f920ada7c9c5c9090a3e4a80bc0d7006540560b0818c960b2c14696501398f6399a808c5510e6a1d6a807c47d0765403605c879ca0171a443ad50098172056a7efc0531fbd401e1ab80b703262f0a802c95b0a2a2762801c33115e9400612481b89fff172c0dc4ffd867e25327fdc60913b93fe650c8ff78a2e274a7c5c2e31f153fd6171838a9fe70a7c1c34ff1858e1f427f7c7ef19a92e6e3928b9a9fdb0e4419f83fc9fd726c4163898681170b7c0454fe999523ed27f1c6891fc53f9e1d581d705ae0bf243bc5c9090a21da7f2c47d150d3f8e1d582bd0482075c13e4be98b960b8c5f44fe187c60f846344fdf8aaa02f42784fdd810a021c2004fdb96fe1d6a7ecc68107462e920f0c26b03c13f5e0b9814b03293f560718443006d3f4e1a3834912953f464db86bb13713f3e42d88969f9b0354019403195962a9c407803115053f2e29d85430aa630527e4c399058e0daa7e3c51712b53f162a68d709f87145c4b14fc1892a31aa6decfbf1b6e1c7450289ab0d6a36f27dfc7650ec23e2435a8f869f7b3c0c3b14f99954e29022c9cf99143111fe23f85929f772c846a64fb987c60f8400648a7914e1d8a634c00b18d1219e006800f10cd2e867488ba09a1f343c0ef4fb783ba3b827dac54d09d911fe23f80769f6709dc1e04fb18742264a7d7c3c918992d463a783a116a13eb65078cf7131d3e7677082d704d63e727d5c0370066141a7d4c26d0cc93e9e4d7896d13922e144cd4fa59d76169a7d1c4cb0dd13e862be8581001d3e7e39f8f929ebf3d7c3b04f9d9aca0e127cdc7651f2a2c2c7c44f99879e26a27cbcaa513410aa60fd82a894530cdc5144f95954a26927c9cc7f1a523cf400741b7836e1c4a58bc3810cc914e638887430a722c5a5ccc2e317313e161718f849f230f3c4d24f8f885601627c6c2e30b8e3a7c101800c9f1708f40dc48a585c601d403b807311493e266e889a69f0f0f3c4d14ba987422ea27c2c24907193e0e2158ee09f03282c31289769d3f3a7c0064f7f939214444ec4f7d9e7a1baa7bdc1a51315)))) (q (q (q (ReplayFast.packedGroup 6 0x229645285bb1bda35145094ded914a16ec6f68a170c5236d44e84ded914a16ec6a2c7350aae391478a842b1cce04a432048a5914a3c5477e48a581421d0c2a6857b0afa16046a28a11142627dc4ee86230a2a27343ce84ed12be399c6f688a49a8b351477ed11d142d35162c0857d0a9a1d0c0508e451872399c3ce8d451d92229620d8425114a0ecc5aa875b04de09e41c28f8d1df9451619a8960a28707742f24eb9801e3ae28a0ccd1122d37ce2a28df28fb3057c09d87d8a27f19d433b87a6956320a45588308a27b16ec730513b99d6363289cc40f08a9389e40a8eca9a5f389c69751378d321c0289ac357043d1db6183876ca26706bc10451318b8e21f2135c26b0499390e51981ff225e390c522512f83fe24b2892c6290c5625b2473c87f142244944fb487f91ce21fc4bd511f9d9228444fb862313993b26764911f139d3b2630e8ec8a25b29ec0ec8058a257170c6ac512994d22724890c62313e5443e2d6872c9e733a744e48629140102863bf80a09e6f00e40844de783fe379a78ed10f0a853a961268948953307f4524c0390441289615c81f50396087a39dc3eb04020b7c194457f86a200e484442a9a17e3ce2099c2bb0551028639d857f1532028404e879c8143448439d857f15320284659877b0a9a29241eb81330efa3ed45128ea51caa02843be8cb3143d28964908c69001a00dc5128f3682671cec03c86e1026601d42e58f1ca24f00e466e51258c4a25e26efc01b1bbd2c361b1821e826701e4586813294433ad451089929e3b015402988910d52121478e512387d6392a890c0a10e7615342bf8a990a763ed45b9807b09a613042d3846702960654082879ca21f13042078c409f971b9c0bd877494df1c7c31e8a6f1d61190e2dd87e886370c6c3214f9f8b8e17fa795ca0d0b5a27ea791c44508253bde4c7899117562652746caa71755092e1258f2298870f5c29d853f08fa04945dc8c42814315fc050873b0a9a14ec0128ef71d193a76308861713993a36050877d1d1a273c50186131f3d3a363bf80a11efe3a3430889cc9d1b028430b8f7e9b470af40eb8226972f17040e985e494d3182c30b89c682e718440b946418d3e01643ad82770bc9163e1bc8a690eb5127615e822704f21c0223fc3571ba505ce31489c8814305cc050858f0a9a39542e1873b149214fc0bd90c887df388c2fe40a182e6163c39d8ac915323cac050817908a6114452280371f963a745cb431b8e0619020b9c73b02e615342bf8a9914920f5c72a817b08aa2494512417388fe1cec2bf81730b761c4c18d854d0ef6125c29d431b8e761b443ba910f0bfe0c6c1f744978b7642d45b985e320be12720b9c57f08fe1cec2a68a990a7632a47468da30eea1dfc3718173092e169a764c629138d0fbe3ba8ec907de171486443ef8eea0fbc76482a308aa1812887c07b221d447e30f89f8a23b284c88dc61d13f5443688686049a7b0b8c69e4e1f8b76108c48a911b0e2511fe2bf873b21da1df42a68a990a763654097847f107e387c2888c68a2370b94861447fa16a171c23f5119941627e43398a169e7327ec7568f38a22f188c312896ca22b07f44964fcb9f96122462080551829444e0fe8604a2230b5c77083ab04d60e2a887c73b0eea05ec6208543081e23b2764c6e31d9144362e2845484a30b7c73c41e384a2078a885c9310651442619d894a94cf0b7c533509187424242883c4e50f45441628989cca0fb16f46da506fa0fa2f1c837510393364406289899c8bbb32a43308ca90bba199a87fc3591fcd43f6185880b1c7143ee2118e48a1f3108c60e4d598dba356287bc455217143d60ff835321e72f7c5c750d7a166112426990d6a1e326bc4dd862d12d543be36e8666806b00dc01a8075218618142e186e8a1db0f9c6d150eb9e920ff2874cb2120ed439e03c807305ca416a53cca7900192ce638e8b390ec143961e789aaa1c7131c26585fca1c328544fe861f13a5416e82d838ca1bf0a6c14b85fea1bb0a7415085fea1b7278c4cb89ad16de259286cd03713b9435e233821b0e31435650a897f21a718844fe50d184821a2432f50cf939a1abc4e550cd989227f25e5c055179534366868762a19708f41c550c9a172249416085fea18f0a9c3744fcf8e4a3f3a862c6af0e4a19ac2d68fcf8c7a3f3c58e50c3806a00dc30150c188a614127d5c5c50b8e3eaa85fc98b058a268285ec6030bfa0a9437450bb879e2c9285cc603178e17f285bc01507ae297a85ac4c5098217f2859c5ff0992180a35dc6bb139142c65dc8660a033182480c50af8b6618fa83dd07b13f542b65028a130c2a25f220bc2c5082d42ae26985a6a153417c83550a78e3a1d944018ba4a14b0f3c5f340518e3a0142851c2bf04d209cc1c250a184f2079284fc015183942762de824119ce199224ed0950bc6127402c48a78e3a229a7fdcffb13b1426e4ad895f0c12256284cc1010b4d425e69383fea12b179c13c85e2a1273c9c4d15091858a0cb464b4e7f9cfe27426b6c98d1ada262a847c05500a61aa23d8c8c911fe24dc3d8508d918223dc49787b0a117129c3524027804e2f82834c0dd06aa41a460b5089857607ec11249158b8224527f9cff30715421e339898ea10b03946054c8185c63202841c0d10bc542061e7830aa0ff0d64828507d9242079a821d0431402) (ReplayFast.packedGroup 6 0x2eec7498daf0e1e41d47c78ce7235602d480d8585153e141471f845303aa3854573805709d6137c81fd03f0b4d46ae2788ddf1bad3e3e2f285e303ba3e3a80dcdaf0e1e16ec80d807303aa358c8d285ff235308140fc8364a34f13ac2d351a597c23e8c37484c90a09406e2dd80150846406a6d7c5bb114a230c6d751a392ca1abc4ae5169a1c642e26d7d1691b5d468662189e4a33f07e40dc519d8db645e636e800aa03738fc2fe901b21793ca671f860716f2249278bc5ff21661ba26d7c2d91c7e142a621c61d13d52de60c18b78901716ec6e946fd8d5e284237dc73f1e2d168625284a709d908663648a190432168434384db0e01168650c8219233626b419b85c316321bf43448dc1233626b419b8cbb0432170c58c81f90dfa1a245dc86fb0d9217f42d089351c463a822d0c18f03f2169c60c85a113c51bfe39f81250a811bf63c186c90e02168c2cf84d700161bf465d81e90d92170c2fe8a1b135a36ec6d991790cc227046268229059a0e4c8b68f4b06d51bf639f8c428b4314547a9896484331e0c2e186ff0dfa0af415d880b0b42086402c818f0326002c4b28adf14cb14544f14219a33626b419b82bb0556466c36485c3197617f40f48219233e197424c847b216a11a4005845502ea1422405c2bb057a1b24405805914ca002c23b9193233a1982532c6c90b8617fc03d82bd0d92170c405805905760aac8cd89ad066e07a40fc8219233e197424d849908f617f42d3846918321152405c2bd233626b419b8a1b0d92170c02a8a6510161d0432e8daf1869202e155919b135a270440581e91975299615d82ab233626b419b8a1b0b86002c56f89e314ca270440581e91bd23ca2532c2bb0016299402a85c322f1467e4d687330e82286c4e0880b97d6202c8b64daf9b5e36ca8cec9411975466e0ff8cbaa3331b54369800aa32f15b44f7519593c214544b14f2f88963cbc7174cbb8b8632ea8c9c5c30e822f6a586ca17167228622cbc9e50c4225c22cac5950b2e112c889800a949329245864c17869a305a8c8c4ed09e2109405e8058a31f1514630518d8e1a2b7c282850901ae036c53c8e3e9d73161c0054e6d88ae085c0098e48907b20f40eb8e049c9f02ec65a4e2786963f9c2b080f69bcf0fac1f68de7001537b6412888099db44bc6d681ff14660b040bf832508a2393a634c5970b2a002a037c02b005a01bc47242938ec20a4c3b24c0b935a350c4ce4bed8e3210a46ae84690b463182490c97706a62692433c6f3080521161f6800a8ecf01f41fb40778ece01dc3b2483f8ac213c203bc7270d6a27aa03ac4ed09e212945aa407380ee01d4039800a9067129427648318b76180a3d6c1bf09d220a22b7c33f04bd0f1e1348220806f1cbc08c8189078e15bc0628e270f5900d61628dec80470f3c19682c5193d005e2b68cec801b02e40c9810880170034007800b006e008c01a8833002e31a430b86111d71005e01a8833001a003c005803700461e1400b86090c2620c4736883e806b0034007800b10ce21143c2800f001600343be803490cf002c490800d1816003c01b8bed0046219c8c68465002e1874214883097db2fb43014eb99d72337c41f518d801a003c00580370046337c43344e389c616dc414517f84e60882540d17f09e50e260c08a8101d10e0e1c4870f070513662ad84d8a3170b546e94fab81b6035c53c80329c7b17f471e8faaa313140c0c090b8a30f438c85c81810a1545a616a82d914da38fc8b450c388962ca456884bf21790a3e1478bea9b87370c3014313862a0c4c40a8acb07862bc41c882c703760dac1758229014e3ba42e381b89b5b28cc22881ff0b7642cc8978dad21860b7c5758dab21091af623886bd0c793ea600d81590b92128c2058fa900b1461621184f5003617a28c1c92b0142251a8c0c721135a02844cf517f894613c258dc739163545f6116836aa2f708142ff5179986a1b243a08db30cb945de6f48c0aa2eb07e46034f8587160e140bd8d109e431aac8b14c4d989a3e147904be797ce26aa5e9cbd3143545ce4f289ef0ce627a28b8c3cf133d45be4638058a2db3e145f9475187261d425faccd717ea0e1a8b5caa5079e43a444a5169830214128b3c997135a1e2c50d5081903a2a4c4108b21121a30bc84040bf80aa015c05f801103c945968ae8dc69a7b1cdc1d98d3d070d458e5ad8f210ec545867c4899120ee269a8afc7250e4e27a2865c2e3219531b66368508a2bb01ec0c082170a09026e2798e490136004c8adc5091eba142a66dc9f11b76336a8acc1dd00b1455e0d38c069a7b0b9469e51558b06111a8a9c5b91051327e1d08c9ea2a32dfc8a7c42509ed453685a8488a2971c4420940ed802603b28a4c70f0e1a2e3c0ff8bdea28f1e9c2748c6aa0eb02f47f4c0531c090a5615f829505320e1278ac90d10063db274ec77d1381220e1d082b511060ff2685c3a1079e33dc12f888d100a2c843cf82e91a1633ea6f6c33d079e2e346a2cb2104bd32964de88a3132522962dd87128b1f447445287350aae14fc29d8fe90aae1cd40508fb5194a2dcc24c841b1d8e053404e807b00fa0ecc69e858f20e9058e0f4860482c3058c0b0830a994708c432248a5914a35146518a111406184c65989ce994735144528ded1402284c6518e9c9bdb351445286110c5232cc4e44d45943e)) (q (ReplayFast.packedGroup 6 0x3ca276fc4fd214d0b0681c877d142a0b044ee88a11b3626447ac8f891dbd43be03380690d8d3b7e76f90ef1a5627aa8f0c5c3239f1d045b150ef8efa285449d890111961e743a180a70162008c8778b63134d0b06705877d0581382e5448d6b01af035c70542c185822a546e8c03f16770d6c6b885a516752b6656c82e885830b044d38991058a285449d8901119637441968781142636dc6278aa71c7d2f0612f83a1178144362288ea89e531e045094e3f90d2324c01142c186aa309c51a84531c7e060c160871120d138fe45f8e3e858328d42298c27030641a416082df05c23ca270dd0c92166438c18f8e1a9c7f38fc2818aeaa083060c86450138aaa13b42788e67084a2d527d0c7851e4b1e0474d812d1dba1c64195835906a635b484982c50f3a029c6ba8e649daf0f3c1d090a69ccb27ec50986091409124e8cc860485db41044a7833d13010a6e1e78996825b40e454a812d0e1a1e747da854d202504b609686ab0e320d4c1958781152a40e40508edd0f3a3ed42a68785014e31ec79285410a7a3a6c3a1856921c63e8c2c0857b22d2313462881fd05363b0422f91cf04423b5c0dd8ee7112a201459082ed23c23be2096c7191f4244348f2800b1cca17fc2fe81f9088a01cc096854d0b02124a8f2c4490c0a086c26984669ccb1c3454a90391cc9443654a903900fa07f42ff870d1ccb1e747da854d18f639927d0d1e31f4201f40fe910d0bfd478e54a90390af615346464fa1952a40e43ce8fb50a9a31ec6548e670a7a1c347d090e30b0243da6b5cd6b15a1478662b89971abe260a8acc45521790b6e16c82daa213437c11050ef8b8a171c03950bb88a223b21dcc15504ee0bec1dc4edd9dba02843c08e869dbb42ec3bb8bd797ae3b7450650bba2be283c39589f0841b0a8c10650a18f0a269a805c6b521753fe63be8a069a170b1419d8d0a9bdb37b42974f1d903e3242771cee322122532771c33d068a259a76ec72b13dd3b1636f86e10015211e0fc8a8485b70b5416d8e3f108d39263a08efe965f11c45974e2b8b860a7c63e913921dd381e03d80790dd937e61e489b298b734ac4c340a5814a01ca0dacc5b1315058e217816281bf05446a58387036a0932019c0df0065378e6fc89b90e5e27a26e1c9d90ada279a555caab13c935ae2258a3f09963aa2625c9b51e163b8c1c98d6a988325dc339897298271ccc80548479b8617f2403c733108d1fde228913c8f9f1fdc296477384e20afa2c5c2d90b130b6c03940b7816e0d3417f44e78b12139a295d15905f9139e2c5800a85cb0b94039449389da2dcc29e4313898e0604005424f83fe3b146258edd01aa0d4c1a88a1912ca093c19483131c16038c532431398960ca450c85ff23320394532424f9d8a312c76e80d506a628641a8832b13fa265c8cd8a0f0b5a07fc1e183171882180c2ff90b31632432435585630ee605ec4e08eb3058e0e441898e0709262bc417581bb014e3ba405281b9049e0f1c01e845f1c91124e2178a0f0b5a251c48588d5100e2004402885b1026221c1b6836b15f208bc115822d1436124c4f88de31e39124e60984e70a5214ac3e78117092618f2703c391058e0f0c3e987d1102e20041b58af105d608a40dd80a703723ba2189c32b062531067628c4b1dba03541a98a1906a2259419589fd132e466c50785ad03fe1c342e38e071bd231048cc8e3b14c931065078ee907c605ec0c180a713823104163839113e20bac400872d09c228fc4f14e079d8a312c76e80d506a225941a98ff881ab07fc5c78d8102fe2f7c7158e0b0b8e181407180d52142381c01e849d03ca088a850c1ff0c0a37a400582bb2112087c23090a10e013b767628c4b03fe0d2c70e8e250e322f7c50c8e0b01c6035476e4ec583fe1714301845113c611144e9816f1d8939061a88e40a3bf00542e38c06a09f413c4bf907d13a61e148eec62d1429413e2de904f0167178c2f2842b084607640e7805900e602cc7f4504f9382173c31a8669209e1a3c50d880f110e201450d871913820e64163832b05d6029c70250fb85ce27f487d91d8a3b70b9c8ec50fb8e820b9c4fe903919022d9c17290fb00e547663a085bd19022d9c60e82e5084601ca84fce1f18391b3e8598603180e3b0484f46cd8d9a1b3c00551d782ee05d419451d5997e1d2a8e9c5ab0b6207ca3b3c07b0ecd23464688b35133d474616b838aa39f221c4408b2115261da486d51cd8cbe13143324bc98db62f2220bc4171549472e63d8386a393128c2794d198e820f8468c51c788a6438c2824a47948e36028e2c9cd138e18244e451c387160e140bd83f687cf0fa41f3800aa383054402c51bf9c2613c462e8d95816601ca6c9c54d1b250f5e1eb8d9500e53fd63a082491fe9308e5c88db30cc116d62da8c229e6b079c03c906e9beb10a46fa43c783960f1c79a4ca5994a285a8dec07f044146ee22291b98836118a8dbca1714323dbc4de51b592be14544ee51b38b8e080c5f085fea36317142289187a30e1412754c50b23121412749ce931d5138562dd8e15080a41748d4d07500b138562dd90751c2607742f38e1512c22eec4e78c47236236bc38790751c26077402b85bb08463e3c8d5826f1ac202d403991a9037146c683a8e1303ba16ec67385e49c27370470951af801646b62c38509203705d42d34e158b76) (ReplayFast.packedGroup 6 0x13c460381f900e508ae5138a03045626a401b91f314221c3444383d50a8a31844e7862d12f629bc2788c5d22ea02c21eac8811026222c44391f3144e280c11589a9059a00dc1978a19014227b44ef84e10e62285c39c8a0b119e2414508893f0e1e1c3438d8bbb139e18b44bd8a6f08fe264c1cc87d10b6e16e4298811902360f542b584cf0d6210cc23884b68a6320944098f1f0c7614c21eac2cd0f221e345ac83d522f929be59089df15fe2582513c03714221c341cec613073908ae01b8a110e1a08ac4bd862d073b36d44e7422b806e0cbc50c8731142e1ce48f983690e1a2b4c51991490dc60cac1a58f6b13263a8c443880516e206ec57384291d8100de4ef8a11065e28643988a170e72282c33680a113da47cc1b488cf120a24fc38689f9143e21fc2d6839d13522b4c8a486ab06560d441a58f6b194a25844c9803714de0ef4055822b16e90e7605089ed09c228443988a170e72282c33691f30e360b3489d439b8e1a35aa197c75d14221c3c386839b139e447c309862d140625ec197839d15a624a48fa91490992301c1a88ec1144e192c78b90c71b520ca21cec9df23e60da4508870f0e1a26a416683d9073a282c3578b1d112a224c5908aa7177a1cd47518dd308fe0cac7b28960977b1d744ef89cf0e8a144c4b08b0b996a157405c8c5d0d3e384c558cb9701610e764d489df0e1e1c3438d873f073a27b42708d2b112a224c5908e9308fe2c2c4c98eb515612c2e386864b0bca2ef41f7c1d901623812197ca110736273c316897b0c26280c88f875d0e1a0fbc58589a9230e284450586af23e610fc4498aa7112a2c841ec875d0e1e1c342298451195a24b488a81e903f2002c5f980e1065614246e9817d1326029419780b112c132b6387870d0dd236ac6568cd100e646aa656c70f0dd236ac8f983690e1a3a8c65a8d950d3e41c47094b0b9422273c316897b0c26280c88f870d15a647d46d684c9218d0fbe3098a030c5a25ec1ce870d1ab20fbc28585090b0e388a1f7c70d0ca238b41f746518e1a01ec88680e0873b1c3c38681cf03f2179432881b887371c341cd8a0b073a277c83e8a1f151228fc56881811c590e763868db507392ba6019812101490e761cd8a0b0e7e27b42b68733142e47cc50889f90cf233321cdc75d23e6284438686350d5e0e744ef839b0ada27b46da8735142e3a6c6af439d94221c346da8a1f15d245b21cdca110e1a2c2c4498aa7073626a46da863523e60da450889f9143e21fc2d691490696264c75182c70e6a0f2447889ec87372844585889310b22a9c44a86af23e6233c482893f0e360b3465689ed0e6a285c33691f913f235dc1cd8ba50b5a2e4c539839d0fa608bc2479106a3f31c346da4cad961622543868cad1b6a27e2656c4e1059a1c6c65651f789e2317405851f594061c3431689290c0547ce4de87370e7a1e1a8f8c4df0976160c28251938c2618b45018dad12f545b685e90e3147d420618390809e2b23e478a4d45865a3512537c63514dd36f63ae8dbca1fb0b1487e4e21816a3882441c33b1105439e183916c9f9705f47e550278b16409a35ec5b30d791d46391875095c30b7c570500d8256439a723c2d9201902de16a80b69b8b1b248c94d198142371260bc2dd1a312c6e16a8c1685c31b6458d41359c8e02d616f813480e702d40394127824e01ca090c12100e504ae095807281c7038c03940b1816201ca057c0af00e504c60988072813f027c03940a3814601ca04ec09d00e504d61708072812302440394013802604d2008c0110269039e00880e681d3004407450fb87da2492815cdbb143640ac87287629f871a2c2c48a1719ce157c2788c6101723f0c4e84ad78172157c56b4f3b94fe1d8a740c2e516cd16268f98f3b19ce41f42c49039013605bc636855f22ca13c22c4c68f19ce3d4c8f9907d1e761a343478ce70d161a14334855f20a613c403a816f0efa05547fa8dbb1d0216248f84fbfa1f647c22c4cfbf130e26744ee83cf0b113efe7df856d11a226227dfcfbf11262a9c8fa8513148226128faca41129947ce83e86852085476e8f2895ea09f476c8274589979e2cd41d088810182429c54985690ec614242c450e5a1ca286a447c29b130103ae44780eaa0a7157c8df500d83aa06e2461c8c311ea01ca7efc56d079e267279dd07519cd23f631689c48b131ad46e140198e7e16f400c88fd0b1124d66ac8934917f22fc04580728d1b339c483868d196640347494ef9a0a623e44df468d8d1e155439f868d0af614fc5aa84f096f7073c79d49078d1e15548df8ce716f63f7c4834b7b8d1e1a345aa879c920f1a3c2aa873f19ce150429f864d0ad215ec533900d0f3a029c34785551cee39ac050868b0d0a19a46308fb51d8230148f88907132a33344c149079c66241c5bd8c4d05da22546ba8b211df147c68278996a3df3c447188a769cd7339c094873f0d1e15542a084850ca60b941c58e6b15650b9617182e4926b002c36d89349a471c4419281b31a452d9616b8b64a3db028450a893b1202232c3ce80a700463ca26dbca130e4236dc05089eaa3d732a445b8d490cb9479681c877d12f247945008d9b134e07b41998f29127624044658a151f12351445089909a8b35146a651e98c1e2802775c0bb1dd5479e3be8a1496472c8c52d407787862a4c03b51e58582))) (q (q (ReplayFast.packedGroup 6 0x17143034bff8b063ae25bcc1ff0c0917e62fc8ae59612441c28545f991ae466426a8f2f01cb039455144d591ae1e143a391190a22078e46b86690e8e3c545bc918b1e5e47cc0f1807b00fa1b4c572844909aa2c2447687010bf244643bf82bf1cf609c45ff8893154e14546e480b11dd613c46988e3297ff39ec3a38bd305560244388870d1d66310462583f518be2ffc7198515069a3722625c2bf04e609a4851838b078604c469591728bf3235c0f18f1509aa11245bc8d9b1c31078e78a81e311ae13748dd41e39e2a17e45bc81e323e90fb61d08b3883c7235c58380b523e6078c057834d06463ba483641e391ae47cc6c78b07016a1d1c5bc8eb3188219a41f6832306520d5410383bb2232002c26e819108c6119c0838625084a02940be81210b4e01643bf854503c62f4c1558c4aa0db466449286049b1f02d46c7906d0645363e58380b51b1e0ca4103800b025602c40524d8f862a0f8c24945f9816a3c548f9918b1e5e1d1c5bc8eb31882235c33491fb09ba1e1488c85f9069a38cc1f68aeb0652024410385fb00161c043bf82ab057e2f4c73d826904e6317c095838298bf18941d089f511ee230449789b51e16312c33a825f058e34244028acd103e0e5c2718c5e87db1d1c46b8785223213745bc86691b1e0f8c1f64d8fa332363c00543ed878638cc1d08747188206440c183ed0b4e2f4c2a28f6d00a22204312881313ea26d431b8fc88bf31d1c46b80b50f0a446426e91f316f23acc620866906460c942fd85f9124a43ec380904103220f8c5e982ab0b4e15143128c4aa3f73c5446b8dc923163cbc3a391fca3e7462c797874711ae47cc224844523f637248fec5151d3947ee06c8a791f9947ce5bc91f301b247d601d8cdf11ad47ce46b8b0716f2466430288ed040e3f34005803b23271354233518b91ae44362258b07151203948864b7991ae19a40ff81352316464c79780e508962de4194519391ae1d1c334917d06a644641a885151b91462e0ff8de90016466415d84dd0e0145f60ff8de9026a2e3c6c0817f0016466414c908922261184380512194d244828bac9f30ce627fa8b6c74717ce24bc46088f7214a35128a9d11922771e1446b510da332441e85d80e2a1eb114422980e514f2038a878c2cf22a540761a8901ca10f372406b845108a614242c38a7901622b7206bc50b0a0a036c06b91689f5711442298faaa0e34664380501d81ba291c6c0845101693cee79d89f50d021ec279dc6770ce64232797c9db0ce6275a78ac9cb0ce6271a759ce9b1e2a3acc4be4e899d12446278acc411d363ace1a38e9d8f0a4462744c7851d3538ce843898a9b93257433989589ab335640bc80109ab33d5c0bc80129973128c0144c2f97be0c825dec3cf0add2dd620a8ca692a315cc1e987648e631e1465c8bbd177643c43c08dc9130626fc5ba873112a23564459891f11d230ba5dec73112a237244c18d591166247c4748bbd0f0226fc5ba8c2f8efa05bc4e08999006a3c545b08c2f1361378e2b48a3e977b25ac4da862117791cc66cd8999207225ac6e489830e623564459891f11d2342c74e4dc98f0a1c641ac8dc917da43c227bc2f903ba17846e084f69ba717947c781dd03aa414a6e4c96b1b9226ea1e6c3cd031210026b1c59d0a09094616a82510e2617140394d599972358c0b7896b0f0a26ec2a28dd30c4226c44da84ed0b7631745dd842b238e461c05a91f11ab246b48648dd98f8a0ca26e9c785137618844da8dd312a215146308513135d374e6cd8d638a8a22cc48f88e913321e043be89bf1382358c4c18c3b0045358e65c8a950f0a358c2a28d71111643c26b1ca9512d61e144dd8d6317da372631089b49b57240c0394d6393622a544d78dd11d11356665c80b501c603942e38a7921ea43c255ac575156932e64db8cb912d61e1430a89ba99732ef438c835913061e044df8f6b16ea05bc1ae8951136e1df44cc89c1189a1ad479d4cada31640746b18ca58b7e01ca5f9cc6d09e52ef63c289ba96532ca45ba44cf899e378a5bac9bf1df2028445d4b2996521e044de878315612ca63bd89c095631ca44dd875d1d662fdc719871b0aae2ca43ad8ab1208e0ee465a4b298d1a2ac630e89b494df07fc09a8328896b12d414387ae944f236461381fb1831222e54a877180761d46594844b0b3e1412398c781137d19460ec85608c77161c06d8ac68a631b14298457787a615da2b5c6b90a630f443b144cf81423aca25bc7eb03e50f564d0861d134d0e762e285c71e890cbe6738f8e86231c3405c869f0bc610ac2118ab100b1097638685e51f1e077405e84f10ace15543a2422b8e1a221c4408b21152610fc12e8310806f2844386832f143200dc11583d523f2273c316897b073a08a425b84cf0a1237643b89114899f1c343288e030bfa445471144b78e1e1c340e7919e88673704276439d865e286401b822b0e1a28441ce83d5a23e3cbc43f439d942200dc8fc89cf0c5a25ec115832f14321cc450b8739141619b48f9870f0e1a16148c38453073a0f544c98dd319a211fc5ae91ab069610ac6e484eb09be46b21eac80f19723f221cec9cf14220f0c8c983c5135108ae508870d14060e7450f4037806e28441978a190e62285c39c8a0b0cda47cc1b48a27140608ac751875114221c342a28c61139e18b44bd8b5d0846) (ReplayFast.packedGroup 6 0x1fec0ec91bd07051fee7d9917e8fcb3c0c7de88a7112a3bcc5908af48dd7339c5b38731077631346f78c99045206ec330827d099238b4375423b9b76284c87289ab058a0c2c590889520561d8c6828a050d5628347118ce70476198205fc5750e9202fc2ce855b0abe14242828a8d196e13ca05fc7490f0215d401e877d09da13c40538c7b0fca1024014805500ae02fc5e588cd1e8a2b242848c6d154636ec2b48e2310ae05bc89581fd05da3a6c1108d2500fe0e0c3988c510ff63b9c44a8893100a2a9c6c68c2113291fee50d88a3132d1f962ba874909e213b4282850b0fae160c2c380551b8e35ec38c8ea906a6410a3eec6090c4225d23ebc06d119a2f623dbcdc7204600a42794749952a215a376d1b3235d191e81f85088aeb2284250456f8ade25a430a89a28adf0f3c78188a70cda27fc30a897689cb2b8451344d59b7645aa250c4392072215a24ec2c50e3a0f3c64a8a4088df1d048d885c31dfd10e68f2877d20721e0438c8d9b0656410c2dd91872362114c15684391b7611bc2a2859d1b82142406080db202e002c5cb81d30cd246cc7c682c30942127400e873109aa25fc48988df12fa2bf44b444d5989a1cc44418c0f143642044d5446f8f021df438c85bb236210e46dd918708a60cac6cd903909e211bc05380b90162161c709800b172e074c33491b31f1a0b0c24e84a1930a18b44b3449d989a1cc46ba8a1b12fa26ac8408c0e88df42642844439959203fc3ce440784de0e0a1d4c2a71de90ae633c8d8c855b128426f42978e623d647bd81a520650a562e280e284ff235c3a380631d39057639887431ccd018e3a3806300cb1c5c032860b13ea18640308deb0eba0a5478a88d70cd21d1c26e82971b92145479782ad05722f9c8528abd11361e7c0ae8e070b0e1c0415582bd08023704678415d852a3c5446b84dd1b92145479784190b1605746c2800a82bb2afc032860b125e317c4fa867700c23a1438b90a502ba1e943fd874717ce2af444d879f1126209c44a8b210c3237ac38e875d11ae1bbc334827f05760adc38083cd07fa10045f58d1105423cec1c7874901ea13547c2838306161d0c089870922e615c429742b989ba03946c2800b0576385c1538700855b0a5478a88d709ba0a5c6e485151e5e10644fa867700c23a1449788f700ca2afc62f86691c663ab415c80e51b0a002c13f82bb03f61c0415382a1055a0f4c1e48f0b05ba0ca420383a90376038c7478385071a31ec0a7879d0021106622191b88753372414a8f1511ae137433b871d00ca2afc62f82e915b20ea44008c6b1e762a4c58144079b920a5478a88d709ba27d433b80611d0a24bc47b871d00ca2ddc55f8c5f0dde1c2416482cb080e07241d48f3b0f46012c3f78789105a08c423784390832191c3db885c87531c7409c83a9032a20044028a93110e2e6c5e2874e880f1f743f187e10f5e1e2441587ab0ffa11bc21c8419031601c43cf8406855b15bc582815d100a03e43d382eb05e21f8416481c8852f0a5478a88d709ba27d401c84690836109414b8ead05720d4415680b9016201640fb82bd17a90ae67568e3313ea19dc0308e85125e23dc0328b77157e317c3a38be7214a45b481e805102ba07bc8a342ad91ae0a5478a886f007213743ae806500c22f0c0c38193160a0164852849d0afe1324376429781760d5c6d18e04852b01843a3845b2276448488c4291894635ea0f1c3d3212d05961a68ce482c30d541a7809a828702c408640698a922eca032d17500c31d1c8a9874700c2018e5e9877f11ad01863a381e317ce0cdc46b86690e3a429403080651e2a13740318dc900d23cbc0ae86ab0e020aac0a18821103a2c845498aa51a5613f48b990771f8a38ca0aec3a515de014444d8145104501a614b844b0da6160c71e406380ca3c5446b866902b901860f190a511ae19a4031889b0f3e019478a806100d2057628a8f2f052e160c51f406980ce235c26e8abf0e8e078c5f383371fba317c13087a50fae19a46e4818d080238e415582ad1c661c04620835710de17ec5ea406591ae144428b8f2f1b92035c7d5908680c3235c032815d233201a40308abf03c642943a38be7066e018c44d879f1fba317c13087a50fae1e8c3f288951126209c590871d0bda19a426e870105560f342008beb07fa05943ec901502c213541c787491b320b0c38482cf03d214bc0f98de922e60844005874305720a52032cabf03c642943a38be7066e018c44d879f1fba317c13087a50ff61f5c3d188951126209c590871d11ae1bbc3348f3b095201941488f15052e3cbc28a85751b92063420083ff1c720adc3a48e330c4a07ac7e289f509ca45cc597852c852f13742258a3f0b0e46640058701052e1812148c5170c5e063415b840080c7078c852871d18be2ae4031805b00ba3cea031c1e3214a1d1c5f3871d154a15a455c833718be018c79d85770ae6349c0b68f2f22e643f451f8e331e2a145c7e28dc880c7078c8528aef0e8e2f9c38e8aa50ad22afc13f8063052235147198c091e2a28fc79785151a5637247e2917298133024288800b21823cba604c5110a2e3cbc6e48587181113564dc86731369078e0f184d51e5d317e33f867513e917e626384c10a75078e2fc88d703c643d428441e38bf21d1c0f188d70a061e1488c8517210d312e58480e3063e)) (q (ReplayFast.packedGroup 6 0x28544bf90d50c2a2eec50345b7a072382c4bf8615140d06c650a8a9512fe06c4869449d8bb2127483a85b70f02286c5078a1513fa19ac76e8ed10e962eac87f8545071e016427684f11d06107c03945d98b6e435224ec7811436283c24e8a148b6f1e045078a15143606c424ecba9132d06c650a8bed13a62a540b1c62d12fd001e003877d1dba1aac0b186ad0362283c35986b1093a17642db89970e320d6c4b28a9512fe278c310851313fa2fb44e945b78efa278c3368747128e23544858ba907420b1419688871a022c840538d0714761e7466d85a90b6e16e42ff878d03d241322ecc00703621ab43be89ad0bb205bc5dd90d48bb31df44f189d31b3639f224ec0070efa1e0450d448d9bce38921e6c5bb19a1069e2f381a718390bce38885c70b8a01cc89841b18e321df40d8422b89e20a4427941b18f0208ac35686ab2176001c50d82b3017e16ec60285ff238e0ab4179850906320f343ce84f11b8206c410780a32356374a0d8c4f303622e5c8d586ea879b0c647a28dc7034e05d48d38ae685e716742c3884109e21f140fe820300e60d7a159cad104cf2a2451f839d15b908ae1ad835d0d5a382c003877d105643520b1d1e7000f001c79480ab800e4794781875d0d5602ac62b871902c6277485d888b0b1641d405f8c050b76374c709845309ee46ac84a82ad09d61bb40394163800e1d740558c5715b63e244d38f030e320cac8ed86ab018e08ac5f384e10ada34ac44a8b2115420c3c0b1850084571d7478187190156315c3ce82f30456057475b422b8eba1d1c781879d1f6a001c0558c5715b63e244d38719065628243988ec7072630341158b2115f2208444a8c4907fe2cfc24b8bed0856061c2b48f9a8157001c8ed833d07422824360875d1276232c4808f030bda1c64133821106a6269c7c480350046097c6a289dd015620140d081f3093a2a3c89f4267800e3c0c38c848d15e6476c1d082e723ca1aac1af85d90b7617fc102820f1776277428990ce800f1abc003903912ee188462480070d5e1e045068937119223fc781875d0d5616ec45085ff1b36315c0f489a51f223512003c6af0eba468c3c08a0d126e232447f8edd0e320cac003826718ae3eb4446879f056624841e78023167a03c471c42b38d6e1ae435788ff126e1e04506875d23463c0c38c832b04ce315c0038fad111a1e7c43387a90f9a0e8444388051986220441286ab1dba084415a8621110632441af8ccf18923c1c3af811d0b7617fc16e8eb7040a2f9c107852f09c2276a133c6af0e320d644bb875d04ce188486642678d5e1c641ac897717da18b486740079e061abc38c832b0eba468c3c08a0d0d6e1ae476e8007069e0d644d28f9112ee0ad4133881f103a2a9c5498f950ad20acc33d83cd074619f45d2467b82720e945d28eb10cd216ec7c743cd926e23245ea8c6a856719ec2a38ba513d22b845c3426785660ff466783cd0f622e1c2a382d713d208d675b879d02bb17142e38072800f1514357871906561d748d18781141a24dc46488ff0d6e1ae462b83a11812221c44688050f3e330c379815d17ce151c43385490f62338c0358a3b05661fd41e783c91242376c0e08007046a099a433c3d3031238e20aecfb50f3a029c63d88a302b91bce379867b0cfa219c66781890f6130263578781141a1bc45e74be793d61abc4f44b2f939a2cbc8ed4bd592a21ec2356cbd50d5a3c0c7fc46ad8efa1ab25eacf0323cd2f16246834f132109461288f708a731cfc16e88f50e7e473c64183d70262305c2a08ce900163a7c29c4bc38a0a142c2c390229767173c38a8be50c1608645034a6194c23fcc29f85410986002a530c12f14c107d603e81f51c6d2d164a887af19622d122ecc781142628244fb85ad23b60cf413f8af9110e212c4028bb3082a13cc05385d905e12ece2ed81c302de25e2597c0bf0a262772579c3a115e6201459791ed12f205bc4d34b2f8e86476c19e82e723ca3ed42a6879d23da029c63d89a705e2399c5b181c30b7a27da579c0a1142a1d0c8ed833d05ce24ec465890123ca1d1c12f83c31f120b743ce87fb98f62fd2246c77d0e620b1c17387471b6e24ec465890123b60cac50a83c9034a097c64f83531642269c8b08f6501e227748408af2841f12341078c5d1eb51236284850b098e12342148423085631b401e8e69208216742788d95013e0164551800b1e1e1fea246ce450a11083e10784f3118e01b47a2420f884610ac2468747084610a42a2877d1b82157c2ce820f0a09289e18281dd156613cc17f84230b150c161808a2706090016056800520892bd63ae8d2b0ada313482b8ee695c30b5c3a1879d0a9a3ed46c98e79216e0272564d0dd1ad21c0255fc2e50c85289e38891850b15159e2b083b50acd1a862e08ca48acf159c2b0869f03ba1a8418187110b1617a621185e88d4315840ee85670d3e13ac2f486a11949235e39e838c90bb1d0c1c6482b8f0a10e2411cbbb13091ff64c689670c2a2642375c1d30b8200f4073807b042e1c642f2835f04ea37fc0fc83c6841f00f407080e301460bb43fd820f0477274c50a8613140d083e6ac80c11b76083c11d8994841f03041078b670dd61cc462c8f6e841f083c4c289910c2626323fdc5bb0e32388c86f835f03fa1f960ec8220841f085c03e8767041e1f946268f890ade) (q (ReplayFast.packedGroup 6 0x19e481c896505de29046808887014e02a4590879d0682281c2e18d6b13c6436c0638cdb07960c3462a87e723a50d0607d8785142a06c483e860913f90bbe0b180fb0f02286c3c28a15036241f44fe88f91b76153473b8c41001644ac33d41bd82c62a544cb419b9b822b0402c40fb8f02286c07d8785036219f450a8163152a265c0cd8a430d65066e0b1871906a626b454a89970f02286c3c281b10336221c40289190376314c3c290e08337066c2e790e0833727f43c281b119ce41d437640fb81f627f40de8907033506f60b1854d02ce314c0cdc7850361059e0e781d9237d03ee7da854d02c6173c7d08ca91cee1cfc78d8c7f0d62002a04cc48505c900c606886991ea500160188ce5000a28641738f5118dd0016553880f0e460e643a784950132098c00f800519e220541e48fc90f2604fc3d5879710c2210c2a582630baa18e4341409995960b1c1cc82ef154e1c8c649874e800b33c440a8acb154e1c8c1cc82c7101e1d3c5d583a7092a02642a4816716e20bbc00e87970f561efc3fa80fb0009059e04c8815154e0e6401886ef17561c8c1d3874f101e12546788549003e1eac3fa86df0a4a1f8c2a28acb058e20a40ce8211037a32dc61e4099954e1c8c1cc874f101e12541d38cf11596059c1a1801f01320d047a6409982ce0d0c553880f0cf21c8c1cc874f074e2eac40a809882cf0da45538ce5101e19a433c872307321d3c2a28acb058e27b44fc8d0d09e1026604c813f1e3e1b7c0cd8d150fe5026600f8aa7101e19e439183990e9e12541d38bab19e2205416387970f56368c3e687e30fea20a40e486df0132066c0b34343954e1c8c1cc874f101e12541d38bab19e2205456582c716e20bbc1a1801d028e1e5c3d587bf0fea0012018cacb058e2a9c3bf8031067e2a2c39183990e9e0e5c678880f092a2a0c131804b10c61e9c63586e112020dc43d686828dc32a9c39183990e9e2b2c018833f072e33c41638a8b101e1254541826318d61eac3fa87e3102a2eac36f8525105218ac0ce46df8e460e64163836d1e3e0a2c4424031806231bc1e18ce500620f144d48aa70e460e643bf874f014227b42a4880f092a33c44678a11074e1eac3fa87970f7e2ea42a2881515960b1c195833b067a25840028c6505de329c6d1882880632a9c3bf874719ca02844078a110cf227e417383691d4616f439c8669102a3f243c982290226197c33286df0dc235040058031067a3ad46fb896086e333c455387230732203c3a78549227e125467888150e460e6416383711b9220a21b8c7230b7219dc1b84ca7814233946538aa70e460e643a7880f092a33c440a8acb058e0cfc5788a8b072e098c63587a709c223bc6e44ca793da13844ef4a3d920a233c51e4b2d9b82329a1b8c815165a18e41b84dc98a4a13a40cd8f1e86e3045c1b847ad95961c8c1cc82c7067e2bc46a887ac9b47098c714819c9b1f130c3304d69a1c64102672cacb154e1c8c1cc82c70e320cac6724c59837624625cfc71909e20cac5cf454b954e33dc40a83c90f2604fc5e784950e460b1c41485250a9509663c28aa7179e33dc24a881507921e4c09f82c704b233c41cc872315963f2464982eb05de0cec19e801f0336476c3d58a4318b133c65658aa70e460e641638cf1127e35a45e78cf71b1e19a42a2893b14862ea4497893709e216f405382ef037617926c7ccf11aeb1e1449f4d698efa251a698c5111245343605382ef037617942f5870d0b7a3b1a637caa70e460e643a78545159631ba678cacb154e1c8c1cc82c7067e33964348c9305d506762ea819c99c7106c03684f292630d444984ccf99fa002a661c2e5071532de0b1897f06822862652c74314be30e42a04c83947e2a240c080e698bf159c05d84f498b31f8c0e446ff82b2055437f84850149315e06e8329040e03940054c499ef23da41914c418e8615340978f18984302c42794c0984ee055402c4be7816a1c4a5eac735026215048078a60970f0f3c6954b3f8ec22bcc3b14b3d955618246e143ed8ada0fb2591c95f134e2bfc4ee4af39fbe45c2570cf7d0cb923263a082e50e25210615f8057184520ae0e980588f6f3c042aa47a98176289a3afc5c31c911bce282850b03021eda0b1c1630f0a2852376c9970d673efc4fe46ad816213c20b1c6ad02c6274a358c7410b9e274c12385dd0dba183450346af85ae230c1248a551fe91ab6356878521a91ab63568bed132d1ab63c2904f036119f63be87811b7517662b68b388b6f0e141f1849d87c2002a223c07d00f21662107c75d060e26344c38989111e259c5918d2a8207040c38c835d177642b2081c1b1000e366c76e8bed0e320d7408189a51f22263c686897682071c641ae8cb317da47940038d9b041e25a44cf89810c2a2ea44d188810b76040c5498c0a841f06c4003820f04770f3c5d488031639083e5f68bbb0ff9040e22590c3217a040c871844683631e0410789e30362265c50d8a0f142a19b424e88871dba08ec4e983a10bb205bc4d682c5065a3404053879d155a336c2d689fc8477083c8ee897f13c640e473e420f942a286c0d8849d110e20142db89d3017e128401e823b02c616ec8f1820f03f2073c8848f16847706c424e8887100a08ec2dbca15132e16dc4b2833d0bb205bc8b380a709e22ab42ce89fd147e19ee3048a068bb3) (ReplayFast.packedGroup 6 0x18b43c088f711be24242dd80b30cd21a52397c6790d2a188446f4695805605bc54a88e5166a2382017c72f120a1a5401788e10e5e241430b88eb0e3f36d4086c4290d4213ca017c72f120a00bc38f890a805f1d743978905005a00bc30588f70f6e20e448087831212043447f8ac5109a2a9c67b85450c2e318447548398e5e1844482410d8e5e1e1c39789050c1623dc34285bd021a23bc30b8619190e179447588df039e137420e8a4f01c603948aa800a8f6f00bc016872f120a0cfc30588f711ca01bc406881115962144562861111fe24042de86850f06179462c89088f63108c05a47ab94aa0924782472f8e5e237c3c2861512011cbe3978a9511c11cbe3be890b0f02242438e802b0e3205bc19588e500de0b145b0880d074215145658b9e821b0434485877d021a242c482871f8c221ac2381c8c71c250e5e3288c62821b043447984e1005a00ac017856d0a0220e44288ac511fe0e5c48286110c2e182c48088eb11ee16f46444397805e043447984e1005615b42808aa1112a13e41cb86b50ddb1e1448046b18efe2402086c10d120a14444758cb30d2b182c47b410d8142242c2a687851202043446e860911ee318428988ea821b1ad4016802f1ae2366c47088e5065a01bc162900b10221c0c42885f281db1df40544081817602043e6803906ae06442c582d501da043233dc429145d18e62e085bf1841152e1679064851f3a2c1fa82a71c55048e16a81ff1c4a0d2c70e8bdf073a0bfa043cb2911761cbc4f7408584920904095812308f60162041c07900f616dc8e1405f9b66224202ed19713c1016e6348e58808b2a546b64041808224fc2a5867b1226010449f804506b2245c1a9891b058a0cac1d086ed1042207c4028aa705d6029c27885450e9e33dc31c404580821c6449f4043865a43f2020c043008a016c02e805f0082021c846861d12761eac14789430086011402d805d00be0104043908d0c1624cc3118923010a07a4041891b0f6e22b41e7871d104220745908a93061e2a94060856909fa2b1c493428f8086011402d805d00be0104043908d0c3a20f2043c087127618a4491828f177624ca147c863010f020c48d87b70cf6244c043805f00ba016c02280410086227c33486850d2a1a5c06887b112861c7c358828f0742247c48b81db017a3b8244fc7ab0cf6244c041891b00be017402d80450082010c44f88ad122e207466883cd152616f45a38abd0f61227e04281e90106246c45683cf1f762082442c59d09dd02164428923010a145c487408591f2227c4938083123602141e783c5128e247c2c2873d21da3962042c08312361edc33d8913010e02142008821103a2c8454988d50182400c185891705861f3246aca9f0a1223544a348f9910a248c02f805d00b6011402080430c2e2d1a46ac5690af61d94393892a915b020c48d87b7010e02141e78400913f34c4442c89f1266221449d861d177624ba442c04300be011402e804100b619ec489889f126632ec3d8877f128e1c943c18943115a2214355881f125a17fc71d8aa700c61c444938a410a2a245c3e6890e915b020c48d87b7079e3f746088b1c913f218c4568885104220745908a930f56182c4978083123619ec48983cf157a2bbc49b85ef0d0a16f46a69140910b020c48d87b7010e021420083cf0f55218e308893a90c31a8427a48438d42179a41ec78312751f1e09380588603381405c8e1283cb0c84498832881fb09bc03a40838cf6244c04189270a2a243c288892300720d4418080fd126607fc5dd8aed044609c40f285c7072b04d487940fd8cf6244c04189270a2a243c28889230072182c308892f113e24ea041c301122e1edc33d8913010602141ca890f0a2e248c6c280e5001607ec41e891f05ba0f8468c8329128e03044218821103e1f1c55380fd014e32d44a18c7119ed210e48b90490dda0e3c4a18cb50e6e472a41ec301122e1edc1c89049058e208440f880519e20bac4a180a719690e563db867b122603741ca892b01ca309c2b485850b06251c0058727064e0f0c60f8fdc8fe707ec60c844c874f0d2c656430185aa19ec489834b0f6e020c04283a7121e145c28a8923124e03946c2800b1806385c0fd83c3152e03047ee88210f8e03f405384f1196a0c046e782fe874f0b5433d8913074e19ec489834b09c91f3605d883c8f6f0cac33d891306920cdc19f890f1236245c16a84e5074f249c1d3883c8f5b1b8405a47ab8efe251a33dc05b00ba010c02f8041008a19ec5a387ab0c3224fa3d5c7851276016c02e804300be0104022867b0c2a2d1a376c3a120911b8620d84ec8dbf11445e1467b8dbe1b8449f8043008a016c02e805f008219ea370c043008a016c02e805f00821b7c84686210f0a24ea36fcbbb12461b7c316893a8dbf35d45dd862f12451ace31d919918351ac668f90488cfb0304544467b8c4a423231cc7212305181e3428c870bab170c3648b910cc212646d98c348a971e044a143cb883613ca1d3c5150176243a1d2c5c30c0e38b4192439791e6350c477437197663a5a1a1c5bd22850d0603984f085df170c67c41bd8aaa29820d8c2410715058e2e484850f6e3e7207dc0fb0a92151c3d540fb8e9e1d2c1d2867f0f5502a60b180fb0f02286c0de83a105ce084446a890b0f0a05bc50a81b1135a41f4162832d13fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f4162803513aa23ce64a88f298cb00f479a4a8fa2960b920f8c863151e07c262cc19101a6042262ac5bb22ae1792568cad1147e2a24369918898a70d4c8a44c4996423d9261ed16518d930668e381f903fa30640058c2981c21422325c70d0166339c2c4868f0c96414c0fc892c984318b44c24c1f80160f8463d87d71b2a055412183828faf1c3c3eb8a8d1bb2115a22cc42908ca11a425d84591b69306e8ae8c6c8f530d6c3d44397872e3182608c68d18a52fee2de832e97930b6473c4bc3839a3bba0b2c2d502c92f061ab8e5a977b0f948858ab697670b541a58f2c96772cec6d74baf9d8242525d5c07d00f243da3abc75719421a421cbc757072d2e462e28f2296e31f745b0d1e912f12d664b7862113b92d1e2288944968b02ec1ab81db06091a5e2158696967b14247078a8c9653270c31689dc95fb270c30d89d8957b259c4c2862d13211f9613a87e4953b07e48ef4a2780a644dc1388a7a908b02ec1a68a2687d70fac4224a978a2e28bc4b14a8383b6318a530c61912d9291e56f91991a6a002a51ec5cb0cc928ee4c48a9d136512262a68a3b1bba122251dc54d1d75251e0988ca48dfb001c37e46978d2e17aa4a1c9590a2a275a49fcd651fe524ee0a4889e81ff03fc279493784fe1d2a37fc12f00f21d0c66b838720b61bfc1e04935943224ce4fe860b140d1bf637e8a0a92632454740900c925f1d0c2118e811ccd12e62be853b0972169a495c2491ffd249e3a181310a81248e2298451124e114c228870d1246432438780e102f60292491c4530e1a248a493c70d00e6248e1f9800b124a0a7c723491f8e86298248dc98709c22622470c32d04be2c8447049178f0a35b2489c7890f45243e45c89e10046261a419cdc110660162485c94b0a2625b22a5c9750c1225ca07dcffb0ada2cf44f540038006152a020c04101f524260208a3c920b01046a94901800601045de48ff8006010468148fb800601045a244b58082000c25a48f9800601046a248f78082000c5e048f38006010471f40238006010401148ef8006010464f40358082000c01a47d9800601043ec48eb808244fa474c00300822bf2472c041000640f2470c00300823eba2bcc041000615e22f8c0410be10996020800304c9045e0018041022d097e020800304bd237e001804119610456020800302292376001804119812356001804117f513a600184e89177000c6aa443b808210ea456c00318a9227e0208c6a819f000c02080ce8f2b000c3ca478d80061e323c8c0030f211e260018788913b000c0208a3a90c7000c0208b588f5f010400187ae8f33000c020879880d7000c020806a8f2f01043cb404b8082012a3d3c0410f4d1e9602087a48f4701043d1483d84f2358240cc0d11f1d1ede26585988d63010400188b9130e25bc4f08d0b13391a5688b8c2912e5187e330849b184512ae6e0919088df3d1c4de443f943226f450189f9135216ac25543cb8b8624d20adcbc922f104862e285c701c102260be838280df356428540638e3a4602021c58b01760f2a017c6ab087d00b62c190c080573654090815a8007000c30f8905005e23ec31288f70c5e1a52001c0031212187c48287b711be010c46e855d005e022447d400391be010c46e861f120a1edc472802f11f600b4015800311e6028448583cf0e3a36645908895154a14542b4851711de28fc47540038082187c48287b711ca0cdc46f804311ba000c44e872100c6238403782c5074220345538acb0e9e290448c8baf0a8e098c2eb8d1680c7187c48287b70086237401788fb00c6022628a851711de13c44758c83089646c45ec40638e42146c30f89050f6e239419b8043005e23ec016802b0a8a156c6e081d700c63664186808907860f3c16188e912163594770873d0fd22d042e285c70256353a031c61f120a237401788fb101a2a9c557874b0a2a23a470a88ef08de018a021c61f120a1edc4728337005a00ac02188e10d6224243e68d7105860b5c2a2830d1ee623a2358c0431c9e2382021c61f120a1edc4728337005e23ec0378b21112a20f448086b11216010c70580d711d63eac311850911ee15a42bd8b0b1b762a92021c7b711ca187c482833700de293402188188d631ac441ec61f120a00bc47d861d11ee18a434a483985aa1f323dbc61f120a1edc46f889f11de20f446e8839005e218c47d483d81ca237c01788fb146a20f406e84510f8a16ec05a8e1b0651227e30f89050f6e237c01788fb0a2223ac431cbbb107b187c482862511ed1ede01788fb0c3e24143db883d11ba407447785110d2920f63db861f120a145401788fb0b7607fc85988ef19da36b418b90410a111ede30f890511ee1edc31188ea9073145c47547b7805e23ec0ff81350f6e20f422484451072218c46e835118923f342e38bde90c723bc30f8515120920e63db88ef005e23ec09a861f120a20e46c0483d8f6e23bc01788fb03fe187c4828603160e171441e8a4710730d4441c483d8c3e24147e688398a2a23723dbc02f11f60a560ff8a8908962a1458382948e5f161451f46ed8b0a142402d90170dca07f47cf461f8efa1e0448589090f0a240430f872f11ed187e01788fb0c3e1a565dd88ea808701041e7871d11de2074440802b113a45ac67b8bcf065a010c2b6814504c23f0230fc77d12161bb401788fb0c3e) (ReplayFast.packedGroup 6 0xbb416283cf14fe1d8c35a88cb006a23cc7fd400181520f3c7fd871d0e2a165c07d84e122d6000447040ab81861df4054871d04fe2f3c4408a9301561e143be80a91f7a0f3c07640ab8156030c3c2901920c502ae06189f3015615be3ee90548157030c3c289ff0efa02a40558a01047603b60b7909281870e843be80a90e3a1e140768211207205bc38c84cd015615bc0618a010476268a266c5890b7a02ca061c77d01da05bc81c8785074202a438e80c312be269c7c484cc81871df4054871d07421e140768211207205bc38c856f0b6602ac17382ed0cda2ea411d8d5f110e2224440888d115e253c398880510b62a4c3cf8de110ce1ac453e90610ad6030c23984710a4e147c44e8c2d05921e322b7c9211f222574266ca7f1f7903b62b784cd0efa02a43c281a50e621de4441877d01521e1405581a50e621ac407683a10e3a0b9c2a2855f1b8233dc0288b3904a6221c44483d307a215a42b68571163e216c44e87f1173e47944ee8509151a2ab48214b9f8c2a25bc4bb85050cda16cc857842f19aa17ca266c56f0f0a1df40548a0112ea0ad44978731173e15143bc8cf7015627fc444866d10da1bd48218719099a10a46fe8468973f1e14441492f99ca3c72441cc61208515be3c2877d01521c740d287310d6215bc50088c512ea3e1c4d180231926220a358c54d1f6a1d0c4978c5d122a04c22b7c77d01521e140d2873107421c74173874701da2e7c2a2855b0abe370467b8dbd154e15a42b686b10a0a21c46d989a70ade2fde3a0909c973f02a46158b7b134e18544b44b7b87420b141e78b6f003e232c81888a896df30ec0114b03879e23e23d7c95116061eba5abd0b5227102be2e385c5015e44c259bc9d7133a25bc1c9833311a12bde049830a941b432486e8382821f064406c810e92570a5c0544871858a0f3c81d476995ee31a2375c095027a047225dc007166e24da08fc11f0f9622721edc47300050d4e3c0801686331df405485050a1615a40608b570ed10b7e4a8829311390a160fb892a82c3120c00540178f0a058400b82df06320a140b791b1017e320c51f8a891e8a2b7218cc28513c20b7c0b08963002e1df450d8a9502de26544d590e5058a2dbc4068b21159622546958de507b63c945cf805d17ed0b7e00b8e6482c340e40b04285802e41ea0b0c1610f0a284a0b0c0170dde41ea02ec5c31f6a15346208e771192102485c40178efa286c02e816113c20b7c2dd878514261c6419583191142366c81c89950d9e069c4d590e512fa0b140f48423056a005c4388bab13de0e441428eb7137d0c660b089e100ba39fa16fc05d0f0a3bb20b0c78500ba15d4509877d14361c6464f8a0d002a1bac0728353069e299c4be899502c216742c184f1183e1cc478482c70722303c4108805173d058616f8a670e320d3c07285750a12141418c8b7b02c239b421584bb1846370402c8d471c09308e0e98b9704de3a3a5bdd0c10bfe2cf471691a503a63812375ca0d142601742ba8c9f0406142428280e700f605d464a82ad0b4e370484a8b970dd613ac54a82db1bbd080e38c803d0b3a160c2c383350016437486f82031c8e0d7c6ff8b7a941b284c02e8575193e1c6401e8a0d0b3a160c2c384f118ba46fc005809f00e62f646ca845721be1c4c6b487d706be076460c8220941b284c64f87190a1228341a9834f21f2038a506c5050a1203045098c9f0efa286c4d590e5192a46c40708f450146388c3ce84f11c0a43746dd855b0abe283444a8b2120ee26546ef8dd2941b34143b18a0d0d56339c6114c959426017464a89d0993f01744e885bb192b184c502405d80ba10a46da84f31c8a16fc2e08c6f9e8a14225fbc3910e6101765dd805d09ab1c646fe8c6e80bb017481c8785215901764d589e112c6031c3be8a1b17da32cc4ca805d09a92e26243866093830a74899444f889e301216cc2d91b21247e75585bb213d20be3f8889c8f2b053c6ac469d9b1a394444385290fa512de3ca84b681331ccc2ab8c130252338404c891e8bf306fc174458f905e2fdc4e041379616029c38a858f026e3a4c05c869d223d163e3bd855d0e2a1e0c808875b0e661cdc6438ebd1c9e3a642c789dd141226444f589f7079216b416388f08b1f18744c589d713ea27941638d3308bb0e446be41378aba13b43c18b0b026e1a4405c8c86826f106c25287830eaa2c2c3bd87151712321c3518e4f016209d413c826f08ba04dc75e8e6f143e3a640d284b9807235ba09bc0b10aba1d1c38a90cb05ca04dc2c785b70bf212e4082c10508cd11763c1877b09a6117438a8a1f0b8e42f2643c9430c3a46d2585c71516562c2c7494c7f93b627746c589b096eb15145ba414b885218e456a41098212052c0524c3d86a23f3419244d18892464a0a1c03906a2134402c8939083623f40fb8fcd028523f611182710449134621284d108d11eae2e587aa91a319e415a8d208b2f03b446887850b2e27aa35bc6b711392346061903912ad0cd62768c3d09e1030e07780ed13ca1df405487850f0227ac4f78dbb0cf22a540b78989133e45c41d088d1166a29fc061856b11fd03b6076833512e21e144f588fd0c2a279a637c42908d2168c27648fd866a25c43c285bb13d636d447e4c6b90ea343a19ac16f20721e044f7875d1b760cd454a8988866b255c4cf833522e2)) (q (ReplayFast.packedGroup 6 0x165c4f68347066e0d244b88557133d1d664c48597067e27b23a4c59713da275428a87590a22255c34c87488eb3165c4f689d50a2204744e2474982962712375c77f13e11ad612384e68d67344c431464193aa14444e2428d8f2a0e1208fc5970c3a27b204ac0950b2e27b430e861113ca279c314811e812b165c4f6864113e20da42c78df905022d6c1c8833f16662ae404a83ff0d6605a631286190c5e279409ec9e7023f2eec4e2409587220b1c410881f100a2054175836b1d960a340b48095027a047a359c59713da19044f883691bf2163c1408ab916662d6c1c8833f1a4e1acc40f83fd096a0a1c3ea87f911fe0adc28a804703191ace1c882c715962054175836b1d9603e414687d885030e44163833f112a224c44d8805102a1e7c57882eb06d63b2c1ff8d1b07fa08540a0828102be02543e4464b8c32279a320c77f13d518ee3fc82b689cb165c4f684e50c7625c401c8e0b06ae279c828860b13c918ee2cb89ed0c4a18ac30c89e513d61acc4f344e58b2e27b406e88d916360d34272915512e2249430c863b13cd155e41c895689ef279405089fc898b0b8c80044af87064374126431f863e2f7a14bc6650cbe3ccc2628bc6839f17046fa4103839e355a017c7870e32170c1a084f1013e02c47a28d950e2600bc8e38a891546432405f87d70c960d7a017c5c30f0e13c404f871311921cc41a0871901520d4c01791f90c962eac6038209178a040c0d28c20820706944b3402f8f0e170c278809f0e261cfc2cb88c90e6202c41a08719065602a41a9829706be31340818211005e12bc873880d1642096444a8c5a895f170c31a85ed03d20a240cf8c0703e60d743f3825318e500be3c3871301520a5c0818c4d18a20d4c7b587310e3a12bc1b581e9102a17fc449802e895f1e1c77c83530e321cc438980a91ed60cac14b8c51189a040c1b58f4b21cd0a5e629829689431b2438044658302406a1aec4ed09e210946ca8058866b00e41108a9903f2002c17cc0b118b10b6e3a08c411f260b94098885d19d2091c00540998aae02641728bd480bb162c4614035806a040c4d187851e4d00d6081805d006a253c086899b220200d402e871906be040c01a805d0efa04341568c1b18da29b419a84eb08561c6419589a312d237040ee8ddf06063b841a1838f133221cc85042ad8e32026c27982f91085043601d871923f210a422c846506be110c0868e6082071e14081835d05b601ec01a84a10dbe161c3a48aa320ea162c2dd8dd3055a05d41978e132356169c27590948943017401a8b5e82071e14081435d8f0a0d7216dc78500ba00d4081835d0dbe02fc01685bb0e32002c1af82db20ea374c19784f7235646cc039435d8206266c01a9101129d040e4d3803500ba25a438c835f17da18844d040998aae02643ac8f9c80bb040c3c2835d09420174133c2671ad501761a98a9513021df44d68035129e1c641958785134e018c1ae89a1148622343cf886711022a4c4ce856b156a22741a981030f0a269c54a898100c60d744d08a4311022a4c3be89ad00ba001c6ad8035129e128435585fd088a23244868c51133a0e8444388051bc222bc45684fb0fa5017659f916300ba04b2250c035129e266c05f910086bb040c54a8785006a2eec2dd803d01660d7436f802d18321f946e08e05237e080c59e435d820600d44a78bbb2205040e1a98a950002260201ac71906ba25a41ad89810f0226ac01a80a1135a1e144d38621134224bc3588730806b1e041ae89690f0a269c31089a10efa00d40a5810315ae339a01ac35d12d20d6c4c087811356018c3c289a70c4226841d0899f09d216ec3be89ad125e1cc401a8c5d09421b3c4ce8bab04122bd462a88930cd23e6201ac77d135a018c38a85451b821d3c84a8881085213ac54984a1006a1bf4605431198ba13c427680b101720c4421585c10c81030e393886914720e8456c8c9905e21c24164852f0a5a2ce409e84af0185194616a8a588b13170c5b2457f8856317a2b8c7a7033234522b7c7470a271dfc6dd433992ae26cc19c8f6507b20b3467f88fe89d300041a941618852137408e846903b200ea08ecdc118c103ee0a1857f001503b61d98bad0ca2411a061ccf71102209438e876507a60a4c1d082df10c61f2c274852f0dd6325c165811c81570764631407782c2198201aca311d0100063be80a9018600044f988c5006a268c3c280231402029c33c879d166a3b5c06085690a12370a01ac0c3000227cc0b7856e80031e1401a877d015202ac06180ed00ee424c6158b7b0a9a000203bc0ab0efa02a401a81a50e62030c0768ffb00ee162428940778efa030c0548035034a1cc405580ed0e820b7447a8c8101f63fec03b8513a38a366c289909a81f702a47fd813101f615c203bc2dd0e820b9c3a38d93182e03ec03b84f1016236545fa83e30016065485545898e82320416e88f50efa02a41d082e70e8e15a42b88c1700ee13c427685391b2a2fd421283c307c60164853800b0f6e09043348d8e80ef15146e0854d19ee335c03b88808ae31c740898131013a165c27884e10a8a37b467b40ed8efa02a40d287310e820b9c05f8d85190203b416e80e51faa002c8348c1718f62b72076c71d212630ac16283cf16f6313c2a28aa719ed00d63be80a901860e8438e82e70f0a05bc81c90932136) (ReplayFast.packedGroup 6 0xfee231862d16520fec4e5450d98f614346ca84d50bc914365da90a90705135643a8fb30705118e4bb896f07f715b45d3436f95b605bc5dd891f1b3616ec16e80e5005a46c48c38e1b183e1f1470283291846038a017c02f02de1e1426a9042805f000400f8adb1315007e0b7801f00c21e143a08b710b9e09fc3868c530f0a001c01742518f0a35ac05f402f8b9e02a4393885715b635ac5ac8d4306ba224c7cc8990803f173c3a3806101521c9c16e8715003e0dbc0b783fb0f0a0b0446589dd12f20944771856d1322070c1d084271482429c44083c3152620946a180c30d561bf42a28be911ea00ba213d1e104fd0fee0b7878516e10dbe0b780a90dde007c5b886790b9e094437780610e2a40dc1ae91e10df90d766a18893154e2f3c81a401f8b9e0b740728785017e05bc6c290690ee22dc200ec01d003e0bc21a3c73113790ce60548a18862711cc2368912860f158409e41118b96044204bc09715ed09561e488bb07f61f2c3d2825506dd02de1a682d516fe02dc29542a38d42177c7c142618b7e17a20b4c2cb0f2102560a7801080cb397c282406180ca27142cb89ed00c218a44f540618dd6165c4f68095133e01944e2806102d2255c61382a282d3165c4f680650eb1025603289c50b2e27b431489eb0a1a27ac03289c500c209846e0816901290a8e28889d482d3165c4f686230c2e144428b89e513ce31744ea895705ca4634452409580ca27144d980951312165c4f6862302d2185c4f2897113ce2d1470a426184c21514029859713da01944e2862313ca034428b84f1172e3174058895684c315bc2cb89ed060e01944e2826105460e3c1d089890626188c4f2431385ae014c02b80d103ba20dc77086a119a10a8e2cb89ed079e1d3c443888d0c4605a430b88050f3e109c4f242618b2e27b419b8065138a26cc04a8aaf131222043118169067227945a2897081db370409e406580ca279c2cb89ed01da18444f5413d8dc20d72076c4dd01da2794214846902d225c463080391b82058408fc69918c503b62cb89ed0b320196030859713da2eec51f89d500ca03b426e91bb016a047c28a895701020d4406a40ed8b2e03b44f6406580ca047e0b4897081db27ac5dd861d13c901962cb89ed1776279403289ef0f06310a032cbbb13ca047c4f586eb133e45c4032859713da018451f89d5117a145427e895701022624874890080cb2eec4f2811f13d615bc2cb89ed066e018451f89d5117a2a944498aa70a2a255c0408989058a23dc2eb8bce80c3165c4f68569054601844ea80ed027a27c42238261068e137423189e71776279428a862512ae25c4040886f00722624263831308d202541d08a6f001a35044d991711b8a0194853458f816201cc1b344e58dc20d02231c0ed0b2e27b4030860b0e9227921a3c59713da018432042618a1a03b209ec77f01db165c4f689eb00c227542888611027901865ff806113d6165c4f6862b0c221e343e4406181da27bc1a3858513e236e45ff80610ad209844cf9171154a224c44d8aa70f3e118c1d089890b1e2714272816912e2167c325c2bb0cd210722cfc59713da1d2c2a28c610ef227942ccc60b13cd163e2cb89ed0c46185c31789e513ce25c42dd8b1888c71d341fe8669055610762cf870084c303b44f783470b0a27c41518569117a10744d98df9166602541c98cc7199a226c4c484950f3e2c6c1ff826112ae062c44f441d8b2e27b45ff82a300c20b742318503083a163c572870d13ca279c30b8db51389118e2cb89ed1c960ca44b882070c9510762c18bff054601842cb89ed0a0611fc2c78ae5048627944f380e30c2e271426e841d08c511fe16e85b707e31e541c640ed8f06165c4f6858513e22ffc151856913d603b44d98b33012a22544c48b2107e2267c19b8b8303d21f221f8c59713da385c315897081db27ac5ff80ed133e1f242cb89ed040e18444f340ed86d2165c4f6858513e22ffc1518569066e1f240f4829d14760b1459380ed22bd0a8e0c1847f00fa0a8c1f8876f0f9216621f8c76f08fe0a8c03e818300c2165c4f685990f6e27943b589b307e202544c4892d13ce18641d389708f6f165c4f6860b0c46279c71d89c48ed7165c4f689f10ad211fc3c189ef07c2267c1e18db90eca225444d879f100a1b544e2862f0c2e109e4b8842713cd1b562ce8c6088ff060c03084e717fe206c1fb84c708fe27ac3a489e50b1f165c4f686250c1625c45bc89e688ff165c4f680610dde18ac8d0861112e244bc4f344278b2e27b42f68337117a173c2dd82a51312385416b847e854b0e8447c82c51db101863b580611b761e0c4f8915f0b1e03b64f5859713da18ac31491a112e203b44e2868b0b7a109a030c76b13e21aac2b4859713da22f43b08893154e2164152878313de1b544f2860b1fb2279c364806113d224dc3a68a73091e24ea36ac59713da16743a48bff0daa279c30b87b6854b165c4f6859d054a275428889c518c24682152cbff054a1f264f5859713da18a430891a1138a279c2dd8a84827b04f48d047c78306132c0054477858a0f72042c2470482021400584771b621f1a3dbcc6113891e364f381fd12e105a62cb816913d91de651f8a8909e2161c6e3433993662934549859713da0ce416683dc8eb3145c4e24347868e1d622abca4b06810bee17d84f0868f))) (q (q (ReplayFast.packedGroup 6 0x8a4240863f131d03ae00f877d0152017c3c280071dba026459f8893154e1e0400b827f174a0e3c49b8545112a2a84590806120720bb401a84f109da029c63d890f09c215b40968d9f01d61024476837f217104b603d8079217a3c5c21781e90a0233ec063907281d703ac03e8a0c81d71e143be805f003e3c5c00583f703f2435c25780570051026602f86b1025901be3be833880bf02643a08c8101d6017c74088c9013a170c03787811b823ddc115406f8e823204075835500bf03ac04c874111ea17241c0805f0cca102c0378d4b18f101be075874111ea0e042e4805f0cca102c16b816309e5017e075874111ea0e04037805f0d56026400f866902ae352c3488159002e15143be879d015235dc57988a682b30264075874111ea0e040ab8d4b05ae1a44037805f0d56007c01a80a700da13ac3be8fb5041d055e27686690e8223d416b842302b21a445dc84f1014e01b416b80170e823204037805f0d56007c01a877d0152243c0ab8c4107ae39dc00585690dba0df20acc0eb070202643a0815881d7017c04c837501d6193c1c1827b0036295c276841f08461bdc35440eb8e82026402f837511ea03ac16084f3083e0ddc02c42c18e82026402f837501d623d416b8163814e01b43a088f505ae01bc02f86ab003e00d43be878102c6083e054890f02af01843c0877d1b7602a42b68aa905ae007c01a8157207241e20abc0610efa02a41a982d70586007c01a878b02ae40e410741578efa02a41a9878520720b0448f88b106b903ae3a0809900be0dd447a82d705861724640806f0d56007c01a8fe902aa055c05c815307060b6c3ad80eb048e196403080170e42231c204877d01520dfc00581850ad21e14570876105da22545908cfb03d2180a1bfc4cb097e169a037c05f01321d0400f8c8100de0dfc093837486ff231c02980550836108c2048f530de50dd63a0842c80df0dfc3a08c8100be0264037805915020dd41fc842d85ca195c46443f980de016420f843286eb1d0404e88f50b9211ec58b406f86fe1d046408099048201bc27684f106ea0dde38882e508163c02037c09906fe1d040378cd70e220b94780840f1ac501be04c837f00de0ec41d5874106ee23d45b3875f045501be1208741070a0e0c38882e51e0210b4207806e86ff1d0402f80990c92193c3268c750e2623241c181591772339c1bf8a8f088602fa1bfc41b017d05660298d4b00e9017e02f815905ca1c44120874106fe197451b847b22dd0dfe0ac82e506fe1024276805f048237021bfc05f0ca6056417287110e8225148a5841b06a61d1c3c291ea86fb3b5c6b6415981322fa402f82410e8223d43898b6706fa0e1c0ac834109da04f46bd87811795056604c874106fa0e1c02f824102b2016425184f300be026412085610e820df447a8dab17e90df602f874101322fa447a8241024e027402c91c90e8202645f488f506ab0274278405f81322fa43a0805f06aa1c4482c82e486ab1d0447a813110b9017e04c8be90e820d5402f837591ea02741c6405f80be1d0438882e50d26199a02fc355014e018404c8741003e00d42a28d4b06ea01641be827b0d222ee467383850706005c38882d71ab21df4333805f0a1602a4262829b0a190df65f4874107f2197c6b283b30e22172404e8bf486ab13c41aa8375894e126c330435581321d042788d4b0e8201641aa88c91b96434445b84f286ab02643a080591eee1c442e185bd176e08aa04cc741003e02641be837f02f623d42318131013a049c21384f106aa1ddc34885650ece2e221aac01f06aa007c3a0809906fe0df447a846302620274093817b084e1c4c2e18b6706ea14ac3308dd500b209e4181822a8a57121c6a0849b09e9120616288f088c71d0464043558efa1d9a04cc741003e118c47a85c906f602641f984270cce102c2078d6309d902663c0874108c623d41bd85c90786007c00b80990cce199435584270cd21bdc03d817703060fa405488a70a8a13b420d841f1c19026600b846306aa02641e1801f006a102c24083e7015213b42798545014e143623580610e4213144c3891b0ada1f3c69544c58e424242231c7811192170c7408355045708ac00b43558e820b5c47a801f19022d943d98dab014a05fc1aa842708c609041b98d3888c71d048e886611baa3592213cec51a210d563a0865b23a2359424d849909e902663a0801f014231041fb8099053e47446b2847d1b7d02663a08c810132005c2a68541090a3a0446485c30457000448b401f803e08ac2a685388457007c3c082dd0e861c4c21384630e320d541a784c50ff608aa262c719069e007c1aa874318820f8400584c518f61e72262c54d19d1118e358801e884f007c38c834f06aa1d0c8098053084e23343ce44278e320d3c1aa801f0e86404c0298ce31bfa0b74620813119ae0f8418b800b014a33a4275893887f7014c0a78ea487db05641e0401f8efa007a1b7c6e70302380218ac73d035e2e743ca88d6803f007c1a941a78b9613120a6c14d02a213c2017c2dd0e8223d464080e2803f02a4030801f005e1e140d38adb02de109c0308727131629044408a9323c20c546fe8718862b27dc4fa8d3310ae1d4481b41a78e8e1e140b780a9177616ec38c8d9b15b64764003836f0d9e081c1028315034e108c28684f10a8a0fec4c883ed13b9) (ReplayFast.packedGroup 6 0x42044ec8a930b762d6c19786fc80333ed4215854d18ba1e7400b85750af6323400c8488821b16ec8c391b117ce1f143a2815b0bfd0226086879b00de02fc00b873106a61c8c3be80a907920e4c0448061025a25bc46889d6825b0e4c1e4856d1a56333444d86790f3e43aa044c0170e621df41a980a90f3604341c983c900de02fc391879d0a9a3ed40538ca90df609fc451871901122b6c1ad812d00690436597806f8f361c6400b873106a601bc1c9814880df04341a78d5d06b601bc4bc89f7028a1d445b04145802e1cc41a9839311961df40548035189a1c8c4ee8b23101a2c845538815104222546c68c2510f20ffc2bb8d2b092a051412a41498efa005c086834f189a00d41ad806f0e620d4c39180a9029204b60968b368293005c398810d069e00d41668d5d00de0d4c391877d01521d44840884f0a9504b6096894b12e63d9464d82b8825b1c8c468884f12b23124410410d80de1df400b892a81131c8c4b3898b07922342000c353000235b2037c35317da2eec00087fc808b1e1405f85bd008a41d41974045802e1cc43be80a9034a2af200fc1a904d5005e3c280170b9e022400f804506a5017e4178230803f007c80c8016803f005c04487851402173c1a980011ada188454a8974802f1c540378353003e00d41e7805f1dba04b444a8893100a2a9c00b810d02920b14434832d151615145b7414980be1e146ce410d803e005c02f827f01121ea40a48a950219052600f801700be09fc3d48089007a41fc3c29042802f007c01a83cf002e04b6044805f1dba1e147de409993ea1ea44ae401791262a9c5d283a316d605241c7854500be3b745208859112a2c7c00f8035079e026400b40e795fa25ba04cc0990e31005e2a2875d0112005c02f8edd06d2360c4c6898f1316261c45585b3215e31847e78985091e10dc3d18fef1589026604483590132318462e90430682170416c80bd10310266044878520c5005e3c28017011202645b89062802f02640448781002e1e14022c0010089026e80b8e688133026400a85bf0846026c3d490391839026e04c8423011216fc46384f300da2d4c8fc82ac8133022400f812d122a47e404c8a951ba2456c073807b0302115c2824099825a24548fc8089003e026404d8c6d1836039a04cc12d0b8205340e98f8b047a0264044801f207208341c1827b0bc90536709812d122a022400f91f900a6231c6368c1b1ea6039a096c12d1e8a13c42af812d1e8a2a0402c8fb7025a3d1427885450112017c00f80350f02005c000877d0f0a360c14d80a91b3a229a096c0890a12142c26386d508ad02660448099013a3d5c5568bf28133053448a87431ab200440be85088113007c04c8089025a19a40ac81630b762eec60085e50856108c43a8203041e0e0c0ab8b9716aa4704278415782b20264044812d0cd2058c2dd85e510ea007c5dd8c010846080c107838302ae049c104420fa38e0fcc86442099ab2027454842038b7631543678bab0411058e096805f02c5056602f812d02b2058e13f835282b304b433480890b7630042f2842b181209dc1d983ed09e1055e04480990e86247a096c12d0b76007c04c808902ae1e1405f87191c160d7a096c12d003e00d43be80a900be1e14003808901323b740ac8bbb0e320d7c21c86cf167e07a444a8b210f1e2af20acc25102af04b4030801f0efa02a402f8785000e0d4c04480990e320d7c86c835d23c904b63c2877d00be1d0c2a68fb51d56297c4a3857d0b8a102485e408980be1e0416b8017025a022411a8060825b19a413f85bb1ba5022628d801f006a1df405480991142236c3c0878500be001c00b8edd02b23b9c44a889711362c84436879f011235dc2a28203025a055c10785bb18ba301c0f4877d01520f3c18780c723b6252c15a8162845744148ed420f81321e1404488568407017c3c087850efa02a400f8edd1dce224c5538017041e1e143be801f1142017c62e85bb0682438c1019158841f083c1c78ba4841f083c0ae84f0841f007c3be8785017e111c55d805f1f46083c0be8d4f09e1083e04c801f070627042ff408980be1e043c2877d0152007c76e81591dce224c553851b0132228400b8bed111612ec3a68545071e13942e3820f088e35a48718f1700162704044420f8f02005c3c2801f006a1df4054805f1dba2fb40ac88a1111612ec2a485471dce224c553874d10b2225459080070746083c50488cb13ba476c4fb87a7171a0f6c539420f8f02005c02f87850efa02a400f80351dba05647738893154e026445088db17da1d341d183cf09761514272819711361e7c44b886d10b2001c1b48163056a3d244548977172601043fa8a5082c71bd4817840082b3146c3be80a90f0a026445085690ada055c5f6888b16b22aaa0abc785013204b4594896e825b1e1400f88a10dbe142428280bf20ea24f489e85bb1c26248c6e983ab080d026654a87810132099c81c805f003e00f43c280bf0dbe16ec60c80b30b4203ae3f286a481331e0481c801f05da017c76e80350efa1e14054800701322cfc44a8b2101d616ec5dd80b3007a417c70987e503d233ec1628987129a0a6c68e40eb803e1df4054805f0f0a001c76e8099167e224c42c8aa700c21e0400b9039006a09fc49b8ba50a8a0e3c07585a90e1a1c4427880a718f62fd4487838b0786)) (q (ReplayFast.packedGroup 6 0x1cf4050807b00fa021410586e30b76438c700409585ea31aa043c73d04161b446028e01098e2e8c2ac406387ca0b7439e80a100c60fc41c2406385ba028439e83e500c60364150829d012a0e1c4888e01047216742c280871c2e2fd45594087810e000403c8da506820d9a04ac0630142025206cd05b049a014c6ac406387ca0b7439e80a100fe090c031407f8cc60212031c00105ba02841f2831512221dfc031834d00fe38541b7407f85ba02841f283151222018c1a6810c80c71cf42738e01047a0b7405083e5062a244403f80d90202018c005407f8efe139c03f8e01035208f407886e7021b346407440f180020b7405083e5062a24441b380151c061b8c6978831177a115411083ed08c2119206fc4e71c0102567ab8d5902a23172043cc5d1f9902161c280950719018e1bf83ed01be004455b400f801e2f5c0508e86801f000400780611b761c8450b80630db21b2c50286111b6d01de32f80850cb9018e00780610e42018c4fd800100c21c8450b8dbb0c3a1dfc6db40638e36003c03185bd010e197c03b837b16cd01de0078dbb00ee1c6c3ba4077801e021c6dd871b00c616f435a865e80c7003c030872100c63f0c3428db70002285c3148bbb13a1018e031807681d7139c3ba40bf89ce395203bc001001e01843908efc80eb1e644354063801e144a00dc60b1409003e38d80a11df2003c097806305ca04c412485cb0036199c5ca811114a6120c7dc83f68037028477c800f00c604c4124871b00ea14dc00d8a3c80eb028477c800f025e018c09882e502521c6c03b864d0a7638c45cc827b00e901de2e58fe51a5201640058ba117c1006e000868d01423be4007812f0d9a018c09880eb003640a438e8b9904f2109c0d382051269018e05080770672146c38d8ef9001e02fc1b8806280ef000438d80a11df2003c05f81290e3a285c0758f9317724472031c9fb0e3a13da007c00f01423be438d82e500c60e2c12081bc80c703c40508ef90e3604340508ef901e201dc38e83390e36018c088868d0265018e0508ef901e201dc5e5812d05ca1c6c2a683d720ce018c60b800b0306060437f40638e36419c1eb80a10e3a265c19c838f05ca146c3828063028a01640aa80a5018206040058247071a0f0c83b880d15960ba40dd8371182213da0a2c71b01421c7419c824104f6197c2de813386e227f2096c0a100ee1c7419c8f51014203c477c871b021901de05080f11df21c6c03b810d875635941d6847d0f56043203bc0f101423be4172871b025a305c0998145014a05545fa906b06e60f8c03b41458002028477c80f10266285c7e680e3232904ce53b8f1109063ee2096c0f101423be4172879d00022f2c50b871b02aa30245fa805920d61eac1b982730cbe170c2de902d1dca28145248a6881e3028477c82e50e3603c424186550cb219341c68e911882002a078c71b0a861c6c0508ef905ca03c48f7810d8aaa249a078ccd7054e1f1c2a1400f81423be438d8485153615042aa8877099617241208f0104f60e0c67982a7001d03ae0508ef90e3604a429b80eb0262172405f80f117b6361a078c0010e36028477c80eb026202fc0978a170d9a4472075c0010a6e028477c812f0e36285c1248a77147a1b34346911c817f04bc09484850b9239ac84e8f3d00b2108400540b3848e0f8409940af800213cc17f8303081a06b40eb901701c60d92054c1ff026a16ec617409980021e1a044c001188d01be6558660808b001482540358142018200cc711015d005e3998a58800f108c57340018f0a005c39883530e461df40548019000e2a547b5800102de40e401a8c4d18a20bb40229081189e2a9c12c8beb055601bc01e80890b761b7c0598c190fca08846e08166811300640038a9506a6005c398877d01521c8c000816f18a2313401a903905da011462782591ed62a9c3a384cd1ded01be3a3907d1ded000600c8007152a005c39883530e461df4000816f0e3240e401a8c4d18a20cac02280bf08960acc3558318808b0d4c00b8f6b0e8e1df405487311172261c4aa890f04b223a40788b4e800f006454a80190efa02a41a980170e62001c000816f0e3240e401a8c4d18a20cac02290390f3a15347d08c7b0a6a1cfc78c83ca800f00643be80a906a6005c398816f207200d46268c5105da001c022c0611a5622544498b2104b229744a6400782de00d481c80170e620d4c39187470efa02a43ce854d1f6a32cc0b3842b007a30440038ec7164a1c340f480eb016500663be80a9002e1cc403781a5157a0064044806f0132011411540998f52242a022cadb0f5213e400b873106a60e4c3be80a90792173c01a88db059a33bc410881d16422a4c6578aff186634ac2dd809900c2241c6e94019811201bc086804500c2006456d896f025a2772086c08900de005c39883530e461df40548f59028a25bc4b3810d04b221c401a410d86a61d1c3be801712de259c00c84e901ca04320a2c0170e620d4c3be80a900de24bc55e404595b602243d4851b002e1cc43be80a9079201bc01f83530e461d1c01a88db059a05144bc89dd008a001c3a28b25167631da0a2c089002e1cc43be80a9006a0b343d488db06a60e4c1e4806f0e4604b44b78045189e3a344bb412d802e1cc43be80a9006a41d416680890f52236c1a983930e461c546778bfd103a) (q (ReplayFast.packedGroup 6 0x102452283eb016a00cc194449b8936110a25fc1ff1e2d12f62e08b8080bf0a2c02f44bb8b7e2d2a257c0bb0ace13c2151c1db19a20a8c2f544a783b6159c7a784a39c222dfa249c13100c102de2bf80b689170b141a38063025912262358438890f01e400f808287e310841f8800a822b1e4408a4483890a120c276448588723c4c030448398722dcc7ba84328903171c2e280b0811b03ac096825901190356075832b035e0cec06a815088ff449443d897888a70fac371876908a511f60a4810d0cd602aa229c4531896143a00cc5c70b8a0b541a68fcd1b02006223dc1490cda0432230c62910450c5618a877f13210e7613f8d8c862b03ac18a898b073a18a44c2439d977604d205fd12b017d0c5630e80ea82c340746bf414b8b0a00b453183150015047e1898532823b052c0b0811f023904d63bf8134866716142828e8118ba103c2308dc0862f28a4096833302a100662dd801881530b540918325064237a418b817f0b7617141ce800b204e0bfc1f0917d01521a6c75741238b8e081461740a98696466c054917d1b9a016435383b7024511e64378449007213748dd82bd066a09e40e58701016231648cc447783fa124a237c14307ee3fc2231c881101d01063908040863b1d0435742a9855202aa03bc11100ed0c5e18b831c889f1b8c227446180a62fda223c51b0e89004628d80108027146c00944438a36122a21fc51b090d01862a08060887314ec03044338a7e0182216cf3100c104c60988060824b0494030412982520182097c12f00c1109e23c80608843164403044118b020182206c57d00c1102e2bd8060880f154c03043fb8aa201821fcc54f00c10fde2a6806087e7120c03043f18b1a01821f6c48500c10f9623e806087b71cd403043d78e8601821eac73f00c10f063a3800f14850ef63a3800f0e9d0e8e3a3800f10d10e2e37780a086630cc423b42df8e4e0b7a1c4c01518a90e0639288fa86ff1c848ea437d899e3d7a1bdc7270f5d0de674c8338863f17c458140778e8201da18ec31d063d0dde54b810086eb02d461e4373816a2ba21b8c72712a10dbe02b911086cf407c0a443659d2a03c2171cbff08990a16171828486c7171471a436185ba16da0fac07903e90bce2dd82f286bf1cac35e435d8e8243421add10d109104463a0811086b3250c05543558aca2b021a9d00501b10676131819c86871a3c1a1434f88b64482197c37106710cb62e08e46864f171c423431987aa04b210cc77f04310c5639e90ec85eb447408042ed9efe036216dcbbf02010b665f283388583288c0964135945603aa087c039021e07fc01c8134854f00e415342b38a7a018209ac1351b020a9c8449176855b150c03042a783fe04d457688fd1a4a2e3a14dc0dd184e28d45ff81fb064e0a6c14f82a70e221c3c05a840f0ccd03560ff8b79125a2b4c208871101a9052e0a58429118e034214ec995067e040214dc0dd06a20c92134c7110b8e081c2e28268851b16fc2e080e284d71ca43b2426981c60ca2000c00118cd099e000858e84b3000451042558002239a128c0011e850936000846e849300044844243800210fa11cc001190900de0008036846b00048db421980020862118c001161908ae000911e841f0004749420d80023852105c0011d910826000887e840700047f041bd80022e120dbc0010b2506ce0008fb0835f000475a41ad80023b4a0d4c0011d4506960008ee48307000475e418180023e020b7c001106d059e0008ed482c70004738415b800224a20acc00106c9055e000836682a300044bd414d8002233a0a4c001141505160008362826700041b0412d800226a2086c001142104060008a1681ff00044e740f18002277a075c0011325037e000896081b3000450140ab800227e2050c001143d02760398341197213ca043cb570bf902162708c2c80ff00046fd91451351018e03183e505ba1cf4050807f00f20214194873b053a081c1c2838d0b9a053c009408580fe01f41f2873d014211fc1508e010b0a01fc050873d00fa0f9423f82a11c02167414e8911010a0d341c4408580fe028439e807d07ca11fc1508e010b3a0b740428ebf17ea13c2042c0010e7a0b7403f8713014201f41f2847f053a24441218e2106ce103407f407f85ba02841f280850e7a021c0db807e812b000450b8a0b077a27e2043d05b01b20a32042c06307ca0b7439e80a1065202140ff81f720b61dfc7e585cd07f6004a042c2dd07ca0ca439e87130366082c2fb80de80c70f9416e873d00c60ca40428b9d12920a7404386430415021e000806305ba0f94194873d010a2e744a4829d176a093402b805304d2021c00f8ab7064607fc1a88fcb0bd603ac00584cb0992143c2148e92810f0b741f283290e7a021c89685bf1262002c36b8e01097a1c02042c2dd07ca018c194873d010a06bc14e837920b5021616e83e500c60c8c194873d0efe02ac13d86a5094a021457581ff012a2b9a042c0a10e7a0b741f2877f071a3f2c042814f00260274055827b0d4a129484584f4815700043bf82dd07ca1cf41c6814f00c60c8c19480f1224607fc1a583511f960f04075800b0996132428780ab1d2503c63bf82dd07ca1cf41c6814f00c60ca405080f102023f2c0428013178e027456e8e0082030b741f280630e7a0c8c57585bb012a1792078c3e505ba) (ReplayFast.packedGroup 6 0x14cc05d80df068a05441958b7f07720a64276408b83ee0874045429985aa107c2ab88bf03ee0876192821d02fe0a641fa453385aa0cac76182ff04ee20fa295c4f91c9e083a28dce4f00fd144e30680d88a1f2f4c5208a1a8a1b1a8c27b4507947e38bc372859489ef01642b084f102aa1d6a274d0c71de1137e6c4820318ad135620d8b90802b00545ee8a7700aa10fa262c0bd079a2d74215842300b201cc0fc87e4897f162c6f88072895f04a423e8bdd026111f61ea83ed0b92197223dc5c70f41119e0028d7888b341f4074445587ee10ca218ce0b014110b635c86b684cf170c36d8266885315a421c43979ea60162191c3d50cba0d741f2805884932ffc72b4085810a03c2065c0cb0192092206bcfab01ad0c16372911484cf0fcc32e42618b762b7a0e7c3f3081a10e20d4c12900c103de30a861102a103a65958c61177603a40d480f7039e15140a4810d02020ce40788ba70ada0fda0e7cbbb01d209848da861106a506a62148a83145a1c4435084f51bbe422a07bc0f7177603a4130835281ef03dc5dd80e904c218448da40f7977603a418a80f7006a003c0a4802b01b203c42d984e10352018c09682c5231e30b20d4cbbb01d203c427080d9029216cc0078261039e33ac0d44261977600e422c41cf858e3fac766834681d3073c5568db50b7e3d142848569072e1a8421484ed0a8a003c0748f030ec2224c5538b5101ef04045028611142503a60e78aad1b6a16fc7a28a9f067228543088a0680fb2ffc22b84df0016406c283402b8cd203dc015847d08f6040403e80e90609072630980fe81d31dec2ae875b039200b419680e883932eec2dd85ed039205440ad90b304cd07263ad821101d316ec5f88b1314ce30dc130407d8ef60ce42ae810d0e6e0f6c1a38305085a03c42b6832300f601f40e48151196a317474587db01d612bc03980e915d50c8e2168b2b04ce05443bd83390aba04342768cb518ba3b043ed80eb00e6081458483230dd110b63bd83390aba04340168cb501ca002c62e80a7040e0c8c0758391058e0cb40a8833b188a3242196d12f218e36b2191c07320ea0cb411b8e12860b2cac07f810d0c260362133c5bb14663b042f141c98b760fac25f40339ef24214191402b81ee07240158431006605ec0eacc27023a13c40728c5d0a0a367c5a6845682f71e0c205858317fe161c2c2811d09e213b462e8217098a142c5ec828d14ce08042238e3703aa307a019c02b039210c406c817b006605420ecc61b01fd063e2e08b488067186c019417b8cd2047425e84bb0d5a083a0bcc3d7026210ca019c11d01fd00ae3c18e8909d200ac2dd82710cd203dc26b8079003e119c0e4803300f616ec600840901ca115426e877f02f21c02019c7831d1213a401581d303b216ec82e80530cd203dc26b807b039230143688c0116e601ec2dd84bb016a00cc389817b031e02941598267088e080c191418f885a04ac223417b882205f46b484d5088d00ae274866901ee1e0c74485bb09ae01e400f846703920c143688c01080a01640bc818f160e00aa0bcc07b16e617ec20480b50e2604941f181790705049622384110566049460a817b065100ae25d802a860b16ec26b807900f62b4c15f870109ba039418244d7a3322b4c69a800b09ae1dcc38044e98f063a243348c3e82f305e419444cf800a3e92233c7831d1219a4233440f81ca103a233c405187e09dc6048e0485c7002c8cc8c7c83931e0c0e484d701ee19a474482e300fa1b4c2dd912f0e02289c15f42e38efe04047448339039201f403d854501ee19a400084cf07ee37042338b9705c5133e08e8e8888cf03c46a18893154e33dc107884501d507262ce81c8886b0a4c1c044318f063a22209c5c508a2104a207c5bb148d07262a280f70cd20fdc2ae855f1b823a2408e81c9184e142428280e5051a291c22b821704c213cc0ee806c8393047408080f1081e083c42281b30bb20722207c6ab060a00040e4430598023b0460242b587f2101c02c425d88ce132466e422f87ae04bc2088432845b103c64541ad8ad210ca08ac40b0a1103de33484e901ee06b408a85bb187e12ec82e81d500e6381208ac1ad01ee13a433481150586093411681dd03aa370462e8340845b0a8c0b78d6507560eb42ad842b10c22f8a08ac14901b206b4334812d09d203dc3c181010cea19dc00784cf01fe053415a8347072609746688b4503b612ec25e86a1007a01fc1178091022a07a411082bd1c0904561e285b317062034408881510a20db41b58637045a17cc21a84310229097612e80d8856b036407f82a304bb186c0a8422f878a065c0f7822f00e60dac182881706562c845c141ad829213a407b8783020203ac0d98259035a07263bf8338835b04b416286770b9e053433483cf1606008c47b825f037606645908c3f01b22c1452d814103921f8447540f789d219a423d81010ef61574276842b035a3f6c07b825c835b13a4334847b020215740a4877b067204340db8d05112a20140968b2109da10ac44d879f11262054392866f0ce2173c07582590f1e32d405381ad006e1d6a0d6c0eb029a0e3c1d983ff07fa06b417882b5027615c2267c4cf09d33a243c1847c899f047423d8b2b020113361c8834689970bfc18181db02b1131651a8f5d184d0fae2dd84bd225e07fc51985e30dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c65a80b104023d8c064821709024322009c017196a1574276807d01ca004c6cf8027165631741d780b50b4e201c5ff858300a6115c5ec8a670eaa00dc25e847e80a716ec103832d02ae0c94190850309d1009e00b8cb500fa0394009855d09da08ac6c287ad0836002c0648a8d01c6014c050844b064e171c0138b0881932a24050408d86923ff2045c351054d005e2ae807d01921eb40098cb509da106c0468017068e059c19c80eb01e20b1c3948391079203f405c80b100720d440cd81cb011503f607580a701be31ec19e82eb10022a4c695876507b606b200bc01300fa0324046855d09da106c65a8b2b0f5a321c05c80b1033603f4399801718261a442e5823f07720a5c0dc40fd81921574276841b196a01f43d68b2b0026023464380b1014212041028f631d16431c2ff408d8aba13b420d8425196a2cac3d68737076603f40b180b901620ec4286808d083e134c20684390b4e08b408240fd89da106c212830718f60ec2064c22b0aba0c44107408d8e6e1d6c07e836080fb1dec3c1818300fa15740468c61086102360648137002603ac19c818300fa157465a84ed02c6029c05c841b068e304c0cd80b10e520e4413685cb011a372c25388008193004c09b80eb025a0b14078810d067206dc0c182590aba052437e87251a0a2c9444a8b2120ee032463081490e4a341444984e310b20534055862114ea0a240cf8609096d04de0c1813716560de209bc18300fa1574595813702c615740098cb5158213b405c80590836304c13b80b116fa028425c825482c71ccc56087571ce904de00982590aba058c25f8c5108260bec44a880509e2029c6478136897f004c0c182590aba32d456083b3026d060e3c18182894f2a4c79044a3836a23c44c3448d995235ec332445d93a618a450a43b588160d566558438865f223c62d418380fa1574188822a80fb1e0c03e801304b21574197812d036e0ce406f810d01d611740788cb5076a31ec3938183060e0d1c1c88a7f121a30c42b48a3f01b1060e63084ed08360d541d884a71e1a060a22ec0eb058a037c2ae8b8d101a2c8456588951a0a052465a80a7060e1334175432f80fa004c2ae848d196a31841da80a718f611741838c4d097e2254251832f13f912fe59081630632028433e90028947128c2b48a3f014111760098c6109da106c1aa82591d32058c39383b118a231340c1845d094f3b9c6f18fbc87631cdc1d982e50a1a33643ad430798f6129c0aa83b1119a0c1a253cc131fea014c18344a395622432246cb0b190d01f63c1855d0026128c0db8339041e32d41da8c7b09da1c9c1158c5d085601f42468733175a16f434584a709ed123607580df025a29fc246407d802603ac1c7839100fa0d1a253c26d0cca473421f44a38aba08ac10784ed002632d401e8145075e46b46cf8dc70b4e142c5ff85831cda11fc8379114891b3ef4773802d0ad22cf203ec55d09da10ac62e87371a7a0b943b388a51fe601f21dbc17109e90ed61ed855d196a102c63d8432816f095424680a08027004c1db83b5033602da24fca15079226ea243c9551a562592209c41309e1121621f86668027393c0098cb482e3018461c8432815f05745684013817a02dc009835500b205c42ae8b2b09da139420d81d10b1612140728bb31b0a002c1008237037202bc6f544858f0602dc595855d0ef2028220fc737047a432c041801088270f6c241401382e2004c09b43fb8826114422184c30a090ebe24f91f085f731fc2b68d2b16663c1c69989ba844f0f3c68240b78f0602dc11542238176453a0b8c55d1ae205c43c18223076a0edc0cd81710f06088c01e84a301560ebc5bf810d05aa32d41dc82f70aae1dec04582268447043411180ab045613943108151039a3d3a113c62102a1088e0868b011656054410ec62d01fd05c60b8855d0e6632d405e8c1316fe240c2ab41fb91ea36ac181417182e21dec19c40af815e2a220b8c149016e02ac0968013079e1c943c1810d0dfa341486288951126226c5908aa110b229d42ae8e4f01be07ec0b880f10e6e09345c641718aba08a4235812d079e037c0fd80f1171a031c384824d05a20b3c18783af23a20a2408981710ad215b421c417181e2031c0a685010112002421d818902e107ee08680ab0c1203643bc822a815f057405740b7996a02f4350869f1f1d015616a81cd0115004e727821d0aba0bec113805500ae0cac28d80131fa6066c10e8783007a02dc11181fb1a7d08762ae82270026146c16a832b02ca0bf410e8fd2844f004c28d82d506562dfc0b282ff05fa02f402c81d71fa508760e68556816f00f411340138a36004c05b80df068a129c0a840138a36004c10e8151068a037c77580bb02ca09dc5bf8561229d0876195851b002614d42b082d5043a02f40cd421da2a20bfa009c77b0a360b54195852b01e2004c1ed8713043a05441798d23068a037406f421d87f60f6c28d82d50656397401e821d075e2dfc24284f5178632a420f80e308720c940fd83f0890b0b541dc84850116109c039421d8a360b54389832b05fe393425f40138a360b541958533017a02ec06f803d068a054429a8561043a1cdc1d78e2711c60bf460984bf19a6121c0094535876a2eca10ec51b0a6602ec06f834502a202f416a832b043a0bf45d981cd0533155c02c421d8a36) (ReplayFast.packedGroup 6 0x274a024c013019a011c0268049045601dc14f83af147e3a6c14b8569199a26ea03bc00f074227748da84e10ada022c7c489a7214e174420b4049801e188c0668047042201340248091027609fc4e583a11482007600e88871096201416d40498c460334023804d0092270c45a820f09c215b41d08077199a429c4d783c3079e0b041a88bcc80ef09fc2e8919b11ca0b02024c00f0c4603340238211009a13748dd83a102be29044438881111a212c4028a930f3e0b6c1b8801d0092466c36480770d122ee46e082fb001e17b40938d09050e0992093c5c30bda0f0c62683d107622fa40938075172a365405284a9048e11940054049801e276c2b685151f2a043c4ae401d801e29044408a9306e20e844438805003a22343cf88251112216c2d681b50faa1fe40c58071009211b40c68a730c8a03e436086bf114634dc15b805f1a11057e00780cd009a011c1d091bb0cd209fc33986810cfe175c8cd86c909420aac03b8881103a20040348403003a0ba417887a7059603e43de4077801e17b45498a4d06e201dc69582650662267203bc0130b8617b41e18c4d079e0f441d880770e82302c03a83870cba12a45e5843e827746c43648c35225611ec7118bff185103360098047009a284c31189d10026003c04889e10ada14544b1810f007211e44d58cf522d61094060800d00b1024626e91bb064e120413640478026013406689fb13fa25cc0af8ead0d2a004c4fd8bcf110e22045498371111a1e7c4128aa1100a2a9c4fb85ed09ba46ec09d84e10ada145402380910a8e0dfc23688dc808f011c0e082b116620bc420182cb031a1eec056413b801e275c438835a8123004c00789fb118213842b68d2b0a2a3c2c0488549018614bc10a813b08050246009800f1a861aac2b68293154a13841b889fb11821e943d1908d0f8606d425484b313ea0054048415f8026003c4fb89fb118217b4334827f0c6a1a5417789d709c215b426e8ead02ce057c24a8491197e0e8a0b3c4a112e6094c0e082bf02ce33f44da415f801e15b427089050d0601a42a4885f1102176443290ef11b9033616c804d02be047c12a86250c461a5445484dd23760e845e7888711022234425880515422a4c412879f06e203343ea87f905b601c40c58049031a145407c830700460d6a16dc253038a0e7c6e08707014e2bec2ed40cd801e0dc42f687c110ca06d40c086c905de25bc270856d1a8634ac28a8ccd154a0a4c36383c312d612cc5f480918a020244066418b801e1fe441d87a300e215240c5813b0a3213842b6852e836b0dc41c088df07a22bba0afc04d0cd2047c13f85c304aa189434a85d10d9222a4177896f09c223944b485ff186a08142228515129610b405885d50c3e13ba08fc01305b501364c5861d08ae262c4c8804d0c4626141ff89871e7e042626e803908f211a42128396809b004c007899108ae10c44c08997131622ac4ca888f0c462614245832f112a224c44d8b2115422a9c41388590f3e3f640208d8d0fea1ffc4c18109009a1d2a084c4dd23760b942e186c905de0d744c384e10ada14544a6803910de1344234842f002a109428080b100b20304084404d8026003c4ca85491156151c3d387a30422263c0da80030d56237c360826d0ae601344c384a302be138416882cf023d000e007863f0c7a3354239800319f50cbe0078981132e0cbc6f18aa48917004c4c58623130a10c44478457132e2654334827f0ba21b24177898711e21454628894d022233f401c84d1001613748dd82f889032a24070919888af262c31289668863262c30e898b132218943118967130a44340878f40885b1374564441f801e08e420f87d083c7003c0f14421867a037a20fc013058e122a094c013062a42fc1638063136901f60948bb900f9104e20584dd0b4e3f5c219440187aa1b242e185fd088a02d452c410f86a2043a1ffc40b147d0f6e009800f13f609fc520400f8026003a156c5c3055a112c21091688773057438942ad864e2b1c1e5893d01c20fb415643b3887210cc0128efa80db01b427a43b185ca11142fe429f853e08aa1d7c39b04550e562b689c287230b541a5880a871b1b24496437995a609521b3c1b716390d8616e84de86933d544db898d04ca1d8c19bc2871fd90cb64eb90211a850c961ee8264862316b42e9836713710c1e1b289d685f71d8c1e78c0a854f102c613429b867a0cec06f829b02a10a862058504853f028422585c3230d0a5e050822d04a90a3e050844b11a50136200804d07fd0a262e181ff072906be19e81af0676037c045815084db112c8898bff147d08b62258a3f064e161c5ff91b10a16444c1728f5701c60a84688838c844f1c9c5498a4d157215ac1b886b30f1d081e19b8b828403305c00541cb8822002a0d6ce251c3a05fc147419f915a10b203ac0750d8d060e4fa89fd13ee089c4d041699c3e30020b3c3c907220b1c1748acd10020aac5498bb10e01058e1648168826f281c7c38ae2820b26ec8878a0881fb0c5419582590676056c48840dd87da1352064c3e500c201f6257812f0d99014e0fc8604804f05c4276401798f601b466140138ef61e0c03e855d002e32d407284ed002628d46c480dd0812002c05a80b104023d8c14f802716560c0473481d30371009e03e8017002603742ae84ed146a102405a80e51b12)) (q (ReplayFast.packedGroup 6 0x26d424a8a69005e26841548919028e098c482404787ae0fe434380c88037005c00d860b0efe287200dc0170142182c00d401d8d9a02ca00dc01b008e005c4c68a0700d2207c89484dd003a0fdc03b840b0b4e061c71c8f551f0e0f5c613841280ef0fdc26e8353224e103423785a71f0e061c71c401d801e005c00d8a0700d244a4311881f131a0e8444981e3101a1bbc023821100ee007431a8349005e268c7c382c5064900761d0827f13fe00745e7407789ba281c4ec83530ada00e4893813702862fbc2af8ff080d3003c00b898d07422314553800515f233245e78cf7136e27fc334867f0a8a1d04034889f045e01f40648139028e1b34219832300b2008c206871119ae12744d14069802e26341d08aa715f227fc00289b7179e2b2c462806913b244a42eb802f1232268a034c00f154e33245e7867f00d21e5c3df8acb0742354427088290596175c17885150159006e0098017003500be009874105ba03946c286cd0016305c1f08247070a00bc47a8bcb029e045421f90b080d7003c3d183130fde328a023cdeb002f011c00b806b0efe170c36c89f700ee082c147835908f617f41e58039088a0be203bc77f041227da035c013001e011c4fd8017062a00d4094827f13ea1dfc4fb8209020e2034105872f13ae321c270803901163ab41ed83191a0e34044438889014e20143e9885b05d216a42dc806b08f617f42ff8445089207f462c800a80d7084401a85ed0d561b8c372800b03223cdc060830d198a095c0f9831b0fd611c4035407587960fa405f40478c3a011a031c0131d4d011e0098075008e005c18a803500ee08ac043872f13ba138403185c30db21ce489583cb017e17f4273807b02ee111426c843f1121018e009800f141216b405a8063134e0b146758a40816b26ec0828462810f00d4334827f05c2170c36c912b079642d405f85fd09ce05dc22284d9087d01de3bf801680eb005c3bf8254808f005c009877f1425005e02380170c3a27f200bc07500ee02d402386ef009a03bc084820b002e26d4002815f1126048200bc01301ba0f542e183f7045e021c8ce908f158620cc278889104f6090413a8279002e0fcc19a415f808e1bbc077829f04160424460807500ee01342f68005101e207c1ac88870116201409783188243003c1fb86690de21d8c0438f0a8213187402340ef808e013430e80ef1126041e55383da81df011c05a80750c3a082c1ff80470dde321c045818281af327469d40b5808e1bbc1158047009a01d403b861d016a170c6b5800f1182011c377804d0bda275c2b68c87011626847cb8901079e226c402879f054902d630e86ef13ea433405a823b12b2022c4d040b593ea14544eb8a3f089646c4193856917b231c45d340778026446c02340758412011e03a89fd008e188c4e94047808e01d450a83ff13c601dc0848eda80ef2f9403ac047020e01d44fb801313f63ab403b89c70a22145c4eb895901ae045203bc027016901d603b80750455021e1ea822f04ce333a03ac04707ee041c02685ed07fe2774043863500ea08bc1e540758026003c50989bb093e00141408b5b1572207c2bb833700e9021e009800f13ba284c02683a1020e3ac44438881236a2c84549808b1dce13f48b04077820e011c03b804d07ee05c41eb822f2332009c09380ef0b86048409d8bb9010e06a2077c27f02be024e00782c1041e0b1407783a114822cd468088871102024c59080cf9526003c1e78aa50ec62ae40b684fd019d049e1fb822f23320f5c1da8126804f0fdc117919902121374092840d001607f415d9113004e0514112845f1c8905c60268f6b016a05c48cd86c9189a062c2b48411081a429c325800a83170f541fb835482e3003c13f874d11022234549879f0c4626bc7b089cb1146394c5ad8e3915721b0407c87d8816b042426e80b5189a04942b48411081a429c0058669149e09fa092c3f70b4e3f5c21982b30e1a0f5485a8b7309d902d61fb919b016a120c27840b5802607fc6f484dd237602d48cd870d15a613b48cc8b730249059e6d4905a80ef004c023810700ee188c4e8415f8816057a03bc013021201dc8ca4027a33613748dd83f7045e46641eb847b0262009a093c3d715a62de423d85c5193a124a083c013001e011c02685ed024e23044fd89f712e6041c5208887111a20143cf869502ce04bc4d080cd89ba46ec8f080cc825f0f3c15240cd85ca0fdc1eb812f0199059e4da8f0b1fda085457841078026041c4fd412784aa011c09383ff0d29057e1fb83d706a9049e026811f020e189434a896f024e0e844b483cf1dbe2cd2093c3f709ba46ec3d680cd0802049c1eb812f82e204bc09891990b8e45ea093c00f1ed61d344438881100a2a4c312836503020c444b5872d09f62cca083c66904fe0f5434a85c3020d04861eb86c904ce11f467e8111039605e2083c6c9085a197a066c4dd237633d4277803b020e048c058407795a228fc2258a89024211dc1f8404987da199a023c04d008e01244fe800f13ee01dc048813b138e0f6c553851710e2256480e89a080ef004c4fd8ead13ae13842b6835900ee14444e34077802627ec46082110bda116c3188855021e1f7c4d090bf079e2394853819d11ed0126009800f008e01340248a150432093c50789ad0b5a0b1428788870fa6138431189e30122) (ReplayFast.packedGroup 6 0x29c0b58c51189a0bac12e880110122a4c40981710a4214743c98187136e22cc18f899882d713b42158c5d09e207542c1817b042e10fc34286cd0cc209145ec40b9823a003a012c16b004a003c05c820f1776003a05cc40507ee00c42788c3f23ee02e4415416b804a003c2dd816b0816103c8d88115080a0fdc49e843305660f548a6416ba30e3eac08a40c3954e216405680690a8a122204dc4dd224d0096007811d01860404075833901b203fc0d9816d004a026c07881490056000421b802f110e22044468805163e2a4c3cf8ac50c36078c0af816b050606841e781f082db0404075814d07ee0d1c16383c9187623ba0b3ca0701db185c4e940c3801e047406180ed004a02520abc98d02a7185c4c241398212049e30b8104814b186430b896c81370fdc11785bd0d0a1b3423e88c8804b0fdc08e84f10816009404d80a5172e0c02076c3f7023a0334107802587ae0fdc012840b0765030e007811d018603b404a40f58a2203ea076c3f7001e0474073c20f019b00c425e91f681870fdc007811d09e2102c05381d50136029425e80c3131a18644b340c3834a3dac62882eb10022e5c52683011f4e18bc28b894a814b03440a98da081370fdc62e840b18de13c204ac0e705da1444530407b936e185c4d740718c0e21d43dc405f83da2c0a019c0d1225a12f404d40278c72231c841401d857e266a007c77f003a1bbc006833901d602ac080814d036607141a380270066003c07881510386189c07f80cd0ada017c01582390352221c440884b100a2a4c41285db162a2dd4061405f8b861b2465d835d040a03b2013c14d020202ac19c86ef038a0d1c09681b7058a049c12f802b0472062c0d48b35214e2a9c27f82b101e1003e006814d020202ac07586ef036607141a3919b0066009c015814901e206a42b68881214e2a4c1e1816d001e1aac4298166803b003406c833901d602ac080814d003a04b416281b7160623dc2f785d702be200c0d4401d801a02ac06c860d01fe183c19c80eb020204e40d9801d005605240008095035229c44438881111a212c4028a930f3e0b6c0f1816d1a5a12b402f82c90bf1007608081b301d60ce40a88139068e03642d586ef029a007410080f109c215b4052828701be01ec0d490a7110e220444683d107a6212c4028aa1036a2a4c3cf837b05b637843fc843b00e203d428041398dde04040a683990389049e0a681010046029c2e186c906ba3812013c027024d00ce16e802d06c203941018033001609a458c8156814b0d1c19c81010a8a37041de82310d12090444388810d561b0c362866103162a4c412846b059607cc09c407b89ba080416e87410cd20a8403d83e308ca0aa4277841b084a10fc543812b01490a8626e86690d9a044438082bd02790a1e26e8039224e050c5f78ff084d7172421f420187ee08bc03e81cf0401007607286cd003a2ffc226800b0a0a130453b402587ee0f5c20582a1184e10e42098024838b0b1c00283c9103e224c1358d0902be23dc0f184b5050e070c0e2863a83cb0e0c63d84f0839f0f540e7416785ba17b4377821115a607fc5bc847b0c661c342e281e506520dd422d8166857f001440684670bde2472007c00f0869021600780848027004c223429d80260a7204ac01301290aee00790f08563003c43842a980261fea152c01306ed0a7e009908e852f003c34e4293801e24da147c00f07b90a060098dce84eb003c56c426d802647aa133c00f0b6908d600982348463004c1184265801e458a131c0131e5509760078c9684af003c857424f801e2c92123c013092d08ee009905e8467003c82b422580260bd20d2c0130349085600782328417004c7844209801e09920f9c00f11a9072e0078d008383003c1ef416b801e05aa0dac00f199506a60078a40833b004c21e418d801e313a0c5c00f0fa5061e007870a8307003c3e84177801e20a20b8c00f121905b6007876082bf003c3b14099802602620a7c00f0a59051e007836c8273003c3b24137802626aa080c013020104a600989628243004c509410980262812083c0131435041600989d081f7004c4f040f9801e0daa077c0130775032600983be817f004c35340b580261aa2059c01313f502b6007874a810f003c31f4069801e18f2017c00f0e99006e009897c802f004c4df400d802e02843bf8013001e005c00d89f3131627ec4fe802f001a40845bb89f504fe0f6c6af8889110226d442d8a930c7a0cb45cd846b07ee0f5c214400d801e006c01789d713fa005c4f98069106a224c6f58a6906b213744378039224e10bc03d84c7098201dc2b684e11f2e140407d80c1001901de1fb83d5087101a6009801b005e27ec4fe801713e6262c553800507462f3c4da85450cd237ac534835909ba21bc01c912704ba110408886ac805f004c007801b13f63ab44fe801713e6262c46084f9005e40845bb89f504fe0f6c4448881111a216c549879f0c7a14c45cd81e3095a218c2bc84730a4e058c3e8402f8026003c27c801b13f63ab44fe801713e6262c4608069103e224c29881e314d20d3c03b837b10761464043802f13420f3c58185ef0ec5021e00989fb118226d478582c711de03e471c4077801e13e41fb840b07aa23fc219807d1e1501a60098635003627f4377801713e6262c4fd88c1154e2b2c00283a3179e))) (q (q (ReplayFast.packedGroup 6 0x2fe4046808b02c1008e0068315001e26440318461009900360318023067e003c090800d177618a4082402381aa0e84031833f001a16ec5dd803f0126008c39e86291c3e266c2f382c5037613b42a282748047008c03c833f001a018c5dd8ea0807f01e419f800d00c62eec06a85bb001e11fc107803f153a025e0f491f7106242cc5d78dc0812701e419f800d013e018a011c079067e00340318bbb01aa16ec0118629133622d416283cf11ee06ec2f28669012501e619f800d00c6028c04d80cf01da01e419f800d00c62eec04b40ed8146026c03c833f001a018c0078a15019f0ccc55f844f08462d1c24d84ec814701e4031833f001a2eec06a800f08ba028c23f8629060a266c4d7805b000a0f140a2803d101a365c0f340a38146018a04bc62913a501e619f800d00c62eec06a85cf0bda003c03c809b08fe08440118629133622d416283cf1606097c47b8199100a089c40e812e80471d7406a83a1067e00342e780630bda003c4658f89134e097c16280231606201459081a1042641dc04b881d01e6033a04dc33f001a018c007809a80f3035419f80ed0c52266c03c89ae81db003c4d380791375035619f800d00c62eec07685bb001e0352076c33f001a018c0078bbb01ce03b423f86291b5a114c4e940ed81ce0cfc00680631776003c0518a1481cf003c3ae809881ab11fc8978a3309923b0484a8702819b00d404c406380c60364007810d0c2603fc07b8459014102e62a385490f46045c05c40c183062202031c0c1026a0cfc006800f019a018c03840cd818204d419f800d001e00cc22c8f388183003c04c40b98fde085204dc09b07ae091c4528b4705c9028e00789cd0a22145c23f89dd12be46c4376409f801e27745dd85111399026e74083ed168d01e6162800507b20632038c62b0c2225d2031c45902e5017e11781cf001500ce500861912f1003e0078259006617b414e805f01d6035419d833d0d561b24368919902a2056c06f802b067239041f18d5f068d00ce3bf800f00e203ac2108071067203ac080800f067606cc0a8806300f200cc1fb80cc80f31a142de84bb097a0fbc2f2406380e203ac007833b02a2018c06c8259015601e404ac60d01fd01c6007808d001e2fe40388063130e096473980798136050c2af828680e30cfc0074063801e096402f810101d60ce40d9829b067a00cc15380de80bf1c5c007403f85823d9c002880d040d003e3bf800e806318d448240278012053a00fd1991c1100762dd8ad314660d442b18bcc801f00c4007801d1776007c02f803f0266083c01384050b7646646b9819301a201645cb8a270b4647da02fc00f003a2eec202801f0b7644b42af80e68063003c00e801f006201465dd820e80632eec2dd8031097630fc1c48fcd09ae02c40c8810a804f2eec01f8031060212ec5cb82f8804b16ec53387130f62307200fc00f003a009413085bb080a2eec8d8802700f2161c07282490a1200f40a2817f02ea0384081807100a2007c0d581d30e2637047028059002605540f240518b7630fc0d28da0804f46c413085bb2332002c8648a79163201c401388a50026014402f80d10d323654702405f8b76437486f8b19187e1c040ef82770b460792028c261004e22942dd800b21be4664018841d2319009e1308a79233246c42dd809f0146381427885090b36289a00ec025001e0074013810101d60ce40d980330e8216f406c814d02022d8c096805f16de05442ad855f225900ce06c814d0202052401580010b6606a4444888110b62a4c12b835f00d20dc45cd8d2d051611cc28f886302c61d4a013c025001e009c05c80631afe3a84176820f012a0e8430b89c3019a15142ad855f0bb244b42de86ba804f003c09380b902ae00cc072800f0172009c46281091f0e268c12f82c500462c8447b830b014e06ec06084f11cd20692013c0b9014a00cc07280b9001e009c0288139020900ce0198a07017203b2019c0b902ae02e401980ef02a727240a0c62f12e903be01980b9014900ce05c80ef139200cc7e340ef8172009400780ef020a009c09cc517025103be019800f01de014609c8517116a266c1e783a116de2c0c2a285ef00a104e630b895281df05ac2ad855f225a0a345354033801e009e06680270ab6157c2118032803b009437780ef003a04040a680eb067203641a382c7000a0e64406881f11262d6c1e488f70d8a0ff4695825b06f603c43fc82b701ca06f200ec00f003a049e5038617023a274a00ec01d021202e4093401d803a263405c8152803b04e40778025001e173c002889301720074072817105d90076002881f189a007446289a304be20140974139817201ea077c025001e04e4080814d01d60ce41a382c7000a0e6440f889301de0f24599837116b623bc47b8e3907fa096c00080a70376050415584b50f461a14702827d0a8e08a46f74139817204e405c81570172059c05c816d0a8a0094007817b1ece0b1c5a18c9905da22040dd86170abe270c53d84e10b52060a0bdc0b902da1514012800f1eda220403d8c99037605ec0d2c55f14f505ee1638813152616a42de8a6b03060df41468529189a1e4a00ec617003905b601280b902da35fc750817b00c5061e288810482f73d9c00282ed112605c65998617072905b605c81570172059c05c813901723dac012800f09e2) (ReplayFast.packedGroup 6 0x143bf86ef0c6a01b4006919b043231340548881041e3d9c5b48d70815300342f68a93149a34ac05489b0819b0034036813b0d29032e00286c90b8600b483a80e517720b8c228809d048a187c03740a981522672051c0a3019902fe0d68004814701b434a800d00da014e00286c907aa014c5dc8689017a101c27a8d490bba10244a0860080a7001405186c907aa170c32e865f08fa32742c580530c0201cc0fe824b128102a616683d9051e070410440a3800a1b241ea85c3120642ec02e406d801a2eec0364081800a00d42dd86d90e720d0c5c5892d0bfa25042248445090901b60368255000a028c0368081190d028e051872f0019029e1ea8e0b05590296002834b0511028e0368098813700141ea865080db1dfc036408f800a16ec82e407989ba170c36484a1186a10b486f884080db001403684dd001a2eec8dd858b00f201ec04d819d011e00ec0ac8cf5084a20f405f408f800a027c13c827b011d027e0028dc10446016204dc005001a01b403c807b011a004c5dd827f09ba46ec2c58c4d00b605641798712812f46a4002405b800a13748dd858b1776024c38086ab2332064404d80970a8a016a04bc005004a169c0e88569012e023a04dc0050322370411185a700b215a40be9009012f0e3c85382d88127001405d84dd2376162c8128e04811b001426e91bb0b160fdc83a80251ae213b40cd81d102b20494212816f1ac21044139907080f7001426e91bb0b1601ec25084ab04e609c40b7407b800a41d45dc4079800a003426e91bb0b162eec0368c4d0f9a024403a827f00ee01e4243807b0d56022c6e081d7057a1c041378ddf02ba467c039408b800a13748dd858b004a171c0fc8053158613b48d4845f078d01ee1328a6480f3224c5538d8d1d9d01de00284dd2376162c3e683f7024a13c483a802508220574007819b03f246640dc82bd04de107203ac00509ba46ec2c58075004a01cc6e090251bbe128203ac0050b86162c0fc81cd158606e411f91a880db013c006405b914e0b62027c00500a20b5426e804f003e00ec67a8cdf09a2016c00980631b8213ac8128ddf0e2617d43804063800a0b5426e80250b8e081453c91d708ca169c6b48aea80b713741fb8125004a104453c4051800a07fc1a580a8803f001426e91bb05aa170c65d801f040a009403983731b822ee481284a0809f00145dd82d5021e02ec1a6812310f900360068f39009e003422c8071000a013c0068bd11401013e00680a0809b35c400240438cf60012006c77f008604240068617007e0412021c099000a00340218a070c3225fc5a28965023a3fda021c00d0086001408e89c90a2e256c5a28140808700140268c4d001a013c02880431102363455786690a8a12ec0c7834080a300142de86850fda2b54018404f801a00fc03d404d801a00141d38045823a00c2021ca93149a099469685ef1fa2081c4d2403f8e3e0012018c0a502a500be588800480470b4c3c4400d800a00340118deb22520d6402187cc804700343058deb2252008c002402589ca0012011c08106a5007649d802e801b37ac00681090c1602ca007c00503ae07346e08298801b001400e800d001e41d405091290336137412984190b161f3462689330716008c4f989a1004a221c4408b21152624742f78264804b23045578d8d0a92151c018827e80470e4c30589a312b60b34011880d103e013c606402387262a9c40a8aaf1b1a051c2e8852502ed0076002907501ca0d2c0509129033613746c281d70832002c7778a2500e5003e002907507ee102c6b880a122521374323400d936e182c4da400785ce001600780630bda003408080eb03660434003832b04b20cec19e815101be4074078800501fa2f3419c83c30406007405586790782429c440856d15260fdc0af81cf0df900160068347001e018c00680eb000e06bc002833b02a2096419e80df1c8608aa002c00d01d604040028893000e0cec0a8825900c60cf406f901d01e217b40ad800f035e0ce41e4804516b634ac2b486ab0dfa035c03b4007801a008c03180e70672009439e85bb01d6001c09682c5020206cc0b486691c3e072c84a8b2c804b018c011800d068e03ac0808005103e003c0868007025a0f146078151101a16ec5dd802501e22a7457f8b83012e037a012c02300c62eec00680e706720c140038a9f005a016c8d8800b028a00f408180e0804700340758007025a0b1403180e7067200d4007810d020206cc05586790c420f040e58151110e220444680a7100a2c843cf8919037e008c1a3873d004a03c4270841f0316170c36c807504da16bc442877507860f9c1fe907709520abc0654025801a008c1a3800f021a02ac3108151000e039c19c8063153e1cbc2c2802d0296380c28280db0bf605146324023801a0404003812d01d6003c08680ab0782221c40289190c42054433c82c501ce0ce401a80631ca208ac2e98507010a14940c54007801a039c19c800f004600dc031876d0b76003c5dd802503fe44bc72183eb000e301c36c8279047617846eb806c800f2eec2dd81ff000e301a011c00d001e0434075810101560f04440806301ce0ce401a802301e2138420f85c30db20de200ec00d00c616ec56986ab007e0d1c00e8050807f003407584cf0201008e031800f04aa0a54115400d80c6003c006802304b2)) (q (ReplayFast.packedGroup 6 0x205413380228053024c0144047801a0d1c019804307aa0fdc02380fd0049011e1ea820f008b0fdc09b40438176051c0268e050e1e04e42798fa9029500ce0068011067200ac0008d5e803700340088339029200045b64015801a0532008c101001b006c0088015001a04cc112400d8efe006c0088133002a006c0948011001a047c0598623020a145407d839b04590056008801b026600cc12a877f00661a5412a801b0076004400680e3002a056426e8cf523761094083810301d602f403980d503350056019801b002a09fc16c869504aa00ec008800d01c6443467a84d1082a109403181070a8a13ac5b580ed110e0d640dd884b030216b42ed40158066095434a8011003600ec0068015008500ce023803304560114008801b0a0e321a02bc14f0049011e00680c9002204d407a84a5022e006c5dd803d02c1011604c80338066004400d81328067004400d8045007a00ca022c011001a038c26e91bb008a011c2af8dc1001e03b40a9807303f23e2a023c0450022003407180250b8e02bc0fc8046808b0044006810701c2035c212855b001e13bc09e808b01de07e437c821e8067058c107403187ae038c7f980f7157610ca008c0110062011479c80e900650116008800d00fa0112018c0110036003407185bd0276035c05e815f028200cc6448030802302843bf801100360d643058352802344a46f580a1001a018426e80db0832066c00780570242045c039823d00221c3474781f51b0a086c005846909d646b2008c00d047a038400d80e32196020c49e801102290186006809302420182068c3d707f2109c21c407d8192059434b80d1017a045a02dc05b01c21d04071807d0362016a002c00509e1050e39e803501c6170c0b486d902ba0a7c5f4814307d200420b6c5c301c602bc0fc900082d70f5c017814f02a6171409883b682c746c406d809d001e07e423d86f90441011e0768f8b017a066a00ac5c30d920d746e0802509a20052021c00d0086011a09bc4130769011e3a080e3008e01f4083813703c2058a0aac74102aa009402c8241091901866e0805480870184006401b80360034071814704aa010c23f41698e7a038c2e186d902220572038c0e3028d00ce038803282cf038c1eb871280371dfc00d40058772001205bc0b700090596151800480cb0194002416383f600120b0c4c50009057e2658004813b0274002405d80ba00120aec8c30009056e2c4800482af1fb400241558aae00120a9c15d0009053e5e4800482972f0400241478f9a00120a2c1650009050e18e800482830e9c002413b97f60012039c073000904e62c58004826f47440024135879a0012099c20d000904be81280048257377c002412786de0012092d0070009048e7f1800482433f9c002411d9eee001208bcee10009043e73180048217387400241099c4a0012083cd650009040e6b3800481fb240c00240f79682001207acb5d000902f605e8004817702ec00240f385aa0012077c2f70009001e00381c681db0c0c00240eb85fe0012071c2d7000903861d5800481af0eb400240d583a20012069c1d7000903260ed8004815f073400240938696001202fc3570009006e006801b000a02ec517830108563eda02dc2b500bd006e02d80b3015e189400d405b815e016c34a407981aa001202dc0af1bd6001405d80af09ba003416b8093237601346e0855b1bbe3b8403c870103a209fc8cc85a50b3a016c09580d30786061204fc0051dd6059413b83ad013d017e00283d705ae01f402f40af800a003416b87cc8153136c2d34061800a0f5c16b8fe300fa0ad402fc06100be0f9449f40a3800a0734142400d8e2e0032047c0051dd6059414084ec8033001416a805103fe389470e8e8b17be05fc83680191b4d01ee00280511c4a387400b8e8b075101de00280bb02ca3bac13b8e0480ab001406d84e50336003c0fb82bd043d00a600282d501ca41d400782fd01920af410f81f70fe5004e1ea8666801b00a400980fb030e01545dd800c802701540098029001a01dc08280050b7608341528a9f005a161412483010846405c03281dd046e32f202ac0290166015430e812080ef0034397801280ab1dfc009c0130131005e002834b03fe387480e8363007a015407140138052003400b8077020a028c03d80130052003407a8005080a098445287f7088625142c5407b802e0034047840500b2101c0544077801a2eec00bc0290166005c3118104802f01dc01481070416005c006804f026e0b3404680fb11e2098c03ac07500f5023600284dd2376162c05780911c16320c1284077801a013c036c077011900a600280e1005201b406b800c81cf00141c883cd16ba2d1411d84a5084600f402c858b098a09ec26540cd819a0012070c00d0052025e202808f012d036e83a800481af11fc066cb45041902a60028d710419028e047860712820e32014c0a90efe01b41158005014609fc03680290d2a03346c68887041e2c8483a80bb06ae1f340078e051d860b0c15e8c4d05820c240f49134805300140518029002601b40068bc923620272014c06d0052001410780d587ee35c2014c00500da00348d883f71ae2102c276812509b600a2067c005179213b404e855b07f503364d786231369028e05180a980da08aa011c5490a8e1e8c01180b8814701b405180cd0d2a) (q (ReplayFast.packedGroup 6 0x2eec001c00104560004007800d0016001c0048011016e095407884e10006038c0098dc10ab6034c08b81530fd1004e0038001001a00dc02b4011800208ac004872f000d003e01a80088017001c0ad8007001a0014007800b02a20024040821c801f000412a800b800e170c00587390db2003c07a8c0508f6102402e400f8002001c0058143001a0d1c0028011001a001c055800b0e72170c017812d0086037c15c888716422bfc078858500ca1c4a005c007019a002c0ad8006801700341a3800f01560ce40058013025a09340088005002a357c7288ccd0232046c0cf82968027001c07980a5021604240ff809302fe0e948ce8e8b07ea005c760808f1b51003e003815b001a0ce40078011001a04b41a383d500163334728856902261152007c007001e0f54085810902fe467400b80be801f001c0068339001602940db800f02da001c1ea80dd00e604c400d81270569003e0028011001a001c00080a5014e03c409683d50156002c2e18347049a0ae41c98d5f110e22043558b2110262e3407c80df045200e402f81250026012452a865f021e0f94058814b0169002e0028011000e00343348679026a02aa003c005001a036400381c88013000404c40078002001400680d9000e116430a8150800f00040504005800200340864003801a004411c8347049a03041ce40018006025c00040038efe0054008800d0006037c05580010bda0ce400c8005025a01fc0db8007032e002c078856d09c2031c5c38895112602245908aa110b22e34187850105a207a421780090c0a1aac3648a730291002e006800501560004046800f01fe189c0a84007801a0054002812d00320ce400180df000217b400380f10ada13840638b87112a224c107808916422a844138025171a14042a282d1059e009a003c0050006000404686df01390016001801d041e00740008019000e038c065802d01ca00148cc800b0e1a34d200ec00d0022006400380e30672000c055800100a2443426e801f007603c42688469029215b403185451b8213ac5b6812f02562c3a00cc007000600041eb8019008a01b4107401b801a06dc19c801b026200c200dc011071e041c853856901a205e2002c0cf000a0a44389401987ae026c0b3814f02d6054c2e283f9080e04c40938058800f003400880150672000c06f80ab068e001c0a8839307920d1400c812d049a006c0788aff101a2c845538815112a36347ec8aaf159e34ac33f813f113d006e0068011025a0f241c98001011a063455388151b1a0e7455780f90cd21b242a2822900dd006600680ab000e0544000804f0035001e0068011068e0ce400180df0002001c1e4812d001e03c457f880d16422a9c44a839d1a5601d4029400f8002000c048803d02c5001e000809300f60062001c77f001a004400a80ab0672001c0a88079001e0da400e812d036e0c5c01080f1170e22544498b21154e21640f58fd900821fd40118149005608e414988f10a92151c16887a70f4601ac001806711bd008e007807900021b2402a4021801a001c0a880ab0002382c00d401d801a027c00dc62701fd003e0068011002a01e4003833901560d1c1c983c900ee04b41268317001e03c42b688f1170e331c66685ad0b5e16c44498681102a02e2007c011079201346f9818c800f0034008800100f2010c0a3804d005608e416181390a8a46c404240018efe003400780070001003e006834700020364019800d0b7a1a140ab8ad503b20542003c0d900fa054430d803f01fd00060068011002a003c0788339003a15b4270802301b202ac2d58029029200ac000801b173611d42a48547112a224c4258aa710b2144c7ec8041010e01a402587e3034611cc41680210c1e001c2ed4029801a02ac023802880ab1d0407180bb009a37042ad80e102560d74120811d028a01c2023c00d01e2038c19c8123028e370406f80471a862254590860d01fe009405180af034e04b403f81b703d23472023c011008e3f6435586c30d8a016c02a80ac80b7004400a85490a8e01543d2805a808f0034078856d11022a4c119804680b7003400880df01e215b444e82df07a606240628899214e1ed4107838f02263fd401240558cd20444023c025041d007600680d9015600a40068011002a008c06c80ab0b560ce402d83f7029200ac0008047036e0d9c4538fcf1126123c5538fd90039011e006809300aa0252007c00d01560364014800d0022005402380610046036405585ab0672003c09681b70106052401580011a5a229c7e7889511261524291818b154e0aec1688fd90625020e0918082801f036c007809301ca04846018103032a37045ff80a88107370406d84ed1772016424c8a8702a9011e008800d09f2008c07180d9015616ac19c840b07ae016c0238149005600041e181b707a60f44061884d11262e6c2bc84b1158a183c0f4815101260c82030c061001a0544055860f01b101c6330876704d501860388022808f003400880d908160f5c02d81490056000469680c31125008e00680d90156008c014c60f02a1008e008800d068e00cc19c8043008e008c07884e10ada331c1218545012601541074023801a011c1a38033008618d406c80ab01b62ee4014807f012a003400a8011049a04b419c834707920e4c26e819b04a60af438086ab046a0994127889303de) (ReplayFast.packedGroup 0 0x1600040028007001a002407f80030c5a039c0a84009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477628 : (runProg 6 (evenMask 217) (s2477628,get4 s2477628 0) p2477628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h105 h106 h112 h122 h123 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477628 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z4154,Z935,Z935⟩,(R (R u32 Z1612 32) u64 64),(R Z2643 u116 116)⟩,⟨⟨Z315,Z3873,Z315,Z315⟩,(R u7 Z1113 7),Z1890,Z2771⟩,⟨⟨Z559,Z3971,Z559,Z559⟩,(R Z1319 u122 122),(R Z2196 u59 59),(R Z2908 u116 116)⟩,⟨⟨(R u71 Z730 71),Z4048,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,(R u112 Z2412 112),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3616,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1000 u116 116),Z1725,(R u52 Z2660 52)⟩,⟨⟨(R u65 Z405 65),Z3899,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R u70 Z1947 70),Z2797⟩,⟨⟨Z607,Z3988,Z607,Z607⟩,(R Z1370 u123 123),Z2280,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z806 1),Z4070,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1494 32),(R u128 (R u112 Z2471 112) 128),Z3341⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3739,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1039,Z1773,Z2723⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,(R Z1213 u96 96),(R u71 Z1997 71),Z2821⟩,⟨⟨(R u6 Z644 6),Z4010,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R Z2327 u105 105),(R u121 Z3149 121)⟩,⟨⟨Z856,Z4089,Z856,Z856⟩,(R Z1533 u96 96),(R u121 Z2523 121),Z3422⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3816,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1074 6),Z1832,Z2749⟩,⟨⟨Z513,Z3947,Z513,Z513⟩,(R u121 Z1258 121),(R u57 Z2076 57),Z2847⟩,⟨⟨(R u7 Z691 7),Z4029,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1423 u96 96),(R u112 Z2369 112),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z894,Z4130,Z894,Z894⟩,Z1571,Z2586,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3570,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z4158,Z945,Z945⟩,(R u65 Z1670 65),(R u52 Z2648 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3877,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1122 7),(R Z1901 u69 69),Z2783⟩,⟨⟨(R Z575 u108 108),Z3975,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1344 u59 59),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u32 Z745 32),Z4054,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1478,(R u112 Z2416 112),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3631,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,(R u106 Z1733 106),(R u52 Z2664 52)⟩,⟨⟨Z424,Z3905,Z424,Z424⟩,Z1158,Z1958,Z2805⟩,⟨⟨Z616,Z3996,Z616,Z616⟩,(R Z1374 u123 123),Z2289,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z824 65),Z4074,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2488,Z3376⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3763,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,Z1778,Z2727⟩,⟨⟨Z490,Z3929,Z490,Z490⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2833⟩,⟨⟨(R u6 Z653 6),Z4014,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1394 32),Z2339,Z3178⟩,⟨⟨Z868,Z4107,Z868,Z868⟩,(R u32 Z1538 32),(R u121 Z2531 121),Z3441⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3824,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),(R (R Z1851 u108 108) u116 116),Z2753⟩,⟨⟨Z522,Z3951,Z522,Z522⟩,(R Z1291 u58 58),(R u57 Z2083 57),Z2856⟩,⟨⟨(R u7 Z701 7),Z4033,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,Z2382,(R Z3237 u59 59)⟩,⟨⟨Z898,Z4135,Z898,Z898⟩,Z1576,(R Z2592 u122 122),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4162,Z951,Z951⟩,(R u65 Z1682 65),(R u52 Z2652 52)⟩,⟨⟨Z368,Z3881,Z368,Z368⟩,(R u7 Z1129 7),(R u6 Z1915 6),Z2787⟩,⟨⟨(R Z579 u108 108),Z3980,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1348 u59 59),(R u44 Z2231 44),(R u121 Z2943 121)⟩,⟨⟨(R u112 Z772 112),Z4059,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1482 32),Z2421,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3682,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1025 u5 5),Z1749,(R u52 Z2670 52)⟩,⟨⟨(R u106 Z451 106),Z3910,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 Z1174 32),(R u7 Z1976 7),Z2809⟩,⟨⟨Z625,Z4002,Z625,Z625⟩,Z1379,Z2301,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z832 65),Z4080,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R u57 Z2497 57),Z3384⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3789,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1056 u69 69),Z1786,Z2735⟩,⟨⟨Z500,Z3934,Z500,Z500⟩,(R u57 Z1232 57),Z2038,Z2837⟩,⟨⟨(R u70 Z668 70),Z4018,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R u112 Z2358 112),(R Z3182 u64 64)⟩,⟨⟨Z876,Z4111,Z876,Z876⟩,(R u32 Z1543 32),(R u52 Z2542 52),Z3465⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3833,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1095 70),Z1866,Z2757⟩,⟨⟨Z528,Z3960,Z528,Z528⟩,(R Z1295 u58 58),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u52 Z2860 52)⟩,⟨⟨Z709,Z4039,Z709,Z709⟩,Z1453,Z2396,Z3251⟩,⟨⟨Z919,Z4139,Z919,Z919⟩,(R Z1582 u96 96),Z2607,Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨Z983,Z4166,Z983,Z983⟩,(R Z1719 u42 42),(R u52 Z2656 52)⟩,⟨⟨(R u1 Z386 1),Z3885,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z2792⟩,⟨⟨Z596,Z3984,Z596,Z596⟩,Z1356,(R (R u44 (R Z2245 u42 42) 44) u48 48),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4063,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2434,Z3328⟩⟩,⟨⟨⟨Z187,Z3721,Z187,Z187⟩,Z1032,Z1758,Z2707⟩,⟨⟨(R u106 Z460 106),Z3919,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1193,(R u71 Z1988 71),Z2815⟩,⟨⟨Z633,Z4006,Z633,Z633⟩,Z1385,Z2317,(R u121 Z3142 121)⟩,⟨⟨Z840,Z4085,Z840,Z840⟩,(R Z1528 u96 96),(R u57 Z2506 57),Z3390⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3803,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1067 6),Z1798,Z2742⟩,⟨⟨Z506,Z3940,Z506,Z506⟩,(R u121 Z1251 121),(R u112 Z2048 112),Z2843⟩,⟨⟨(R u70 Z679 70),Z4025,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u106 Z2362 106),(R u128 Z3199 128)⟩,⟨⟨Z884,Z4126,Z884,Z884⟩,Z1547,(R u52 Z2557 52),Z3472⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1883,Z2764⟩,⟨⟨(R u44 Z540 44),Z3966,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1309,Z2170,(R u128 Z2894 128)⟩,⟨⟨(R u71 Z723 71),Z4044,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R Z2404 u48 48),(R u128 Z3292 128)⟩,⟨⟨Z928,Z4150,Z928,Z928⟩,(R u32 Z1589 32),Z2636,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z937,Z4155,Z937,Z937⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3874,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),Z1892,Z2776⟩,⟨⟨Z561,Z3972,Z561,Z561⟩,(R Z1320 u122 122),Z2214,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z732 71),Z4049,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1475,(R u112 Z2413 112),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3619,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1001 u116 116),(R u106 Z1727 106),(R u52 Z2661 52)⟩,⟨⟨(R u65 Z408 65),Z3900,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1153 71),(R u70 Z1949 70),Z2802⟩,⟨⟨Z609,Z3991,Z609,Z609⟩,(R Z1371 u123 123),Z2281,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z809 1),Z4071,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1496 32),(R u128 (R u112 Z2475 112) 128),Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3746,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1041,Z1774,Z2724⟩,⟨⟨Z480,Z3926,Z480,Z480⟩,Z1216,(R u71 Z1999 71),Z2823⟩,⟨⟨(R u6 Z647 6),Z4011,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R Z2328 u105 105),(R u121 Z3150 121)⟩,⟨⟨Z860,Z4103,Z860,Z860⟩,Z1534,(R u121 Z2525 121),Z3424⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3817,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1076 6),(R (R Z1846 u108 108) u116 116),Z2750⟩,⟨⟨Z516,Z3948,Z516,Z516⟩,(R u121 Z1260 121),(R u57 Z2078 57),Z2849⟩,⟨⟨(R u7 Z694 7),Z4030,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1424 u96 96),(R u112 Z2371 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z895,Z4131,Z895,Z895⟩,Z1572,(R (R Z2588 u116 116) u122 122),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z4159,Z947,Z947⟩,(R u65 Z1673 65),(R u52 Z2649 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3878,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),(R Z1902 u69 69),Z2784⟩,⟨⟨(R Z576 u108 108),Z3977,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1345 u59 59),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u32 Z751 32),Z4056,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1479,(R u112 Z2418 112),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3639,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,(R u106 Z1736 106),(R u52 Z2665 52)⟩,⟨⟨Z433,Z3907,Z433,Z433⟩,Z1163,(R u7 Z1971 7),Z2806⟩,⟨⟨Z618,Z3997,Z618,Z618⟩,Z1375,Z2294,(R u57 Z3122 57)⟩,⟨⟨(R u65 Z826 65),Z4075,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,(R u57 Z2490 57),Z3378⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3778,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1051 u69 69),Z1780,Z2728⟩,⟨⟨Z493,Z3931,Z493,Z493⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z2834⟩,⟨⟨(R u70 Z661 70),Z4015,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,(R (R Z2351 u42 42) u48 48),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z872,Z4108,Z872,Z872⟩,(R u32 Z1539 32),(R u121 Z2532 121),Z3443⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3825,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1089 70),Z1852,Z2754⟩,⟨⟨Z524,Z3955,Z524,Z524⟩,(R Z1292 u58 58),(R u106 Z2161 106),Z2857⟩,⟨⟨(R u7 Z703 7),Z4034,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1450,Z2393,(R u128 Z3245 128)⟩,⟨⟨Z900,Z4136,Z900,Z900⟩,Z1578,(R (R Z2593 u116 116) u122 122),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4163,Z952,Z952⟩,(R Z1687 u105 105),(R u52 Z2653 52)⟩,⟨⟨(R u1 Z370 1),Z3882,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u6 Z1921 6),Z2788⟩,⟨⟨Z580,Z3981,Z580,Z580⟩,Z1349,(R u44 Z2232 44),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨(R u112 Z778 112),Z4060,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1485 32),Z2422,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3686,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1027 u5 5),Z1751,(R u52 Z2672 52)⟩,⟨⟨(R u106 Z454 106),Z3911,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u32 Z1178 32),(R u7 Z1977 7),Z2810⟩,⟨⟨(R Z627 u69 69),Z4003,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1380 32),Z2302,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z834 65),Z4081,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,(R u57 Z2499 57),Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3793,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1789,Z2736⟩,⟨⟨Z501,Z3935,Z501,Z501⟩,(R u57 Z1235 57),(R u112 Z2042 112),Z2838⟩,⟨⟨(R u70 Z670 70),Z4020,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R u112 Z2359 112),(R Z3183 u58 58)⟩,⟨⟨Z878,Z4112,Z878,Z878⟩,(R u32 Z1544 32),(R u52 Z2545 52),Z3467⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3835,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1097 70),Z1869,Z2758⟩,⟨⟨(R u44 Z531 44),Z3961,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1298,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2863⟩,⟨⟨(R u71 Z714 71),Z4041,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2398,Z3257⟩,⟨⟨Z921,Z4147,Z921,Z921⟩,(R Z1583 u96 96),(R Z2620 u59 59),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3613,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z985,Z4167,Z985,Z985⟩,(R u106 Z1721 106),(R u52 Z2657 52)⟩,⟨⟨(R u65 Z396 65),Z3886,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u70 Z1940 70),Z2793⟩,⟨⟨Z599,Z3985,Z599,Z599⟩,Z1359,Z2276,Z3105⟩,⟨⟨(R u1 Z798 1),Z4065,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u112 Z2463 112),Z3331⟩⟩,⟨⟨⟨Z188,Z3725,Z188,Z188⟩,Z1034,Z1760,Z2719⟩,⟨⟨(R u106 Z463 106),Z3920,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1196,(R u71 Z1991 71),Z2817⟩,⟨⟨(R u6 Z635 6),Z4007,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1386 32),(R Z2323 u105 105),(R u121 Z3143 121)⟩,⟨⟨Z845,Z4086,Z845,Z845⟩,(R Z1529 u96 96),(R u121 Z2516 121),Z3413⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3806,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1069 6),Z1799,Z2745⟩,⟨⟨Z507,Z3942,Z507,Z507⟩,(R u121 Z1252 121),(R u112 Z2051 112),Z2844⟩,⟨⟨Z682,Z4026,Z682,Z682⟩,Z1417,(R u112 (R u106 Z2366 106) 112),(R Z3209 u122 122)⟩,⟨⟨Z886,Z4127,Z886,Z886⟩,Z1549,(R Z2566 u58 58),Z3473⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3861,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1884,Z2767⟩,⟨⟨(R u44 Z543 44),Z3967,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1312,(R u44 Z2171 44),(R u128 Z2899 128)⟩,⟨⟨(R u71 Z726 71),Z4045,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,(R u112 Z2409 112),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z929,Z4151,Z929,Z929⟩,(R u32 Z1601 32),Z2639,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z4156,Z939,Z939⟩,(R u1 Z1653 1),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3875,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1118 7),Z1895,Z2780⟩,⟨⟨Z564,Z3973,Z564,Z564⟩,(R Z1321 u122 122),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z2925 57)⟩,⟨⟨Z735,Z4051,Z735,Z735⟩,Z1476,(R u112 Z2414 112),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1002 u116 116),(R u106 Z1730 106),(R u52 Z2662 52)⟩,⟨⟨(R Z417 u105 105),Z3902,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2803⟩,⟨⟨Z610,Z3992,Z610,Z610⟩,(R Z1372 u123 123),Z2283,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z811 1),Z4072,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1497 32),(R u128 (R u112 Z2477 112) 128),Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3756,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1043,Z1775,Z2725⟩,⟨⟨Z481,Z3927,Z481,Z481⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2824⟩,⟨⟨(R u6 Z648 6),Z4012,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1392 32),Z2329,Z3155⟩,⟨⟨Z863,Z4104,Z863,Z863⟩,(R u32 Z1535 32),(R u121 Z2528 121),Z3425⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3818,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1077 6),(R (R Z1849 u108 108) u116 116),Z2751⟩,⟨⟨Z519,Z3949,Z519,Z519⟩,(R u121 Z1261 121),(R u57 Z2080 57),Z2850⟩,⟨⟨(R u7 Z695 7),Z4031,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u96 96),(R u106 Z2372 106),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z896,Z4133,Z896,Z896⟩,Z1573,(R (R Z2589 u116 116) u122 122),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z4160,Z949,Z949⟩,(R u65 Z1676 65),(R u52 Z2650 52)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3879,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),(R Z1903 u69 69),Z2785⟩,⟨⟨(R Z577 u108 108),Z3978,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1346 u59 59),(R (R Z2221 u108 108) u123 123),(R u121 Z2939 121)⟩,⟨⟨(R Z761 u48 48),Z4057,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1480,Z2419,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,Z1742,(R u52 Z2666 52)⟩,⟨⟨(R Z443 u42 42),Z3908,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u32 Z1168 32),(R u7 Z1973 7),Z2807⟩,⟨⟨Z619,Z3998,Z619,Z619⟩,(R u32 Z1376 32),Z2297,(R u57 Z3123 57)⟩,⟨⟨(R u65 Z828 65),Z4076,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R u57 Z2493 57),Z3380⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3786,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1053 u69 69),Z1783,Z2729⟩,⟨⟨Z495,Z3932,Z495,Z495⟩,(R u57 Z1229 57),Z2011,Z2835⟩,⟨⟨(R u70 Z664 70),Z4016,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R u112 (R u106 Z2356 106) 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z873,Z4109,Z873,Z873⟩,(R u32 Z1540 32),Z2537,Z3446⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3829,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1091 70),Z1860,Z2755⟩,⟨⟨Z526,Z3956,Z526,Z526⟩,(R Z1293 u58 58),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2858⟩,⟨⟨(R u7 Z704 7),Z4036,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1451,Z2394,(R u128 Z3246 128)⟩,⟨⟨Z907,Z4137,Z907,Z907⟩,Z1579,Z2594,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z964 52),Z4164,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1693,(R u52 Z2654 52)⟩,⟨⟨(R u1 Z373 1),Z3883,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R u6 Z1925 6),Z2790⟩,⟨⟨Z583,Z3982,Z583,Z583⟩,Z1353,(R u44 Z2233 44),Z3052⟩,⟨⟨(R Z786 u96 96),Z4061,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1486,Z2425,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1030 u5 5),Z1752,Z2700⟩,⟨⟨(R u106 Z457 106),Z3915,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u32 Z1181 32),(R u7 Z1978 7),Z2811⟩,⟨⟨(R Z628 u69 69),Z4004,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1381 32),Z2304,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z835 65),Z4083,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,(R u57 Z2502 57),Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3794,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1060 6),Z1794,Z2738⟩,⟨⟨Z503,Z3937,Z503,Z503⟩,(R u121 Z1246 121),Z2043,Z2839⟩,⟨⟨(R u70 Z676 70),Z4022,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R u106 Z2360 106),(R u128 Z3186 128)⟩,⟨⟨Z880,Z4123,Z880,Z880⟩,Z1545,Z2548,Z3469⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3837,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1099 70),Z1879,Z2761⟩,⟨⟨(R u44 Z534 44),Z3962,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1306,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z717 71),Z4042,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2399,(R Z3263 u123 123)⟩,⟨⟨Z925,Z4148,Z925,Z925⟩,(R Z1584 u96 96),Z2632,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3614,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,Z1722,(R u52 Z2658 52)⟩,⟨⟨(R u65 Z399 65),Z3895,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u70 Z1941 70),Z2794⟩,⟨⟨(R Z601 u5 5),Z3986,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1360,Z2277,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z802 1),Z4067,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,(R u128 (R u112 Z2464 112) 128),Z3333⟩⟩,⟨⟨⟨Z189,Z3733,Z189,Z189⟩,Z1035,Z1763,Z2721⟩,⟨⟨(R u106 Z466 106),Z3921,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1202,(R u71 Z1993 71),Z2818⟩,⟨⟨(R u6 Z638 6),Z4008,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1387 32),(R Z2324 u105 105),(R u121 Z3144 121)⟩,⟨⟨Z847,Z4087,Z847,Z847⟩,(R Z1530 u96 96),(R u121 Z2519 121),Z3415⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3808,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1071 6),Z1826,Z2747⟩,⟨⟨Z510,Z3943,Z510,Z510⟩,(R u121 Z1255 121),(R u112 Z2054 112),Z2845⟩,⟨⟨Z686,Z4027,Z686,Z686⟩,Z1421,(R u112 (R u106 Z2367 106) 112),Z3211⟩,⟨⟨Z889,Z4128,Z889,Z889⟩,Z1552,Z2573,Z3488⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3866,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,Z1886,Z2768⟩,⟨⟨Z548,Z3968,Z548,Z548⟩,(R Z1317 u122 122),(R u44 Z2177 44),(R u128 Z2900 128)⟩,⟨⟨(R u71 Z727 71),Z4046,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R u112 Z2410 112),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z931,Z4152,Z931,Z931⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2641 u116 116) u123 123),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z4157,Z942,Z942⟩,Z1661,(R Z2646 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3876,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1120 7),(R Z1900 u69 69),Z2782⟩,⟨⟨Z567,Z3974,Z567,Z567⟩,Z1322,(R (R Z2218 u105 105) u108 108),(R u57 Z2927 57)⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,Z1477,(R u112 Z2415 112),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3629,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1003 u116 116),Z1731,(R u52 Z2663 52)⟩,⟨⟨Z421,Z3903,Z421,Z421⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2804⟩,⟨⟨Z612,Z3995,Z612,Z612⟩,(R Z1373 u123 123),Z2287,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z821 65),Z4073,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R u112 (R Z2483 u108 108) 112),Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3757,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,Z1777,Z2726⟩,⟨⟨Z484,Z3928,Z484,Z484⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2829⟩,⟨⟨(R u6 Z651 6),Z4013,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1393 32),Z2337,Z3158⟩,⟨⟨Z866,Z4106,Z866,Z866⟩,(R u32 Z1537 32),(R u121 Z2529 121),Z3434⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3823,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1079,(R (R Z1850 u108 108) u116 116),Z2752⟩,⟨⟨Z521,Z3950,Z521,Z521⟩,Z1269,(R u57 Z2081 57),Z2855⟩,⟨⟨(R u7 Z700 7),Z4032,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1427 u96 96),(R u106 Z2374 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z897,Z4134,Z897,Z897⟩,Z1575,(R (R Z2591 u116 116) u122 122),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4161,Z950,Z950⟩,(R u65 Z1679 65),(R u52 Z2651 52)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3880,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),(R u6 Z1914 6),Z2786⟩,⟨⟨(R Z578 u108 108),Z3979,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1347 u59 59),(R (R Z2222 u105 105) u123 123),(R u121 Z2941 121)⟩,⟨⟨(R u112 Z769 112),Z4058,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1481,Z2420,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,Z1746,(R u52 Z2667 52)⟩,⟨⟨Z450,Z3909,Z450,Z450⟩,(R u32 Z1172 32),(R u7 Z1974 7),Z2808⟩,⟨⟨Z622,Z4001,Z622,Z622⟩,Z1378,Z2299,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z830 65),Z4078,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u57 Z2496 57),Z3382⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3787,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1054 u69 69),Z1784,Z2730⟩,⟨⟨Z496,Z3933,Z496,Z496⟩,(R u57 Z1231 57),Z2017,Z2836⟩,⟨⟨(R u70 Z667 70),Z4017,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R u112 Z2357 112),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z875,Z4110,Z875,Z875⟩,(R u32 Z1541 32),Z2541,Z3462⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3830,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1093 70),Z1864,Z2756⟩,⟨⟨Z527,Z3959,Z527,Z527⟩,(R Z1294 u58 58),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2859⟩,⟨⟨(R u7 Z706 7),Z4038,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1452,Z2395,(R u128 Z3247 128)⟩,⟨⟨Z913,Z4138,Z913,Z913⟩,(R Z1581 u96 96),(R u52 Z2601 52),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3593,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z4165,Z972,Z972⟩,(R Z1715 u42 42),(R u52 Z2655 52)⟩,⟨⟨(R u1 Z376 1),Z3884,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2791⟩,⟨⟨Z590,Z3983,Z590,Z590⟩,Z1354,(R u44 Z2243 44),(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨Z792,Z4062,Z792,Z792⟩,Z1487,Z2427,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1031,Z1754,Z2704⟩,⟨⟨Z459,Z3916,Z459,Z459⟩,Z1186,Z1979,Z2814⟩,⟨⟨(R Z631 u69 69),Z4005,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1382 32),Z2311,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z837 65),Z4084,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,(R u57 Z2505 57),Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3801,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),Z1795,Z2739⟩,⟨⟨Z504,Z3938,Z504,Z504⟩,(R u121 Z1249 121),(R u112 Z2045 112),Z2840⟩,⟨⟨(R u70 Z677 70),Z4023,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u106 Z2361 106),(R u128 Z3198 128)⟩,⟨⟨Z882,Z4125,Z882,Z882⟩,Z1546,(R u52 Z2554 52),Z3470⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3841,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1100 70),Z1881,Z2762⟩,⟨⟨(R u44 Z537 44),Z3965,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1307,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u128 Z2887 128)⟩,⟨⟨(R u71 Z720 71),Z4043,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,Z2401,(R u128 Z3291 128)⟩,⟨⟨Z926,Z4149,Z926,Z926⟩,(R Z1585 u96 96),Z2633,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3615,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z999 u116 116),(R u106 Z1724 106),(R u52 Z2659 52)⟩,⟨⟨(R u65 Z402 65),Z3896,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2796⟩,⟨⟨(R Z602 u5 5),Z3987,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,Z2278,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z804 1),Z4068,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1492 32),(R u128 (R u112 Z2469 112) 128),Z3339⟩⟩,⟨⟨⟨Z190,Z3735,Z190,Z190⟩,Z1037,Z1769,Z2722⟩,⟨⟨Z468,Z3922,Z468,Z468⟩,(R Z1210 u96 96),(R u71 Z1994 71),Z2820⟩,⟨⟨(R u6 Z642 6),Z4009,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1388 32),(R Z2325 u105 105),(R u121 Z3148 121)⟩,⟨⟨Z854,Z4088,Z854,Z854⟩,(R Z1531 u96 96),(R u121 Z2522 121),Z3417⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3810,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1073 6),Z1829,Z2748⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,(R u121 Z1257 121),Z2060,Z2846⟩,⟨⟨(R u7 Z688 7),Z4028,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1422 u96 96),(R u112 (R u106 Z2368 106) 112),Z3231⟩,⟨⟨Z892,Z4129,Z892,Z892⟩,Z1553,Z2577,Z3489⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3868,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1110,Z1889,Z2770⟩,⟨⟨Z556,Z3969,Z556,Z556⟩,(R Z1318 u122 122),Z2183,(R u128 Z2905 128)⟩,⟨⟨(R u71 Z729 71),Z4047,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R u112 Z2411 112),(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨Z933,Z4153,Z933,Z933⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2642 u116 116) u123 123),Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477628 ok2477628)
