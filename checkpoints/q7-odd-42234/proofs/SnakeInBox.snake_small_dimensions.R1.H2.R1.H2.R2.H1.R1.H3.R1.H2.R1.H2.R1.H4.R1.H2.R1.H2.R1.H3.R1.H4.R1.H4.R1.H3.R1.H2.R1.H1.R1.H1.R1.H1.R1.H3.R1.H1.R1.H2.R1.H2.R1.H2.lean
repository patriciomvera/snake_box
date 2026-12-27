import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2477628 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762366017710) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 999917328870719638)) (node (node (lf 1433745) (lf 2072817) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 14227767303) (lf 129205167055019) (lf 129205167055019)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 47830433718291) (lf 3309861) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 100067638165556) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 7315693637)) (node (node (lf 837756402579759250) (lf 3391829) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825655833) (lf 126458467762266) (lf 3825655833) (lf 3825655833)) (lf 16174948557) (lf 62129722712165))) (node (node (node (lf 873787397950718084) (lf 16175194289) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 1106053) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 136903762026649)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 16912449543) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3277107) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 7315497035) (lf 7449927719)) (node (node (lf 12684861595) (lf 3277149) (lf 12684861595) (lf 12684861595)) (node (lf 16711622809) (lf 139653412798566) (lf 16711622809) (lf 16711622809)) (lf 14295916691) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 14228168788) (lf 12282355879) (lf 12282355879)) (lf 1144019321196232862) (lf 12765570287955625000986)) (node (node (lf 12013723795) (lf 3260687) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 14362001425) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 140202699612367)) (node (node (lf 10330428900450345598984) (lf 3522875) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101716973625493) (lf 131953878499386) (lf 101716973625493) (lf 101716973625493)) (lf 8707854109071898132676) (lf 7584145481)) (node (node (lf 4228112407) (lf 3342697) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 119311307530437) (lf 9298226494919463764140))) (node (node (node (lf 1417361) (lf 210015244501054) (lf 1417361) (lf 1417361)) (node (lf 96768164659336) (lf 16912523388) (lf 96768164659336) (lf 96768164659336)) (lf 6644359235) (lf 51133398294605)) (node (node (lf 99516071190675) (lf 3522841) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 17046683665) (lf 16040452263) (lf 16040452263)) (lf 119310502125705) (lf 999920078052524192)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091763) (lf 125358553464916) (lf 105015777091763) (lf 105015777091763)) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 2214830105) (lf 3391859) (lf 2214830105) (lf 2214830105)) (lf 68723570860077) (lf 1540282755446358038) (lf 110620845065368920025317422)))) (node (node (node (node (lf 548883) (lf 9372022478413690945710) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 3506557) (lf 12013854883) (lf 12013854883)) (lf 1135011022429847708) (lf 119311441764505)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 14630469639) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111478853827) (lf 14832803997)) (node (node (lf 47832446984211) (lf 3260711) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 117659824472116) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 13134568224772871192612)) (node (node (lf 1946378261) (lf 3539285) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 138553095848026) (lf 8120639541) (lf 8120639541)) (lf 5839167571) (lf 68726792478821))) (node (node (node (lf 303109) (lf 16174948529) (lf 303109) (lf 303109)) (node (lf 15369347237) (lf 1187973) (lf 15369347237) (lf 15369347237)) (lf 69823216672815) (lf 136903761928345)) (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 10200743953) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 14967070935)) (node (node (lf 7895918115861830975622) (lf 3473717) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834789) (lf 128655075131446) (lf 33538661834789) (lf 33538661834789)) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 12684861589) (lf 3277151) (lf 12684861589) (lf 12684861589)) (node (lf 33539064487979) (lf 139653681234026) (lf 33539064487979) (lf 33539064487979)) (lf 14698569923) (lf 139104127639757))) (node (node (node (lf 13490135177) (lf 208915598639164) (lf 13490135177) (lf 13490135177)) (node (lf 127005338427555) (lf 14630821978) (lf 127005338427555) (lf 127005338427555)) (lf 4228259873) (lf 121510733439179)) (node (node (lf 7748434236364146507923) (lf 3490067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 15301640209) (lf 4228243495) (lf 4228243495)) (lf 8486430125394151096454) (lf 9371950412022486253726)) (node (node (lf 119307280507029) (lf 3408193) (lf 119307280507029) (lf 119307280507029)) (node (lf 828761849185206420) (lf 116561655005256) (lf 828761849185206420) (lf 828761849185206420)) (lf 5302214727) (lf 8121000009)) (node (node (lf 10805829787) (lf 3457387) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 121510330671253) (lf 69826572574827))) (node (node (node (lf 1417373) (lf 17114718431) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 68725718605853)) (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703087) (lf 102264782405656) (lf 7583703087) (lf 7583703087)) (lf 972888033719779464) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3457353) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 136353669906516) (lf 101717107859607) (lf 101717107859607)) (lf 16040845519) (lf 13355929156955920744490)) (node (node (lf 10805813401) (lf 3539315) (lf 10805813401) (lf 10805813401)) (lf 8389107765) (lf 119311441748167) (lf 140203907735783)))) (node (node (node (node (lf 1335429) (lf 7584210993) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 136903762043081)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 15435874311) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 84023517546408279781031942) (lf 3244331) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 128654940913716) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 15369535652)) (node (node (lf 4093911069) (lf 3473751) (lf 4093911069) (lf 4093911069)) (node (lf 101717107974297) (lf 131956697071716) (lf 101717107974297) (lf 101717107974297)) (lf 6107619411) (lf 62129722662957))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 52233044189211)) (node (node (lf 3422773267) (lf 3195149) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 12214255633) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 14967038159)) (node (node (lf 1253401) (lf 3408183) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782356) (lf 139650191573046) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13758980293) (lf 130857387475110)) (node (node (lf 1302559) (lf 3375461) (lf 1302559) (lf 1302559)) (node (lf 11584834534455804051482) (lf 138555109113976) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 51132995625029) (lf 132507057823917))) (node (node (node (lf 630801) (lf 16980484317) (lf 630801) (lf 630801)) (node (lf 12416508069) (lf 15436128358) (lf 12416508069) (lf 12416508069)) (lf 1441185969645944864) (lf 122610245001371)) (node (node (lf 46732801122323) (lf 3162391) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 15704342545) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 1827025)) (node (node (lf 88520954912905) (lf 3391811) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772796951) (lf 126457259802696) (lf 31339772796951) (lf 31339772796951)) (lf 7449731143) (lf 1925227)) (node (node (lf 12819095707) (lf 3342701) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 972894631594852500) (lf 69826572574799))) (node (node (node (lf 253969) (lf 140203706269886) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 12080021511) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 945866985711370435) (lf 12839492372788972978204)) (node (node (lf 117110136348821) (lf 3522847) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 119856968712216) (lf 16174686383) (lf 16174686383)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 120407194837147) (lf 3244363) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530070) (lf 125358687682646) (lf 855785096552530070) (lf 855785096552530070)) (lf 12396716465226540220432) (lf 130307900137643)) (node (node (lf 2885984291) (lf 3424633) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 122609976631495) (lf 140203773485287)))) (node (node (node (node (lf 1597575) (lf 13577312605488510795824) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 3539327) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228309023) (lf 16711885013)) (node (node (lf 401425) (lf 3326211) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 16107044871) (lf 4094042157) (lf 4094042157)) (lf 125908377247941) (lf 69825364451415)) (node (node (lf 100615985504407) (lf 3178801) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 139650057355316) (lf 12282388627) (lf 12282388627)) (lf 1053962173398212802) (lf 7449927779)) (node (node (lf 6241624093) (lf 3440987) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297241) (lf 128658296356966) (lf 136901614297241) (lf 136901614297241)) (lf 6107586579) (lf 68726792429613))) (node (node (node (lf 188423) (lf 2039929) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 12483338298) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200551833759) (lf 52232909905947)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 13422362641) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 17114587295)) (node (node (lf 31338296188951) (lf 3522871) (lf 31338296188951) (lf 31338296188951)) (node (lf 101716973740197) (lf 119859250413626) (lf 101716973740197) (lf 101716973740197)) (lf 15906513101) (lf 7584145509)) (node (node (lf 6375612447) (lf 3408231) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 1531274456545771540) (lf 9298240007368016167116))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (node (lf 11879620745) (lf 16107217008) (lf 11879620745) (lf 11879620745)) (lf 4765294659) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 3375385) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 16643981329) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 1810641)) (node (node (lf 7969822186296669536392) (lf 3227973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579666835947542) (lf 138551887888456) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448519) (lf 59930565173323)) (node (node (lf 14966841503) (lf 3408241) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 52232641470487) (lf 69826438324303))) (node (node (node (lf 647199) (lf 17114800369) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 12482723847) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 14832853149)) (node (node (lf 7822230220957683957892) (lf 3277089) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 131951596797976) (lf 3691421747) (lf 3691421747)) (lf 12175328513094859710530) (lf 6778806309)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 3539321) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 999917878962176198) (lf 140203773485231))))) (node (node (node (node (node (lf 286725) (lf 8855513644349823500462) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 14564384981)) (node (node (lf 1695889) (lf 2040049) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 14228185172) (lf 129205167022243) (lf 129205167022243)) (lf 97926090784102505085681668) (lf 139103053766813)) (node (node (lf 30238650343447) (lf 3162407) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 102266661453876) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 7315693605)) (node (node (lf 981871590655615122) (lf 3424597) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639543) (lf 128657491050586) (lf 8120639543) (lf 8120639543)) (lf 16174948553) (lf 68727060930667))) (node (node (node (lf 1089541) (lf 132507191877809) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 139269) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 16711885001)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 16912539772) (lf 11879686315) (lf 11879686315)) (lf 8412670172896167501956) (lf 69825364418591)) (node (node (lf 118209782145171) (lf 3375413) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538930286643) (lf 119858981978166) (lf 33538930286643) (lf 33538930286643)) (lf 5436448837) (lf 61029808365639)) (node (node (lf 14832345243) (lf 3342685) (lf 14832345243) (lf 14832345243)) (node (lf 1116994424628740248) (lf 131957099724906) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14698602707) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 14362001413) (lf 15503581351) (lf 15503581351)) (lf 1144019320927797406) (lf 12765561280206010400794)) (node (node (lf 14161207443) (lf 3293455) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 14362484822) (lf 3154468903) (lf 3154468903)) (lf 127008023044291) (lf 140202699612319)) (node (node (lf 10330428900450345582600) (lf 3277117) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103915996881045) (lf 136351925076026) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 8121016393)) (node (node (lf 6375596055) (lf 3359083) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 121510330785989) (lf 9298240007367613317292))) (node (node (node (lf 1679505) (lf 1720444884026638398) (lf 1679505) (lf 1679505)) (node (lf 101166211170440) (lf 17046683653) (lf 101166211170440) (lf 101166211170440)) (lf 97322144410151951708749891) (lf 68725718605909)) (node (node (lf 117108257235091) (lf 3162395) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 17046839422) (lf 16040583343) (lf 16040583343)) (lf 119310502109321) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957911) (lf 126458065109076) (lf 101717107957911) (lf 101717107957911)) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 10625473221738958618640) (lf 3424627) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 1540278906820018198) (lf 132507192090855)))) (node (node (node (node (lf 548899) (lf 1974385) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3539325) (lf 12013887651) (lf 12013887651)) (lf 1135011022027194524) (lf 14564384969)) (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 14630838362) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907571876035) (lf 16980353229)) (node (node (lf 47832447049751) (lf 3309863) (lf 47832447049751) (lf 47832447049751)) (node (lf 92484965266054652776169490) (lf 119858847760436) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3359063) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119897) (lf 139652607492186) (lf 66524279119897) (lf 66524279119897)) (lf 6107603027) (lf 68726792478797))) (node (node (node (lf 565253) (lf 1085498367919390896) (lf 565253) (lf 565253)) (node (lf 15369412773) (lf 10200743941) (lf 15369412773) (lf 15369412773)) (lf 69823216672799) (lf 9150562459341049888920)) (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 10201735192) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 14967070927)) (node (node (lf 7896026202252887867526) (lf 3506485) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661834773) (lf 131953610063926) (lf 33538661834773) (lf 33538661834773)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 14832345237) (lf 3318163) (lf 14832345237) (lf 14832345237)) (node (lf 34638576115739) (lf 136355548954736) (lf 34638576115739) (lf 34638576115739)) (lf 14698569875) (lf 139104127639725))) (node (node (node (lf 7379382255801213173892) (lf 1711436585126035516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 15301640197) (lf 127005875298467) (lf 127005875298467)) (lf 4094042145) (lf 121510733439131)) (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 15302008932) (lf 7449468967) (lf 7449468967)) (lf 8486466154191170060422) (lf 14967087313)) (node (node (lf 101715631349911) (lf 3440961) (lf 101715631349911) (lf 101715631349911)) (node (lf 846776247694688404) (lf 117661166649416) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 8121098313)) (node (node (lf 10805829783) (lf 3506539) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 990910679573217476) (lf 62129856929871))) (node (node (node (lf 1679517) (lf 17114718399) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 1187975) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 68725718556749)) (node (node (lf 99516339658901) (lf 3293467) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703085) (lf 109961363914776) (lf 7583703085) (lf 7583703085)) (lf 972891882211819656) (lf 7181492323)) (node (node (lf 10404369013426366930962) (lf 3539273) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 105015642841255) (lf 138552693194836) (lf 105015642841255) (lf 105015642841255)) (lf 8781650092566125297862) (lf 13355938164155175485482)) (node (node (lf 725166411895472272) (lf 3252619) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107757) (lf 119311441748119) (lf 132507192058063)))) (node (node (node (node (lf 1597573) (lf 7584194609) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 119311441666201)) (node (node (lf 1187857) (lf 3260675) (lf 1187857) (lf 1187857)) (node (lf 4094009387) (lf 15436144742) (lf 4094009387) (lf 4094009387)) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 87421443301523) (lf 3260715) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (lf 1053955576194228418) (lf 129757741613220)) (node (node (lf 6241394717) (lf 3490135) (lf 6241394717) (lf 6241394717)) (node (lf 136901614297269) (lf 136354743648356) (lf 136901614297269) (lf 136901614297269)) (lf 5839151171) (lf 68727060930637))) (node (node (node (lf 1613957) (lf 203416228479026) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 12214255621) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866543) (lf 51133398278219)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 12215001142) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 17114587351)) (node (node (lf 18143619768341) (lf 3424567) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363446580124630417428) (lf 109963645616186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738507) (lf 15503769766)) (node (node (lf 2214846491) (lf 3391845) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455803985946) (lf 139654620758136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 51132995624981) (lf 139104396091597))) (node (node (node (lf 237573) (lf 16980484285) (lf 237573) (lf 237573)) (node (lf 12416589991) (lf 15704342533) (lf 12416589991) (lf 12416589991)) (lf 1441185969377509408) (lf 120410684874907)) (node (node (lf 29139004497941) (lf 3211543) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 15704662122) (lf 11879702695) (lf 11879702695)) (lf 4899528773) (lf 1826977)) (node (node (lf 6789122479188201341064) (lf 3424579) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307680279) (lf 128656283091016) (lf 34638307680279) (lf 34638307680279)) (lf 7449862223) (lf 61030211084387)) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 990909030104334484) (lf 69826572574767))) (node (node (node (lf 385041) (lf 17114833145) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 12080701492) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 14832853205)) (node (node (lf 6641530511650192507012) (lf 3178785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 125354526933016) (lf 16174686381) (lf 16174686381)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (node (lf 828762948696850582) (lf 126458199326806) (lf 828762948696850582) (lf 828762948696850582)) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 3422855203) (lf 3449251) (lf 3422855203) (lf 3422855203)) (lf 95509714816837451367415836) (lf 122609976631447) (lf 131407411994831)))) (node (node (node (node (lf 1335443) (lf 16175194349) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 57349) (lf 11611185315) (lf 11611185315)) (lf 8523341879) (lf 14564368537)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 16107233392) (lf 7315267629) (lf 7315267629)) (lf 7822338331541218279556) (lf 52232909938719)) (node (node (lf 118208171548823) (lf 3211569) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 102266795671606) (lf 12550824099) (lf 12550824099)) (lf 1679437) (lf 6913024071)) (node (node (lf 85837127663781805736280084) (lf 3490139) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416622745) (lf 131956831289446) (lf 12416622745) (lf 12416622745)) (lf 14430150867) (lf 110016382146554406048989228))) (node (node (node (lf 319495) (lf 25233924152) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 13422362629) (lf 11745419427) (lf 11745419427)) (lf 860289795624386718) (lf 52232909840411)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 13422960712) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 84626873552489231146975240) (lf 3359035) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101716973740181) (lf 125356808634426) (lf 101716973740181) (lf 101716973740181)) (lf 14832738501) (lf 8121016421)) (node (node (lf 2080595991) (lf 3424615) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 1531270608053633044) (lf 9298240007368016167084))) (node (node (node (lf 630829) (lf 69826438225983) (lf 630829) (lf 630829)) (node (lf 12416491657) (lf 16643981317) (lf 12416491657) (lf 12416491657)) (lf 5033730115) (lf 990912328639266970)) (node (node (lf 83417800140907063963435012) (lf 3408153) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 16644186232) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 1810593)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437233557518980268054) (lf 139651399532616) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966989007) (lf 59930565173291)) (node (node (lf 8191210140627843104918) (lf 3457393) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107771) (lf 52232641372183) (lf 69826438324271))) (node (node (node (lf 647215) (lf 2089209) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 12483354682) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 7822230220957885309060) (lf 3178789) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 136349643374616) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 59930162520133)) (node (node (lf 120407194820755) (lf 3244369) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825655861) (lf 138552827412566) (lf 3825655861) (lf 3825655861)) (lf 16174948559) (lf 129758144315562)) (node (node (lf 6644097059) (lf 3187075) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 999917878962176150) (lf 140203773452495))))) (node (node (node (node (node (lf 286727) (lf 9372026984762365821102) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913260) (lf 119311441764553)) (node (node (lf 1302663) (lf 139654890193136) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 14362001415) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 14832804045)) (node (node (lf 47830836387863) (lf 3211559) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 109963242962996) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 6778560549)) (node (node (lf 1286173) (lf 3473749) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 131956025983066) (lf 66524279136281) (lf 66524279136281)) (lf 8855378520966094717072) (lf 62129722712141))) (node (node (node (lf 73733) (lf 16175177937) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 1187845) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 14564270233)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 17046683655) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 12913148743045081579550)) (node (node (lf 118209782210711) (lf 3391797) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638579237) (lf 125356540198966) (lf 31339638579237) (lf 31339638579237)) (lf 6241787981) (lf 61029808365607)) (node (node (lf 10805813397) (lf 3162463) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 136355146301546) (lf 1531963) (lf 1531963)) (lf 14430134467) (lf 130307900350669))) (node (node (node (lf 1630343) (lf 208915598770268) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 14362386518) (lf 15503646887) (lf 15503646887)) (lf 4228358193) (lf 12765570287405265141786)) (node (node (lf 12013756563) (lf 3326223) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 14630469649) (lf 4228243499) (lf 4228243499)) (lf 127008023109831) (lf 140202699579599)) (node (node (lf 84122774184073) (lf 3350935) (lf 84122774184073) (lf 84122774184073)) (node (lf 846777897163571364) (lf 138550948364346) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 8121098341)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 121510330785941) (lf 1957999))) (node (node (node (lf 1286277) (lf 1720444884026638398) (lf 1286277) (lf 1286277)) (node (lf 101166882275464) (lf 17046741118) (lf 101166882275464) (lf 101166882275464)) (lf 13356277955) (lf 51133398294557)) (node (node (lf 99516339626131) (lf 3195163) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 98966247473176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972891882211819716) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3375433) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091751) (lf 128657088397396) (lf 105015777091751) (lf 105015777091751)) (lf 14966972615) (lf 109411845445267746617638954)) (node (node (lf 10805829789) (lf 3473779) (lf 10805829789) (lf 10805829789)) (lf 4094074925) (lf 1540282755446259734) (lf 132507192090831)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584211053) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 801734203301724323) (lf 3359103) (lf 801734203301724323) (lf 801734203301724323)) (lf 1564735) (lf 16711885015)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 15301640199) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 16980353181)) (node (node (lf 84022336846697872777953286) (lf 3162411) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 125356405981236) (lf 12282405043) (lf 12282405043)) (lf 129207314800843) (lf 15839568068)) (node (node (lf 6241361947) (lf 3408215) (lf 6241361947) (lf 6241361947)) (node (lf 8120639513) (lf 126459138850916) (lf 8120639513) (lf 8120639513)) (lf 5704933443) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 10201636888) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309487) (lf 1794139)) (node (node (lf 5570207763) (lf 3227913) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 12080021521) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 17114587355)) (node (node (lf 7896026205551489900678) (lf 3522869) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (lf 7315628109) (lf 15973802182)) (node (node (lf 14832607389) (lf 3342687) (lf 14832607389) (lf 14832607389)) (node (lf 94902964506261946789871642) (lf 138554572243056) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 8043744303020015894674) (lf 139104396091621))) (node (node (node (lf 237585) (lf 1711436585126035516) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 15301910628) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969646010416) (lf 122610245066955)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 15435874321) (lf 7449600047) (lf 7449600047)) (lf 8486466157489772093574) (lf 1827037)) (node (node (lf 119307280507017) (lf 3522881) (lf 119307280507017) (lf 119307280507017)) (node (lf 846777897163456660) (lf 119860189937736) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 1621357445350457416)) (node (node (lf 12819112095) (lf 3195245) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 8117540287063797563540) (lf 62129856929839))) (node (node (node (lf 1679533) (lf 17114587327) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 10200743943) (lf 58827831894059) (lf 58827831894059)) (lf 14161600707) (lf 68725718556701)) (node (node (lf 117108525703317) (lf 3490077) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124826914795126800) (lf 116558433779736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 972891882211803272) (lf 6913024067)) (node (node (lf 87421711769747) (lf 3162443) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 139652204838996) (lf 105015642742935) (lf 105015642742935)) (lf 1712209) (lf 131407546245323)) (node (node (lf 1335331) (lf 3375481) (lf 1335331) (lf 1335331)) (lf 8389107741) (lf 122610110881991) (lf 132507192058031)))) (node (node (node (node (lf 1204359) (lf 62129722499121) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 3473791) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8523341883) (lf 136903762043033)) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 15704342535) (lf 7315234859) (lf 7315234859)) (lf 125907840344261) (lf 1826911)) (node (node (lf 100615582834835) (lf 3309867) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 136351522422836) (lf 12550856883) (lf 12550856883)) (lf 1053962173398221003) (lf 129757741613220)) (node (node (lf 4093878293) (lf 3359067) (lf 4093878293) (lf 4093878293)) (node (lf 12416639129) (lf 138553766936676) (lf 12416639129) (lf 12416639129)) (lf 5839151123) (lf 68727060930605))) (node (node (node (lf 1105927) (lf 1728691) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 12214902838) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866527) (lf 51133398278171)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 12482723857) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 14967038111)) (node (node (lf 31337759301653) (lf 3473719) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464594523139899412) (lf 116560715481146) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480331) (lf 130857387475110)) (node (node (lf 2214846487) (lf 3424613) (lf 2214846487) (lf 2214846487)) (node (lf 11584825526706189451290) (lf 139654889193596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995510293) (lf 139104127590605))) (node (node (node (lf 630789) (lf 16980353213) (lf 630789) (lf 630789)) (node (lf 11879637129) (lf 15704563818) (lf 11879637129) (lf 11879637129)) (lf 1441184869865881632) (lf 999920078253867210)) (node (node (lf 46731190542357) (lf 3227927) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 16107044881) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 1810649)) (node (node (lf 7969714099905612644488) (lf 3178821) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307581975) (lf 131954818023496) (lf 34638307581975) (lf 34638307581975)) (lf 100949364644900102929465414) (lf 61030211084363)) (node (node (lf 12819095703) (lf 3309935) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 990910679573102740) (lf 69826438324327))) (node (node (node (lf 647185) (lf 17114833137) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 12214255623) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 14832853197)) (node (node (lf 7822122132367603810436) (lf 3211553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080961229026328720) (lf 126454038577176) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 58829979607107) (lf 1876069)) (node (node (lf 120407060603027) (lf 3408207) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 128657222615126) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448525) (lf 130857723322570)) (node (node (lf 6644080675) (lf 3473785) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 118211661586583) (lf 131407411994799)))) (node (node (node (node (lf 1597587) (lf 132507192107185) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 1105925) (lf 12148056227) (lf 12148056227)) (lf 8523341871) (lf 136903762026697)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 16643981319) (lf 4094009381) (lf 4094009381)) (lf 8412634141899923931268) (lf 69825364451407)) (node (node (lf 118209782161559) (lf 3244337) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 109963377180726) (lf 12550824083) (lf 12550824083)) (lf 5167996997) (lf 6913024039)) (node (node (lf 10805813403) (lf 3178845) (lf 10805813403) (lf 10805813403)) (node (lf 16711622837) (lf 136354877866086) (lf 16711622837) (lf 16711622837)) (lf 14698586323) (lf 132507057873125))) (node (node (node (lf 581639) (lf 16711884985) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 13422862408) (lf 12282290339) (lf 12282290339)) (lf 1144019321196298414) (lf 50033349713947)) (node (node (lf 14161191059) (lf 3211535) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 14227767313) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 140202699612375)) (node (node (lf 10330428900450345598996) (lf 3391803) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 6913040457)) (node (node (lf 4228112411) (lf 3457383) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 12544200348022960848916) (lf 8855504637150434525356))) (node (node (node (lf 9887797121271134814212) (lf 210015244632158) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099600830600) (lf 16644087928) (lf 828759099600830600) (lf 828759099600830600)) (lf 6644342851) (lf 999919527894007962)) (node (node (lf 83418980732527781374738436) (lf 3424537) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 16912449553) (lf 16040452267) (lf 16040452267)) (lf 110514274869385) (lf 1777873)) (node (node (lf 7969822190145161560200) (lf 3162439) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835849238) (lf 117661971955796) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 61030076801099)) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 1540282755446358086) (lf 69826438291535))) (node (node (node (lf 9961593105864873607174) (lf 2089201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 13422362631) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 138548666662936) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 139652339056726) (lf 31339772813337) (lf 31339772813337)) (lf 14027432137) (lf 130857655943338)) (node (node (lf 3422904355) (lf 3219847) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 972895731106496662) (lf 140203773452463))))) (node (node (node (node (node (lf 286739) (lf 9372026984762097385646) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 3473789) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913244) (lf 136903762043093)) (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 14362402902) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 16980353237)) (node (node (lf 47832447000599) (lf 3227943) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 116560312827956) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 2214830107) (lf 3490133) (lf 2214830107) (lf 2214830107)) (node (lf 3825639449) (lf 136354072559706) (lf 3825639449) (lf 3825639449)) (lf 1728595) (lf 62129722712109))) (node (node (node (lf 172037) (lf 16175177905) (lf 172037) (lf 172037)) (node (lf 12148121765) (lf 1089553) (lf 12148121765) (lf 12148121765)) (lf 69823216705567) (lf 16711884953)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 17046757502) (lf 12684992683) (lf 12684992683)) (lf 47833655337027) (lf 12913288357382577569822)) (node (node (lf 6715326495144419672198) (lf 3424565) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638579221) (lf 126456051843126) (lf 31339638579221) (lf 31339638579221)) (lf 7315529805) (lf 56631493189671)) (node (node (lf 12684894365) (lf 3211615) (lf 12684894365) (lf 12684894365)) (node (lf 34638710399003) (lf 138554169589866) (lf 34638710399003) (lf 34638710399003)) (lf 14430134419) (lf 130307900350637))) (node (node (node (lf 9740205138888510980100) (lf 208915598770236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 14630469637) (lf 100617059360931) (lf 100617059360931)) (lf 4228358177) (lf 122610379350219)) (node (node (lf 14161240211) (lf 3391763) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 14630920282) (lf 7449468971) (lf 7449468971)) (lf 7896134315035445444742) (lf 140202699579551)) (node (node (lf 101715094462613) (lf 3375425) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163571348) (lf 139650460008506) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 7584129097)) (node (node (lf 86441664369572614550798358) (lf 3441003) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 119311307415701) (lf 62129856929895))) (node (node (node (lf 1417349) (lf 1720444884026638398) (lf 1417349) (lf 1417349)) (node (lf 101166882259080) (lf 1187847) (lf 101166882259080) (lf 101166882259080)) (lf 13624713411) (lf 68725718605901)) (node (node (lf 117108525670547) (lf 3244315) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (lf 936859236700815496) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3424585) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091735) (lf 131955623329876) (lf 105015777091735) (lf 105015777091735)) (lf 16040714439) (lf 13355938164705535279146)) (node (node (lf 10805829785) (lf 3506547) (lf 10805829785) (lf 10805829785)) (lf 4094074909) (lf 12617996332616565440534) (lf 132507192090799)))) (node (node (node (node (lf 1204357) (lf 62129856946225) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (lf 4228341815) (lf 14564384921)) (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 15301927012) (lf 3288703019) (lf 3288703019)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 84023517438318590189256710) (lf 3195179) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (lf 129207314768067) (lf 15839568036)) (node (node (lf 2214830101) (lf 3424599) (lf 2214830101) (lf 2214830101)) (node (lf 12416639157) (lf 128658162139236) (lf 12416639157) (lf 12416639157)) (lf 5704933395) (lf 68727060930661))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 12080021509) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309471) (lf 52233044189259)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 12080783412) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 14967070879)) (node (node (lf 7896026205551422750854) (lf 3359031) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782372) (lf 138550679928886) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432139) (lf 15973802150)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455804051498) (lf 139654083887216) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1744981) (lf 132507057823949))) (node (node (node (lf 368657) (lf 1711436585126035516) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 15435874309) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1441185969646010400) (lf 122610245066907)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 91277957943850287122169894) (lf 15436226662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8486466157489704943750) (lf 1827033)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 1621361844068057160)) (node (node (lf 10671579287) (lf 3309933) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 990910679573217428) (lf 69826572574823))) (node (node (node (lf 918828892453732484) (lf 140203773386943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 10201653272) (lf 58827831861283) (lf 58827831861283)) (lf 14161633475) (lf 12839352759550854397980)) (node (node (lf 117110136316053) (lf 3408159) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 117657945423896) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 6913024035)) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552530086) (lf 119861129461846) (lf 855785096552530086) (lf 855785096552530086)) (lf 12396576851988690042896) (lf 131407546245291)) (node (node (lf 2617548835) (lf 3408249) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 122610110881943) (lf 140203907735759)))) (node (node (node (node (lf 1335431) (lf 7583965233) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 3506559) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4228309039) (lf 14564368585)) (node (node (lf 270353) (lf 3293443) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 15704580202) (lf 3288703013) (lf 3288703013)) (lf 125908377215173) (lf 52232909938767)) (node (node (lf 118207768879251) (lf 3457327) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 138550545711156) (lf 12282388643) (lf 12282388643)) (lf 1053962173263995074) (lf 1892455)) (node (node (lf 6241361941) (lf 3391835) (lf 6241361941) (lf 6241361941)) (node (lf 16711622839) (lf 139653278580836) (lf 16711622839) (lf 16711622839)) (lf 6107586627) (lf 68726792429645))) (node (node (node (lf 73735) (lf 1720498) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 12482723845) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 140200551833775) (lf 52232909905995)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 12483436602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 17114587343)) (node (node (lf 18143619768329) (lf 3506487) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363464596172608667668) (lf 117660227125306) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 130857387475110)) (node (node (lf 4228128799) (lf 3457381) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 1531274456545771588) (lf 139104127590573))) (node (node (node (lf 368669) (lf 139104060407996) (lf 368669) (lf 368669)) (node (lf 12416508041) (lf 16107044869) (lf 12416508041) (lf 12416508041)) (lf 1597507) (lf 999920078253867162)) (node (node (lf 46732801155093) (lf 3277079) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 16107315312) (lf 16040468655) (lf 16040468655)) (lf 12101424440460528091144) (lf 14832836769)) (node (node (lf 7969822190145161576596) (lf 3195205) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437260579666835947558) (lf 136352864600136) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448523) (lf 61030211084331)) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (lf 4094124085) (lf 1761367) (lf 61030076833871))) (node (node (node (lf 385055) (lf 2089213) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 12214919222) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 16980353243)) (node (node (lf 7822230218758660702340) (lf 3244321) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 128653061865496) (lf 1466419) (lf 1466419)) (lf 12175256455500821782594) (lf 6778806341)) (node (node (lf 120409073885339) (lf 3457359) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 131955757547606) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027448521) (lf 130857723322538)) (node (node (lf 2886000675) (lf 3506553) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 122609976533143) (lf 140203773485263)))) (node (node (node (node (lf 1597603) (lf 16175194321) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 1089543) (lf 15369281699) (lf 15369281699)) (lf 8523341855) (lf 119311307448473)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 16644104312) (lf 7315234853) (lf 7315234853)) (lf 8412670170696942895236) (lf 69825364451359)) (node (node (lf 100615985488019) (lf 3309873) (lf 100615985488019) (lf 100615985488019)) (node (lf 6863008549520194945170) (lf 116560447045686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241755211) (lf 7449927751)) (node (node (lf 10537361557) (lf 3195229) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (lf 14295916739) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 16711876792) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 14227767301) (lf 15503515811) (lf 15503515811)) (lf 1144019321196298398) (lf 12765570287955625001034)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 14228267092) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 10330428896601853558792) (lf 3440955) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447573) (lf 128655343566906) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 8121098343)) (node (node (lf 6375596059) (lf 3228009) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 1531274456545656852) (lf 9298240007368015970476))) (node (node (node (lf 1286289) (lf 210015244632126) (lf 1286289) (lf 1286289)) (node (lf 101166882275492) (lf 16912449541) (lf 101166882275492) (lf 101166882275492)) (lf 5033746499) (lf 1810525)) (node (node (lf 86321931657363) (lf 3490073) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 16912621692) (lf 12819226791) (lf 12819226791)) (lf 114912455614601) (lf 1712289)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13893198023) (lf 61030076801067)) (node (node (lf 2214846489) (lf 3359091) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 12617996332616565440534) (lf 69826438291503))) (node (node (node (lf 1302673) (lf 2072825) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 13422878792) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 3227941) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 139648178307096) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3375445) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 125358956118106) (lf 66524279136309) (lf 66524279136309)) (lf 132505178579145) (lf 1941613)) (node (node (lf 6644129827) (lf 3375485) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 999917878962077846) (lf 9372026984762366017742))))))
set_option maxRecDepth 524288 in
private def p2477628 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x330451b831506e20f341ea8337071e28ba660c029187e32fe6578a2e997b12342e54c8b8f6e01ba5f1cc8b17c6319c0dd80530002286c20a841b02ce044447289fd11a52f8e6458be3148532ee34a885c9973130c3004be394b604e40dd80fd17c532de4f78cb5940628025f1c40d03ba00a40138447107627bc44e8925066e28bc5f18a33195f0c34639c38f06e12f8e0af80531446000450d841b081e105c5318a3702ce0c3c63988e50a862f8a64acc6d1245322e5218c8b14b6000c09c81bb01fa014c0008a1b192a28cc08888d3111a239465781669967181c41f4c65872e3192658c393107d32be1cb8caf149e3196122837318ca130c5e84c478056009c6234caf90f6298c1d28029004e32ac5178caf05f60cca657c923114e2834656c88310be1f3c52b4cab8c1a0e5c50e8023061a310c1b88241047a1104654cbd70d6a17ea653c59b0bf932765fc8922992b183464e82f919293276014802706ae24bc45389230666325663c8a2e9917290c0018139037603f4029800114363254519811111a62354446889111ca22fc0b38c9d1916293a652c59b10c2180c651c6950bf5328643e8a56991709146408a2f05f6322a64fc59b0c061acc2fd4c8b8052009c1228c8a993b1cfc52b892d10fa298a64dc6bf0c0124b65118a1b107627b44538a0d10c2217c2a9892c992b3254418883b193300ac01389ed13de229c44e8a0d130216ec51f859b0c0617ec34a86b310c2298a64ac3571923325449749078f8a1cba44ac6030bf5000e09c81bb01fa22540838003120d31d62ce8c74800728cc11880530006000450d840d059208dc482888d11ca059c1d583a706ea0e5c52d8029190228bc62ccc87065d241e07e81bb027222540838a33046200a40138c5914b60e5c621837506e628bc17b8315146e0f5c19b89071246293c453872f141a1f14435885f14c5316607e81bb027222540838a3319220bdc11880531446000450d8c8106ee28bc17d8a3702ce316421888e50a86298c44688bd107601f44f682cb1919324609c8895020e324264bcc5f10bd32564538c9393da20ea648ca33046203f40148027191732046454c8f8a1e1972483c053144600a401380030002286c19b8923114e24ec4c583af058608dc4828907111a224447288bf02d2313403e4c8590c21a5434c8a4718eb19cc32b492d8fbe01f2484c8a5125922561188139037603f402980030002286c44a8a43027206ec07e834f06aa242452d823118ea31dc5274965990a2602484c90912c932364538a0d10bd25960ee8a4f0462057c5128a1d00aa014c511802b004a000c0008a1b0e661cbc25284bd098a1f1451d874b14ae1fb43f4809114c61ad40ed885f087a28341d288a702ce259447188e509ae22244468979120a15c403d823892131c8439f890914ad322e5178c898666321e4928c85913a320e4f7883a98bf31bc41d490990fa20ec6388a62912b28cc08888d311ae223444a88e51212059c11b82c90586320451782fb18aa248c453893b18bd3206186838f06e526de4518986930b16ec4db89dd130931fe4c38c7d935e24aa63dca03130131e61ce883e98ef183441f872f073a21fc43d87c5145e297c531885f07d230ea63ac60d107e0e7443f888310f628bc52f8a5714c60fa43e78c3b10bd31ce5128a1d0d6630941e981db10e20b740484c7190be31be4f68c6d941e2832635c6bd0c0131a643f8a5e98cf21ec5314c65943a008c631c319062e0082630c9eb120d317e1eb83ae98bb0b2c42f4c5b914e24ea62cc31506ee315e5128a1d085e10b40484c5585f6314e01480270665311625e8c4498a3125c2764c4f931e27cc509496193d62582626c5910d2e12bc2ee4c4b894a1cca624c5870b75311e2c585ba988b166c30285fc9847308c4924c43861a0e4c1b94c41897a1cca489c8e913a6244a61fc2fb07be0cba61ec59b0c0e17ea61dc2f9141a284c453889f1246251c4998331089e04cc1ac4c39857609c24aac45b0a3a13dc242896d13f6255261bc7110e1e14f43d8806e986b1c44387853d0935309e2b38c2698671ff42b3809098630a0c3be4c2f8dca1e043b14c2d8dca1e243b04c2b8dca1e245f78761185327fc50789c2984f0b8c0484c25886a10cc0484c23940627ba5f3c10b02122f9a4dec9dd1379308606585b8983f083c3894c1d886a1b1c4384c1b82fe195a60cc8a1136d305e0838358982b30444c54c13911a0344445800c9823229c4bf4bff801a084c5ff4c0f8b5616a401046818d0201ba606c3fd17ed302e3bb877d056a14d40374c09917a301e02e88b1911a22c2602c8870019300e287877a980300345ffc05d110e27ec4574bfd90a60f2a5fdc9ed17f3283c4974bf78f561ea40374bf58a1a1b0432a4bf38846217a5f8c78f17df0fa44234bed897a17e25f5c4b317d314242384be7846608d45f2c00d00fa222c4fe88bc97c722345f0c8bd00f92f7e4228bdd913e28125edc4670ee92f661ca815a97af16942d3802097ab08fc3994bd3823a17f25e8c2450e652f3e0248262979b0e0c41d4bcb84561c425e4cb0f178f1cfc5894bc596c61cfc5b34bc381e203bc0378aab07022aca5e0c379068a2efe1c1838916012eee5dd8bbd97262e7439c8baa97772eec5c6873f17212eee39d8bb98e8a2e6a5dbc02f0172067c0c0807f00dd) (ReplayFast.packedGroup 6 0x227445088a3141a26044b488df028606d408888d111aa22244488979117e24b452788e5147e31942dd860b0d9e161c51d8601094a135c2a38cad0ae1151e2a2854691cb166c6528603081a17ec1bb86b111c924b6186892d081a31ca3d9c7b300dd26964fd89a4995b12f43a58a3a925f26c408180fd14b60e14521802b004e20ec4f689ef114e22744978a0d130232b4301860b147e28ec2dd8c4710623304531887d0e96295a660ca231436106c42f886106ae154c35282cb118b26b444dc07d11362312656ca5b070a20ec4f7889d130227b44538a0d14863304531841b1959330664f8c65147d32b66328ca5147d26c64d88107146603f46568cc099b70f7c1d84cad99b633546638c43081a0914527887b0c32298c51f8cad1822334266dc387145d33561bc883e998326c408380fd146621fc441887b14be295c5318cc1145e331c621830d0726103466a83d519b60d12660cca1081a33025ebc5a319ed26c652180fd136218345128a1d00460e041c38a33145e331c6218241047a2f5c2fe85fb0aca07640484cf9906216ea642c4650991319e20a841b146e321451949b198ce26c420680fd082a106c51b8cbf1465333e3ee885c98ef0be419949b1948618346338a43000603f44d88a3f10fe220c52f8a5718ca25fc4538a0d132a28740118ccf10c2217c1ed86950f8a1f2451b85fb14a6161c2d18bd7148e30c433184ef0c853196015802719f126c652180fd144a28742cd8c3d0bfa15944d886cd0d6a172c0488465099231dc6328a3298ef090c63b49b18d2a166c0158029097a293c4308a0d114e26c443f88830d9a297c52b85cb092e292c371878f0e11341e0bf83d29a0b1ebc0374d038f3a20aa472ca25143a008c126824b11c932a663689b091cb32a4048405391b62122001c00300a6239452d43a78efe211a1aac4970e19014e0018355020e28cc07e8053081a331c1d38a2e91b72f7449343a7881a057c1c388db07aa0e9c51b8d01862a0f32029c05318cd227e5ee898280a703f40dd800306aa041c5198053070e28bc6218245149e32b45178a0d114e25fc63c861919a228fa029c027004a050c46c88dd114e227c506894b00a533a6122872e90e70c5421883cc80a7057c227845300a6298c4398a5f19d20f6c2188a3680a7014c51180011436218442f86a10d320b04672435586aa000c4724c69897a1cb2472c38d004e009467a488d848a32021aac0530376000450d8355069e0444469888d11ca059c00180fd14b631a420683a7198e28bc1c388db8052009c0128143066e33ec46d4c6994b6014c0dd800114360d541a7811111a6223447281671486000c07e8c6899570b7c0484c6998d20e941c38a2f18ce21646554c1198222832634c027004a050c46e889f1296113c1ed8c6899ff33ec4a445478a8e217267ec8df114627dc41d4cfb9406249267cc5bb188e161c5238cf78d5217ea4d9ca03136533d641d814313ee33ce4d788de86ab0d545214cf18f9e217a677c4970e2133b625e85fe99d71f543944ce18926172a66ec92f141e251a612c89f13e1238e48c88bd93f6238a43cc9f113e6252a1aaca330702000c0dd8027004a050c46c88dd11be229c44f88a3141a252c4fb835519ba297c20680531446000450d844f08a60f6c51b816711ca223445e883b14b621e4531886110be0b042a9807c90f3289450e8a231436309443c854314ae0ba403e4cdd99ba28ca66fc1d90885330e430855310bd0d5646f88a313ee236c44e898111b2229c506892f06aa03f401580271986298c20d886106ae20ec34a883114b616ec61e8a3e998720ec6614cdd99ba298c20d8cdf08a50d561aa8ce114be237444f894b02be113c674c3d507d20f6c5178a3719cf0c3c1e64ce191be228c4fb88dd113e252c46c88a7141a3382672c07d02d222f4671c9fd11c933862298cdf19ba298a66fc85f1102204452b4cdd90e620ec52d4cdb848a08ac52787391495336641d8c5798de21825f1c5dd0aa2217209cc7d110b9000e5f18107146604e407e8003088e315a66bc3f90799315e2068c571076296c43d8a631983105451b8cbf872e321618a837098af1034014802713de22744928337197d000e6608be3020e28cc00181390376321452d887f14be220c43d8a5714c6328462b8a2e994300a401383e9066e248c4928ca1124d315e43d8a631106295c0af80531446000450d830d072633541ea83db089628dc0b38c5707a223942a18269111a22f403e87d310be0b3c50a89dd122d335643d8a631106295c6678cd1147e334e30c883e99a300ac0138cc8999f25fc4c089831943229c44e889f141a2524502885f089a203c4234c8599822f8c0838a33027232145318431146e21dc52f83db107627bc4f8889d113e28044a58847089a204c6504ccd84561c3a665c49900dd33065f180fd02be04e40838a331982298c0dd805500a6288c0158029004e286c6428a5b198e28bc43f8a5f07d20cdc4918925124e24ac453889d113e228c5068949140a261c42f8861089a21242ec86a10d320b042dd807d0cde22ec4fd899c999316242dd4cc7861a0e4c1b84c8597c604e40af802b004e20ec4f689ef114e2274506898110c2176434c85bb148e28fc2ce8c84998b0f6c4244cc19982330e43d8a5a998300a401388771076297c4f7889d124a)) (q (ReplayFast.packedGroup 6 0x37e41e643ab9ae2214442a887f15b61b54563865f1b9a2aec43b8ae307562b0c69cc0a3013a1cfc6e584ea8757028404e83ab10761cfc1bc83831a722b3a1d5c6990b2227bc4f889ed140627cc507899714260eaa6e6c87f0ebb1d2c56d43ab8eba190443082f702be10341d58dcc98a3028c04e8c5093b727744ed4e21861e20da70fc15d1555387618988369c370e6c5574c7d8b3617e24c3c98718fa0cc270cc41510bd385e3e784ab1c2b249442e4e13820e0e046d0841b1b660d62708c01b003e16b2707cbf912fd38363a58e0b8c4a2aea5f3c35917ce0d5a45fc8bf00f938266df83589c0f1d0c5674e058b362fb2701c783108938064a4844e9bff00740bf8d7e9bfb083c3884dfb870637da614cc290ec537ce32f8d3c913b22746f94df99b4620da6fbcd3f1a4d37d641a850f18060f2432e4df3940221126f8c4910e1937be04f809d073e18846ec4ded8b223682029c053065d37ae3bf870e9bd3197c4244de787be21226f2c0fd0bc136a641d8383071a36b45598aab022a03bc6d44de38b3e20da6f0ca0b12120cba6efc8070ee9229e5598ae3010201fc221892d141a229c4ff884907aa0fa41ed8aaf19ce2ada6eecacf1b8e2aea6edc09f013a0de41bf8385155e2aac3048dd981de05726ebc969109137564b4885c9b57028c04e87491b55374e04f809d023a0e640ad4dd185f20cba6e7c09f013a0de41c1838d15662aac08e860902b5340655b8d01156537361e68ab69b9712f45674dc9914e28344964dc78146027425e861109d53716308883e9b87035c1994dc1883624b41ab8dbf942636f64f98932937727cc4dd4db7813e02741bc838b1b6d1d764ca89df141a18fc419885d09de1d746dcc7c51b7136ee3e48db98eea2b4a6dbcaab023a056a6dac3d7076136ce4c989af126d36c64c68a0313c136be2c484ab08fe30562ee8c150b6d36b604f809d06f20e340ad8aaa91bf237c6c64dab89da2aea6d4c09f013a01fc5358129025e0e440ae4da791a227b26d2c70d1595368e03f805f018e060a6d0c1070bc1367e03f8a6b018604a26cacd95066136763e2882a9b3716242db4d99814202746cbc3971a31365646889229b271f2442e4d918b5606026c7c3d510ad36362c485b89b17028404e8379070a34e26c4c24b0e6d361e12587329b0b22043de88569b0727bc6c0c38d107535fe289865c9afb321c19b4d7b9432253622788a5914a25324c2c9850e1135e6180835897bb2f744da4d778b2622226bac1071ae7103c1ac4d7191022b5a6b7c789108d35b62c6858f1801352e3058d4a9ad70c4418980209ad3017c5148345069a0c4c07a4d678f8a1cb26b2c37908360d7226ac5e309aa04fa09ec1e101a604f26b1c00d120a222e4fe888a9813302403e4d61853a0a5e14b844c9abf12942f14d5d820e178a6adc29d052e11526acc10706b5355e17c83589aab1f546334cc981ae33226a9c3d7089d354634a80fd0c01353e1c48d4d85f60f5c1974d4b8e922aea6a4c24506ed22be457805c9a8f1c142dd4d4595c61f2456b4d4387d20e246a0c8491a7f32dc41d4d3d97be27c269dc89d1402349a69cc265048a2aca69bc5891a6b035c2dc4d3390fa2b5a698c38b1075301644e8a0117dd22264448c049a5f12ac2ee4d299a5227da696c74515ad34ae5048d29936e16e2693c3e91091349606b83309a4701f43f088c313562752690c26b04de190431f816102ca13d42788c009a3f1054431496d93f625b2203c4670a621282202c40700d2101268ec59d0cad346e42489ff114e28345f94d19848a099268bc5390a6e1c3268ac5a30b361a4a689c7ed1a2309243974cad898a32b2687c53b0935343629d84a08d071c4452646818d061a024e1c84d13fe229c4e189df0ec218dc4194d0b89761cb2653c609194d34261c4883a99ef08ec1314cc1847a0dca657c4bb195b1fac3964ca98efe1c32652c4a50e6d328624b85d49933103c11883569913294c3c48a4a98e71294118873498cf106c42f4c6584621cba511cc7b0b7d2606453898b0bb9228e451898114b526c64b4884493030de40018055145525a663689fe925f1f3c64648a394b6228c51780fd125e21fc441887b14be295c5318ca1081a319a49dcca90e1124be00183a1145524b620d8860924b313c2ee48e593e6263a46fcc150bb92346507898a9147000c5158447873e0156313883e800726c452d838d00aa041c51989b114b6000c07e84471146298a3d9c40107fe1eca451c029004e20ec4f689ef114e227449d89251402228c65788d1145d228e2188a37081a21dc43e886b14be295c1ed884707661dfc3c182690eee294a223c9b114b601540148027004a20ec4f689ef13ee229c44e88a3141a24944c088df19a2050c51f892d06660cdc17b844711c924b64d88a5b00aa20ec4f7889d1302334451f89ed114e28340838a3301fa28bc1868caf081a23964308699148e22862ce883680ab03f44d88a5b1486228402a48d1866e21dc1f48a5e91430e2c0148027004a20ec4f789f7113a228c49288df066e0ccc0a1844710623262448c029004e0be464445718456151e3ce870e80ab26c452d892f146628bc07e805514c621f452b873f111a293a02ac9b114b60e34517892f14660c3452180fd00aa288c0158027004a000450d883b13da27bc4fa89f7114e) (ReplayFast.packedGroup 6 0x256275bc2bf057a0d5a75ac28107953ace06583309d6320c46d0495793fa255a757c0b9033e03e2756c04902a53aae104820707953aa614383ca9d4f12943964ea5809218a40ad4ea3820e2bb2750c04909d93a7e4b488469403280c50088469d3b15f43704e9b8faa217274cc28307953a5e25a85fc9d2b122c3864e93896a17e2748c6bd10e13a3e2d188369d1b0f544234e8b8b222d7a744c79f0ee93a1e24a870c9a0b0f4c1e581a118151eee3d88d048f731ee403687ba92bb27ec4ae4e85848a0dba741c30108460ec2740c24b06ed39fe03580690f7910fe0ea81d9187910f621f808b087939f62158e7b8d46218273cc42f184d39de16e82869ceb1a44347806e9ce71a2c346806e9ce301ac03684029cdf0d241a281a901e939b61ed8b3e986b30d4735c0330e2139a61808e67881e0d5a732c2f7106d27864f088329cc7087c3874cab808632aa730c02f0066174272fc2ad0805397617d82f91635396e2cd86070b9d39660ea86009caf195c32c846f0a25395637186e5173122ee4fd88ba9ca7119c2894db1906636c42ee47b3949a1ecc5864dab805e00cc2e94983959e34e456f833915b62b2c69983ab0cbe19cc55f85890e8a1d2456b8abb198e211450289f3130627c42db883b08e6362c6d586251555394603e810d1182274c46b4e4f85f60cba726c0fd0bc5391e21883769c830be460b4d6b8f12211219ccd3306722b3c2eb80a3013a29ac04186d511062b5c6b58abb1c821ce45654e4189da13ac24584ce9ad70ce4567874115ad262e4bf8107141e262c2f14d03814602843f18d02941b18746284339875634cc051809d1452018c32f86770ce62b7c55f8589141a2aec31184eb09da12dc23984a1107e392c19c4c0f93e6260c2db4a0d9a661b3472083ab10f62b8c33b8adf0ce62afc2c485d70102018453580830cbe134472387c50fc62b5c7228acb0daa20fc19c8a0513fe27cc5078983141a303c42f8aab083635aa19cca2914d62114693877f155e0ce43874c0f945229ac2dc85b701ae11cc6078aae9c8b1e3c7224e4b913e16da724c9f31305391e39684c7003e16a4287877d0cba0a141e488369c8b11fc721c5b717bf2f7c4c14e4191062b4c69c8adf15ae1e0c32f884510f627fc5718a0f0f92283442f841b1b322aca4dac9f31369303e38883398672089460788369ad70e6455948dd93e62372699c3ab0cee35ac6998adb0c1a2b0a71ec41b1c7d35ae3668ac31a662b6c1d585a30bf603f42fc8e3d15662b7c32f888310f62b8c20d8e3f155e35ac42f8a11140628046628e21156d35ae56b85a30f9e2b3c2618d6a9c7f0be4693837b1c6938f65618d3315b60eac32f86730c1a2afc6e98aab15be38ec6588aae9c770fa406b83871a4e28144f98983124e0cc441885b892cf27cc4b34d33958634e46998e3b1c7938163028e049c7b0eac2d186cd0daa17ec08e8d81155538ee56f8d330cbe27bc5018a010756168c6938e25155d38a63a48aca9a672acc6998ae315be38a456b80a30142197c1c1841b107627bc4f88a0313e62804509884510be1dfc6ce4e398ce60eaa71bcd03159538d65028dbd06b124e64a789389c67106c1c18c969a6738a46994d7f803a02fc6bf4da98e761d0c5658abb0c0a36a2718caab023a2aca717c07f00be031606281809c5b20dc631ca2914d6318a715c07f00be0c5418c81809c531b544994e27803a130c09386009c4b0c3441b4e238f1e21126eec7c50eed376e23f85be9ad728a45358d6b106d36ee206885e9b73106c5594d398cee0eaa499c74b1a722aea1d5c05f00c60eac56589330d26220443f8ad70e8a2b6a499c687126536de637885c931f1f146dd493387562b1c32f8933131e2b6a499cacb110624cc56b8ac30e8e1ce46ee498f81461b545638adf07562b2c04e865f0e921d1439d8abb15ae2b3c275887d094a12f45718ac30d3216446638845131e28126b2c1551555331e05180a10efe1e2441587e315a524ce2c88adf15960184031888310f62b5c3e18ae30f1e1a6442289ff141e2654506863f10ba364c2778db8914f08fc39743ab8daa017c03183ab0d26331c36a83ab00be018c3498adf114e1b3432f89331ac936a63a18da89acb2b6c2cd8adf0bf636dc6b28aae9b6f349c50289f313e220ec6ed8db71565359607e8adf01420274115870f04ce09843bf838f046221145598a051b7a3592499c59b110624cc61e4d718f8a217a499cad71ae22adc4998d271c422aba499c0fd15ae37e466a89329bf32acc6e6c315106d24ce4ff8a0f141a28144f9893308360d7442f82310f8a1f3c3978ace9ae303f420a8cc5140a27fc4f98a0f1266283442f87c50f9e2b3c397883f04620de41b4835d1565229e36a805f00c60eac34988a7198f2b8c43d887d15b6372c56b48a7958e1b5402f806307561a4c32f88a71ae1263e4f9898f0bb9229e1ea8ac30d3221642c88adf00c2017c4248a0513fe27cc507898f132a2834320886110ba057c20687c518a22aec6e68adb0812102c45383151bde331c6cf88369b9b17743a184a50e5a2b3a6e5c74b1b53314455d4d7195862b1c34c88590b221b5402f806307561a4c56f865f1ae2284c50889f3140627c450089970c82057c4538d27155e32c46d48ada9a03103420d84151a0135c6430892d081a10545598ab7062a))) (q (q (ReplayFast.packedGroup 6 0x16342c788889ebb1a5407e8c3c9eb716644474f59959a2a446044f578b3618247aac11d0bf53d4e3788f518b2e254a7a7c3d706613d3630485ca9e97083c3874f49823a0dc27a3c5990b2e058c5f24981930227b27a2c5bb066637f62398dfc9e87313c42e4f41914a286279fc42306b13cf61bd83309e771bac3ea8f3992a6284442e4f378ace131a79ac59f092211c2799c427084a3022798c0dd1126233a797c16518012b1e5638019002a005c4cd400d890a00344ad4f2d85f6254a791cf2302cd3cae46a88be9e532a8c793c9531421152601e8549096200344b14f25890216da791cce317c13c8618083569e3f1b1436380188ab7156c2b284ea9e3b103c1ed844c9e370a0c6824f19820e179278bcb290f122c9278ac7bb00de3c4e24c87129e230b74170820c9e1f092439b4f0d85063b443bb4f0b9da21dd2784c77d13fa0a12783c045008217f2782cae915462b9a781c565099d389e7138f01882a218277ecba90f122e5a735c7c70ec1389e4968b1a951f2a3c5d1878917212a9e0188e6a9547108c4304a9f967a2c9c1808423075d2a6e018802f06912a5e0eb812895270c4441b4a8f8f061e3c5c74a8b95e2041c5914a87803e082c288877c950717440d585ca94ff0c4c2d0883694f7048c1b84a7788ce12345104a739bce2114537c78f161929ae46d884694d301ac0c04a61806200bc1a64a49808a010c39b4a218eea27f43e14a1d8b3a143c2838647093a172a507c50f08e1280e30e883e93fb1dd4154877c93f72f6c24c85110ee927ce2d28e268043296401049e9948a27a24f3ca4113cd279651a89e493c729844f149e194ba27824efca6513bd277652a89dc93a728f44e949cd946227324dfca2d137d26be52889ae935729344d5499f9472267a4cdca49133502465148090932f28a44cb4995944e265201fc02d007d00d650f8034928b008c4a249eb85a23bf2025c02d0095011e04a8037008d02465108090803300640484017802e024200ac0150121008654d802093d32a1c01049e7950600824f2ca770041278e551802093c32a7c01049df954e00824eeca970041274e53f8020939b29cc01049bf94de00824d7ca93004126ae5478020933f29ec010499b951600824cbca6b004126565348020810f021c0104085810a0082022c0450041010e0218020807f00fc0104035806a00824a2ca1d00410226044802080830104010405d928a0172006c945001901f64d5807c912f26ac44b48eb935623aa45ac9d3116922664e988989127274c449488f93d6223a4c9c9eb137d23fe4f588fe91ab27ac46a48cd93d62332456c9eb115925de4fe89cc92eb27f44cf496f93fa25ba487c9fd121d23f64fe88fc921b27ec486490393f6240a477c9f311dd230e4f988c292a7280c4f044639406118a05aca03016925465018996927b280c49e48ed941e23b24a7ca0f1329071e4a781c69283253c4a048e1929e23820cdc9af033522e64d788b8924326bc4cd4917935e264a2aac9dd0aa90b3e4ee82ce906727a441948f193ce20ca477c9e3106523b64ef883291932794419455592ee1552463c9750aa9118e4a884629187254c231430b92420c2a167c917059d071e47881c6918323bc0e3419b91da066a05ac8c7016922e646480b480fb230c03e48b5918201f202ec8b900b922ce459805c913322d402e400d9132003244bc8970019224e449800c911f223c0064c3b86fa30ea6bfc5ab1afd389e00c8e269bff16ac6ff4bc3805e2f0a443c029110d1ece3d687b2827b0e1c09e4ceb8dd633aa73cc0451cf13a0618b8e809d4b0e847524cd7861e335a448c37f112130ce0228c32821f00e408742ed81320bb20f1c09703c5037601380dc843300a410c42158052085210bc029042d044601c8110821b00e40864239807608e211bc03b046d12c601e84b0890b00ac242495580562552241c02b090515be04d856e808f009402340db804e036a77ec0a11df9374e30a8dd2990b01146424d0f8066343a686c0331a19133e02284ce898f011426344cb808a132a266c0450999132602284c8893f00cc24f458581461612079c02f01e503de01780f681eb00bc07a40f9805e03e20f5c09f03d5012e01f804a98730a3c61c4c27808a309a093c041024d04a60208128825b0104096412b808204aa097c041025d126e019849a81f700bc07d42f581420bd2127c043049d128601984a0893b00cc24e44a38066128a117c031045d3abe0178eae9ca714c472944078066101a77fc35d06b208c44188d5f9abe1cd2443c6e30dda1bbc0068217110e27ec47d4efd85460bd277dc3151d093be63d2870e9def01b42054ef58a1a1952779c4c50e6d3bc628687749ddf1ccc1188eed86ae36fc42f4eeb8a1a1fcc3ba4ee9809213aa4e4c9dd13913b9e69f8d6e9dcb10a442f4ee380920572770c32f124f27cc4934edf8f063b5a76ec69916bd271650189c493e327cc4f8883a9db7125438a4ed98f4a1dd4298870c9daf20ec50089ee9dab074c1e64ed38b222d72768c79f0f4201ba767c27b07953b360cb8848917722ec03e4ecb85520a1a764c3f110913b1e16682cb06ad3b1606983f106613b0e0cb8330916f01744d588b69d831a642c885dc9d7f06ac3704ebd8f06211a75dccb513193ae625285f89117222c00648b180ba22c448d495993d6) (ReplayFast.packedGroup 6 0x444688289ed18da21f453280130022003c496886113ca105418a899ea20b4414875c0130022003c53089e107120e0c875442988523b1c42f510f85021dda886c41b06ad441e65a91071089442e2da8332a2131f8c634510798f6254c37d85b6a20b004c008800f14c2440e41d89e0a2032a9c52650ff984a360287ec6e70dd2222287dc87f13c543e6033802d006243de131826705a60bd287acc7b194543ce306883ea1df1854872c3a1107d29865538a4d14c2220c52c4a618022003c0098a61139a43bc52090f1137e035c43f89e321ca0bdc3c790f314d729ac19850f3801e004c008887f13c629841f489cca1e30e8402a4a61861e21fc033806508120e7453050ef906a186473050e590fe019c032837921de28c418790e4a1df0de41c38055145943b634c8a649b2b162406b8d951b4143ae4f2830d146143a61668c08a1cf1e3c01050e588122982871c48108f63002870c77f0f1e437e3898a4ca1bb23b44ff50db8ac2196a86cc1d1087541263019048a1af1e9c3d2806ea1ab0e7c869c0ef068d43461ea834aa19f12b42578be4a19b0ffc200806ea197162406b89870b7543262c184eaa18f119426750c58b2223ba861c10715fd430615483d0a17f0f3415383d2a17b0b0c0fb8270a177339c1e882db1d9538d620d82f91c6a2fba85cc3ed03c2115285bc359213a106445d497d908e21141f683eb0a4a25f285ac82f065d28762ce90590ce63f8c32b8a1d0cb542ce21883caa163147424150af8dd20bf44774bff84222ffa856c3ef0f32211a855c6e905fa254a854c39306dd429e01e8c07213d42961ef866318ff0cc463f85b8a1471b143fd8870a143073c093509f8a9e07145f0509d86b20b241ad509b8b26129c2f15099848a0e5c1315097819a0bfc1984ccb8b9e17440d68ccaa12b124c80e5093802e006402050918d3a333a847c7e30e5d423601780330ba9422e2fe85651909422624c870ca10f1a7442e50858d322dc2841c58b0c81420605b80f2a0ff22045c4507d8d0e19cc5c44c2381ae34c46118330a0f70e1c06e507983e20a441394e158fa212a470a507783ea085a83ac5890bc241ce6d3883a991b32344ff5071831a3f12837c8e50bc541b61078deaa0d7035c09f5069837e0b1c5f05065927e284c83250678dda23ba609cf7f0de6304a832c3af0eae217a819c58901a240ca831c941141541862dd89b711e1417e174844c9a4b0e1c692505d991a251a82dc4650939415e82b8be0a0b3167433985ce918b231435250579f3623b282ac46b20a7157c26350518d6a1ac47b9504f884a1f4c42f4c8b8f6a322a826c02f0066290434385d4a0971a1c824c59b0b9d411e01e80390bc54116375895292fb15bc02e897ca08722d45f089a90d4a162c603847d0cc216da820c5070b0940fe30b86730b3a3ec25f6c60b17d940f61f188489fcf0c5c7f3503b87c240e63ca8846a06f0a7c42350358f1a211a819c10d0bc140c63098f54a05f172c816c4670a621272815c273075d40a645688b2a04f083c7c250258b1616da811c4a72021408624b901ca03f032c2e9501d8b3618142e5501b8c12173a7f7c59d0cfa173a7dbcfef03c507fe0ff8fb6a033249c19850178ade206280accb51261236e46d8de6a027236c19850118b261772807ccb51945403607e8f7aa01716242ee50098c5220fa230c4610961401e3088beca00b18747d850038abe144a7f8cff10ca940063ce870c9fff03646c64ffd8b560c6441b4ffb921a09ca7fcc7ad0e1d3fde5d286e517253fd618b88369fe704342f34ff183a6196a7f7c8b511f13fb612687369fd703f409f4fe989de1dd27f3c24706dd3f963968b8c9fc7067c05c80f29fc3067c2e94fdf99f6328a1eec2fb07b9339617d833107620ebc06881bf19c93f7606b8d289d871e8c42b43dd87ba3b0a7edc52d180d3f661c58d3101ae27bc67d8f4e9faf09a43bb4fd587c2211c14a83ae9fa7109c2128be09e7f0c0479f4fd1875e0ecc18481689f9f2abc00a8019002e27327e6c96910c13f2e0dd80af02d13f2667181689f8f249c49f4fc58cde22644d04c87990e0cc27e1c01713c122464488a329f8320ec54e4fbd8c123ef25eecbdd108d3efe3ea8b9c9f7b04741b88ca706ea0c5c18c85cb08ca010a7ddc0cb1cb53ee6303862115dd3ede3ad82729f6b009c0128003027d3ece24b87149f63125c2e54faf8b2a02bc2f04fad8922172a7d5c5a30c2a3d527d4c58f01a216e25f1c6a117c53e9e2a885dc9f4b1a844928cce88ef22ec23b8be09f471b945884fa196261f3c5874f9f96221f245894f9d81aa050a23bc8af08ee222a7cdc6e90dce222a7cccd8d0a5216ea7cbc58d0b1e222a7cac4730e213e4e39684c318693e461038284994724c4508835910c203f46514f8f8b122df27c6c40f16613e2e18b831913bd3e2612584c51ee53e1e0af86569e57163c0688d2888ef163423b85b6821f0d647638f2b021d3e1623987129f072acc5558dd31585244e0b4891304e53e065c887c9171d3dfe2c686f111dd33fe67f83309efb09e43bb4f7b8b1217827bcc58911dd3dde17d83dd1eeb03641984f73803200540214f718f4e1c4a672c2c719c93dbe2b08e529a5334a441d4f6d8fb6217a7b5c6611e493da63f1872c9ecf250450c4f6588e616ea7b1c7cf17e53d8610187129ebf)) (q (ReplayFast.packedGroup 6 0x135451685ad13d2183c51a82f906f6289c50f802f005a106c8af835901fa05540ee844f1296251c4938c6d0662217c661913d014e043a8afc3e9144e287c01189311b7a32d467d894b14262fbc693832f0d06113c430885f19860a7c2968193058206e46045149801e004c008887f229145760fd915b98c208e28acc2e30885454e140843307a5295633186991f9a349a2d6c4d5145a16b42eb862707422952341c3e9089916b626a8a2d0026004400789e10b5a1894341915314c9455e17c837b0832042c1ac4f7587ce3dd28aac87713c5454e51e874b222721f452c509f85ce08c477ac02d0062098243cc83b10f2113a6d5c6a109521772341c00f0022004c51a8683148227841bd883b13de32d467d89ed18da2fe463d841b13f2229488c82f906b2042c77a8dab13c53bd651a841b05f20dec5138a1f00460fa442f8bef1a4e0cbc6618ec70cd6444a6d5c0130022003c8a445ad8d06004c008800f13c228d42eb84d5145a0be41bd802f005a00c46d585ad1dea299420d883b13da27e45fc88a506b20d5c07e823102aa07748a784529deb0c8451a8a6100ce01940098011001e1ab477a840d081e21c44cf887708160f341e5817d22a13bd626a8a2d146a0dec190806700ca00bc01680130022003c43b883b13c6102c4f689f907d22fe4452844f1dea07740aa4dab8026004400789e10d0629042c48a350bae135451682f906f6289c50f802f005a008c007883b13de27b44fc8cfb17f223444528dab213e055407e812f1dea42741ad85e10bc606c41ea854f06620cbc45f80d103de318486782389aa70dec2078d52a2a30b7404887f7050d427e0ee8a3505f20dec0168031213e0d5c2298231229f0b9c130514b8f92217a84fd14f146936ae51a837b107627e445289ed17f21354516832100ce0194017802d0026004400789e308160fa477a8dab02a93bd651a85d705f20dec53080130022003c07e812f039e0d640ea840f079a267a6d5c4d5145a28d41bd8a6100ce01940098011001e07740f3844f081a103c20d899f14ca0f341e581830d5a21c416e86db050e3bd4048468389aa28b40098011001e16bc30d904d13c64234339899b0b22423432f8a3505f20dec3414a55805e00b4007815902ba072c097468387d200cc0188d27140a249c477832f0df21a0a26aca3514aa197c007801300220dec17c84d513c2452c4f190fb13ce1734522810707d2289c50f80231a6227bc4f68cfb17f2234484b832f06b242741ad81ef1b56161c84685e31b42185c84f8a3d2136222a6d5c65f1b551736019802f0c06166c2e6514f883614928a6c47b111d452e0078013002213548a4c9e1110243ae87580209bf7218466188c494ab004c008800f09aa278451a837b1bf6290406b8a5513363cae2c58d2894ab003c0088013146a0dec17c84d513c237ec52090fb13c619dc06b81311b02308c7958d2913de0f541f283e70b0e20b42c4858d18f633ec4e289e90b7e0ccc35486570caa42842778a5513a6182c5eb4a55944e287c0118ddb08fa29344598ec3111e215c52a81f10efe1da287dc3e9184537ee0098011001e00cc0178dfb1336167433985d29bf728d487d841b14ca003c009801109aa278443b8dfb13c532de65b8bcca1f745248a590fb14c9452e0098011001e13544f08a3506f6317c49651498026004400790fb14ca1a644f486031cc143ee51a80130022003c43b89e31c7e03f40838c9f13d1135643f8a3521f6291408382f906f6004c008800f13c60fa48a486190c46290451e80d70b12432c19889231256234467984d4a293003c008801313c628d487d8a45020e452432f91471c7d261e06b89871a6d45261f48a3521f6291408382f906f600cc01785d51482035c198892317f20d648a3c41b10f6299287dc60d1cc2290406b8a3505f20dec8a390fb066233ec43d8a650836328a87dc0130022003c1f490faa28f18347308a41228e004c008800f0b46266c33190faa28f003c008801310fe278c1f48a35228b0be41bd80d722870cc44938a051a4d45063e48c2ea27f1f6445d513d88560d640e18860a27702a40b3503987de40e289cc42b02060d626d3c83b1b4e178a89bc033005a160c30584eca26b00cc0188714936f23c441989b7121216ec3828332a26700cc017867d226316742e949439132250a826c00f002600444f3861b209944be34c8937122e3682730c59b1cc144b60098011001e279c30c904ca25719ac422512986b2327664e8330a24f116c27b50a58b164292892c59d1b55448e023813ea14b035c852512191da27b288fc3d51dad44762c585b8a2371f4435088648323114c0c8844c8a4b21dc53245238a4614946cd5119a22e113c0c9818f1b19445e0cc81951b19445630985fa9c2b1a8470a511187b6211a882c3df1dad41a669e883a94c3004c008800f20d20084530910193c243ae3a29100a1c300cc01890e0a0d3004c008800f20d222044f15069906a00cc01780130022003c83489e71cc21b542e95069a22244144fc88a513da2fe463689ef127a33ec65a90eb10fa29940098011001e0bdc5138a1f004641a44cf830f062a273451a83e91a4e2fbc20d835906ae0cbc22781930cd6217c66181b50596444e14f8c08a0d3289c50f8023082a0f6c70c8cc51faa330c1d883af089e064c3358c0720d1) (ReplayFast.packedGroup 6 0x2441cb89e1005e20ea011c0d7154e2934019802d002600440078c7b19f6008c1998f75042200c4240847f08f6274c50f89e9097a1732018cc7b00ca09145538a4d006600b40098011001e00c42dd85890e9227a43a289d3097a09842738a5910461cd2011c0d7154e29345138023106216ec240847f08f628e445488af008e07840a14a1f944e287c01188af180e22244558101224545f61f28213066d45ee5538a4d00260044007806501220e5c39d89e0a26f03f41bb5125820a1a6c7bd50f98daa195a876c69f10c143ae0928376a11b0fc40698336999f1a84667504d8e72008254dc591211929063ea885e947b0b9c4154a39943e008c17f82fd111102460098011001e43e44f0809121d5173630584e881230244008800f002643e44f0904d147200440078013153627341eb90f913c200bc0168031081a20ec4fc88a504ce0b9c226409180260044007809113d2173489b89d28b9b004c008800f21f22784553874914990246008800f002643e44f08aa7149a02443a48a3c8123173452080130022003c87c89e1005e20ec4f688d10b1201945309125094a178c87680fd14a20dc41b9824d097610bc0485125806600b4889c58309cd43b6553873b1499423634c85e09a77107485345cd99a6004400780131536273401789e11a76173432f86871bee278a69dc013001e00444f08d3b137e2a9c5268a9b139a16bc0178a270046291441d89ef13da32d463690ed13c60fa4846840d10f207848898a651a4e2fbc8bb90ad0f2e3f12889caa7149a2fc4889508d802600440078aa7149a278454d89cd005e291441d89ef196a0fa46b789dd13da2344636806514c242345328371152e21c443e87f117754236008800f00262a6c4e68aa7149a349c5f790ad0cbe1e5c8468617147a45ec892899aa2f7289c50f80230b2245dc3348dab083a45e620f8c08a1db004c008800f13c200bc522883b13da2344636806514c244cc4cd85910a4a0dc407e85e110ee43b2292c00f00260044899899b081a14948bbc69910c141365538a4d00ca298439d8e8514a134ee30d8011001e004c54d89cd0b5e00bc846865f107641344f78d3b13c500be0178a5d06f243e644190f89537298454d517580ca00b40189098a2e716242f1402f86f22984017803107120d2451851718dda1bbc447516d8caa15a43ba51658fee1b044385161866e44d617e8216a20306dc0dc8860a1c30b5417a50d181ae454284fc11d0c1e2f5a77acd3f17dd28d665a894894531f2470c42bd85920af23d9c1f903de0cba15ec2bd089901965308a29005e004c008800f00620194518909f22c227848808a59146a29341a583d5226a1dfc3d98ed713c539866d985e2946b004c008800f22c227848708a35213e0194518802d006220ec4f689f917f22294868844d05ce45b44e98e61148a3bd4133823107364592730c60b1cc145be182858f12a545b60098011001e45843a489e0a1a301945188a61005e00c4868511fa23e0d2a053c0a7180144060098011001e4584880516b88ea3002870c06514622984017803121a243828b4c77f1dad43868708a59146a106c43e8a64a1c3004c008800f22c2278451a80651462103c4cf916913c6427c8708ed6a2c339840328a3114c200bc018883d0691437e0838f7a9dff36f44728efe9cc3003c008801300ca28c451a8e610602267c8b489e314c200bc018834906960f5486f802122c243844235161a13e01945188a05184a20ec1ce8a5ca1bf01945188a61005e00c41a583d5146a003c00880131cc20c044cf916913c6427c86f8849140a309441d9160a1bf01945188a61005e00c41a583d521be45864418a5ca1bf003c008801300ca28c451a8e610602267c8b489e30cbe4234520866b0cda437c532841b213e289c50f8023107627bc4f689f9196a31b4452884710be330c430844f089a0b040dc829b1811437e730916122da0f540078011002601945188a350602267c8b489e3108e1dfc019803122d6437a8b6c065146229840178031069545ae0078011002601945188a350602267c8b489e3108e1e3c889516994c200bc018916787f20d2a8b2c9bf22c7041c1ae5161a13e2814612883b22c5451e23d85b69cc328d4730841b14ca003c009801110ee21f44f1802121c2004c008800f228e278484f883b13de32d40328a3114c200bc0188e8d0695451e8a38a349cc3398484fc065146229841bc8a9a9cc301945188a61005e00c4730893913f220ec52e839d069139860098011001e427c4a58c252206427c4a48cb5146a0d6407e80651462298401780130022003c018834906960e7c1ea89bf020e27a47308a4117ae266c43f89e322bf198c424509f946a0d5c0328a3114c200bc018834b07aa427c22651518b16198c2dc514988660f2a6b1cd6304710a5e1f28297065d16b6121873489ab0a041e9406791fe085a032c06700ca0c848a4840b22be29940078013002216b44f486b309aa28b48b29161146a298403380130022003c206840f133e0f2c8a88870a2cb183c017802d03ce046c0aa516390f629728b0ca3505f20dec0078011002645244f184d5145a16b44f4915f14ca458407e8359127227e443d9102a2c30fa4307802f005a004c008800f02aa327c5eb81dd1482266c22786631a7625228afc00f0022004c8a489e307d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c2ee45db9aca2b7c8e28acf0e6203f44c1883b13da31b44f78cb518f6299c05180a10126289432f884510921dfc15085db10c221740e087c5059a20ac56b87d11c721e4c5f08abf222e301a2edcd6515be4714567873101fa260c41d89ed13de32d432f88450efe0eac46885db0ce62afc8e48d8f88e61c326b2d1c5159e1cc407e8983107627b4636808100fe020c6b287a30f5a2b4c56b8d930d32473433b8ac69acb318c8e28acf0e6203f44c1883b13da31b44f78cfb18f6175c040807f01061c343878473041e33347e78d3b157e12442638d65019617246c783369acb020403f80831fde2b1c34c8d6710b934ee04f809d0b1216ec06580d71ac9260e04f809d238d1cc68e28acf0bae028404f809d00fe36e44c18731157e16246318abb0126020403f8a25010627bc4f68db718f632d463688d10d3247342f18ac70cbe19dc2db8adf08fa2114424885f0542445c69d49838e622afc8e28acf0bae027c04e807f0f8a260c41d83791b162aac6748f1982ba056c05b812e93071624040807f010627bc4f68c7b196a23442f08a9b239a2b1c32f89830cee16dc56f8e1f88e632a442247319c721cc26a4c8450efe20aa398cc631576471456791cd1a9217842f285871062129470f89ed1b6e2fe43e285d70e922b2c67487310b962acc118849123960d6a70fd1c5159e175c050809f013a01fc6dcc83b06f2362c8e5826515560074122812f02b535268e28acf11ca245c50989f710ba1f146748bcd1565318e8e28e1f1306473456785d70146027403184eb09da129423284a1239620ec4f68c6d11a2179407e885d10c21f142068db915563c645598c631a9136e604f809d02aa038c8c78db8a39b028c04f86950dc1472e050809f013a01fc1bc8d8b1556056c0ae80b7025e265c12582649c3f471456780a3013e027462884eb09da2afc25284730b1247244c6891718f627dc2dd883b01960de46c58e1ea39316248e28acf0146027c04e85dd0bc61a5407e86e10cbe16dc63d89ef1076471e1bc815b1b162aaa8e2c5d70e2e028c04e80830e8646f455d51c380c2018c42b8d1d176e0fe47f151c181de173a8dfc23f04c146f627590c709d946ee3d2848f0eea159c23851b9861e0c348dbc3db163546d61fc830f079546ce3c087609a1f06ac687801d01e946c6141877aa34f0d241a281a9234d46be1878345235b0fd41fb806ea3570c448d4c349068a1c3c38881a90a7a469e15a806ea34b0c6c18e89e48ca30f44328877a87c72114424879307c622ba2dac4750b6a0cdc198829f03e60bfc6004a179242285a8d1c59b0c0e172a8d0c53f035a01ba7adc5971eb5467e0ce8182a33b2acc25e860b0b0646742758c69195a1ccc3f691970d6a17fc090823f007d467600f85a50e5a17e439987ed20a1466e4a8863f210621842a681bd0152062416688b5117e2f84474888f1f36059c18389529e47191431f81bd031a3c8a8ccc2430e5d465e5598017002a00644f2519590be330c88082c117c1464e4f789ed13f232d449e8c6d114a21247ea8847075e0ec4661844f089a14b460382bb03662f828c8cb451cce2cba8c7c72f0e5a12dc1258044a31b45bc181888ea31701744e8879aa3131bf485a50db8b3a436c68e4a9781862a5a8c3caab002e006400a89bea30b0be41bd8356a30720d41b7837303aa04a28c0c7c7162145fe1a480bd1cdd45ee43a8d2ca2eb0bac60450cd9bc6265a808c4592021003e00790cca0a3003c8285093801e424a645c00f1915435e00790d69997003c6654fbd801e3ef27c4c00f1f113dce0078f729e2b003c78a4f0d801e3c3278dc00f1e35021e00780869e17003c7854085801e0212020c00f0081022600780888087003c0214f07801e3c1a022c00f008929260078a489ceb003c73a47bb801e1eea739c00f1ce534160078d049da3003c7684e6f801e39ba340c00f0d0130de0078c3680df003c0374c0b801e302a5fbc00f17ed30360078c0ca26706b40d183cea25b14f424e51238d322172528c87f1102008452889e0a20714c42884e13855a0bd2528c00f0086011439f8a5097ff27c44a54aa783420602532ca1314c30e0c4f84a5d8e8a08ac4d54a59854a0a1251cc00f1471294639989ae949b068c0c14a458fe21cda51cc7c50f9e29244d74a318b12384a516c1f70471289e351841f10c9213e1f4884e943f120423d8bfe91b7003c02180450e7626bc292c7e30e6102462be854080cb178c2a785e08067003c021804105ee0be417d89e51c8e267a018c21105fa0cca017c8db187d003e0328091001e0e5451640238fea443a007c09100ca003c1c78a3080271e64008c3eb108d003e0078013002245ec528802f0066284c00780130022008c4f3803113c6019453088370b36291450f8a270a4a0dda513d17b14a209140324a1f801e004c008802313ce298401889e3106e166c5228a1f225a297250fc0fd001e004c0089133133600bc41d89ed11a221dc54d8a649047073c09445cd8d32364a018d17b14a200c42e68a0517dd17368bd8a51005e004c008800f006730948ba910280632a9c526806500260044007878f0f1229644ee802d8fc633a2011c0d7154e2934017802322fa33ec4f7802c804745ec5288091005e01940098011001e0e5c4f0802d13de27dc6798022805b004c008800f00ca) (ReplayFast.packedGroup 6 0x2114239877f0f1e36921d5caab03722b7c1d58ae310fa21ec56b8adb0e8a36041c68acb13de32d4422877f23cd0eae04f862d0756028c2da85d7010601fc42c86c90dc21a640dc8adf0b122aac6a58acb1b1e2b6c31188831576391456b4d8f94ce024c5128d81071a38ba6a5c1b915be2aac2da90e9155e027c31683ab0146175c041807f10b21b2437086990b12352c56d88851b0227bc8e88c7b15a616dc3ce8d8e9a9716d42c485d703722b7c041862311062aec56b8e17159e387c496885d15661f14186872d106e11b426345b5955606e456f80a3013e020403f8083158634cc2da8adb0c1a1b8443d86950d522b8c56386630b16352c565858b0cc643a4557883f07262acc4968e1f942628447248cb51c3e16da654c473195143a633180d71a4e38c644f91509a9706e456f888315ae1ce45678dc71c8a2aea2dacaab0b6a2b2c1c68ac303722b7c5338093010201fc51280831a961a5435986a915c62b1c331858b107638be69489ef13da31ec63685b710ba11ec8cd4d4b9a662b0c051809f1a961b82499c663204916d655585af239e24cc6998ac303722b7c53380a3013e024c040807f144a020c2da860b0dc21a5435986a915c62b1c331858b107634a44f789ed01aa31ec65a895118da16dc8af8845210618fc42e88610a3a43a22dac5b5157535a62878e308b6b2aac2d791cf126601fc04080831ad22b0c8f291e9158e168c69981b915be16d45578657106e0c3c71745b5907627bc67d8cb518f6299c0498a2507d233e46938bef08fa19b42da51e983722b7c8f3c58b0cc620ec4f78c7b1b1e16da8f2c1b915be299c049808100fe289404186950d661aa45718ac70cc6162c41d8d2913de27b406a8c7b196a254463685b722be2114841863f10ba218423e90e9854206f42a690e8a39f0f545558d33158606e456f80a3013e020403f806100be020c8e791db107627bc63d8cb519f6457c4248ac70cda19ac35485a30dc2182c55d91e5155e388420451e594ce024c51285b519f1476e1ea91da9ad335a41ea91cf23bb1dfc8edc1b91dae2b7a8e7c38d155535a62d789330efe2b0c0dc8adf010201fc0418ed710760f6c1f489ef156e2abc65a830f108a198c8ed4d398636265a499caab06f20e2c557822b1ad106e64408ad710fe2b6c43b809f1a72028c49986950dc206e4561860b239d06e643f8adb10ee22044998ae315ae020403f80830d322b1c0dc91c38e8a2b2a719cab317fb106c60b4bb78a1e19520dcc09f1a72028c49986950dc22b8c56b81b9157e186c68e86030b3a2aac0af86551b0227bc4f6893d18da2edc3d18ec30a1e0f545fe87c510b61ddc13483c107662ada5fecae3010201fc0418e19156e0eec0bf83c10252265c3bb88071d02319c5594bb78b3a195468e808100c2017c041806315a6394c28987c90ba6007400f885f01e6470c5db8287081a0c3c5fe41b992662b8c56b8081010606e44028e329c572b4c040807f00c227bc4f689c518da217c70c840d1a022adc715817f079609a414387630ece3aac37584ef159e479c32a4e3395a638cc8ee8ab2a3c7265c2638d889c671f2471951e18836325a0dcc62d1a722b8c5338093010201fc04187a31d860f548f18ab30706106c41d89ef13da27e463d8cfb18da2294226844f05d206e46338553113626b43528ccd23c247947e751e39a723b0c3d1806100be478c6668402a3cf3a042d1836f029e04a28f1cd391d860f543d1808100fe020c1fc8fcf071220ec4f78cfb23c5478635086a314ce024c42d87d3089e44647db4d2d91e6078a499cae315ae020c0318d2d159624cc20d841515662adc18a91e11b262b4c3d1885d0f8a263c3bb8283106e11bc28885ab132d477e051809f23be1b828f2c0d719f2409c19b51e38e7e1d2c3878acf1576083c1aa8983066e2afc06b8aaaa3c334e4040807f0106284c61291e11d860fe46848fcea3c32b5c0408083100a477639f8ce9159d24ce5718ad723ba24cc55551df8d52176c561493392662b0c70685da9267183c49950ffa1fe284a8eecc571b01476e7478ac69c630a0c4cb4dad870636b41c68e30a3b30d2405b8e6e99f30e2c61180d719f1475e14d844ca3ab05fc1e851d38cce2112766ccfb196a0fc47668336a3a3162c33189ef13da32d44a88c6d108a18fc3aa885ca39f1d2c55d51cb8e7e2b3a721c7831c8547263318844a2f71d0455d4fef946a113a714c17f0cb5372e4a98931182d35962c88f2722ed34ee06180c1106d318e0658d2898a3020c040807f0bae0d3c631839b1f9e0be41bc85db15c6027c04e8c5101fa05540658d3b157e359456f83e9066233ec6dbc9ef1799359643a917b15ae372c5654d3b907627bc63d8cfb1a760ccc2398705041e1c445654c63813e027403f8f1898a3176c57180a3013a020403f808306f20e6c7e78c6315ae1d143a58acb157631442758abf094a16246d34c63814602843f4887510562b7c3bf8ef49307028404e8245072a0992398cc6d0271176e6318abb1c52318c55d91c5159e1cc407e8983107627b463688d113de32d45338093144a359456f85db239a218442e81c10f8a0b346db877f1dae21140cc8fef157e16243358dab17c20fac6034fef9fde471e2cf8fac9fdf175c0418db89b6f47342eb80831b6e1c342488db9898e1cb26dbcabf0b12)) (q (ReplayFast.packedGroup 6 0x10545598ab71ba60c341b786c9106e193c2d483d3040e265a6a4cc5115c6107c0dc8adf02d6028c050808100fe020c8bd919315b63e9c4308a13142223946128cb522ea2b3c7058ac31a66183c8ef8885158e198c6a45193813e05ac313809d0b5e3144571833901461b8434a91c5073e056c07e88611426284447291931ef62b0a8c9c951196a464a8e2c3a1013e027402f815d02b602dc07c517b98a22b8c20f816b0146027c040807f01061f148bd8adb0672189c370869510c6284c5088dbd11ca32d44a89193158647147e791571566472e1cc883ea38b162404f809d073e37940ad5193813e0ce4051816b0c4e1b8434a8c5103722b7c040807f0106374c3548443158e198c8af8d27198a420c1ea8aaf156e057c673517b8f8a3144571841f03722b7c0b5808100fe020c42f8a13142223946128cb51f4e45d456788071c162b0c699860f23be206c563873b0cc62b2c6938ccd155d382e0b58589238a34bc705517582d62f347064fa798a22b8c0b5808100fe020c351869f158634cc563860f23bd36661c1835c998f0ba48ba4c5182d6331c43d8adb10fa2b5c6cc91cb18a238364c18ab29b3305ac43d8adb10fa383456b4d4b84624612663cac30c1e22ae051809f158634cc35986e08b6b18fc42284ef0efe1dd21d5c40d1ae1071e10383d282d716d42c48aab03722b7c2d7808100fe017c041816b0cda198c3358ac7038e2b6c43d888315c62b5c1d58ab30886306c55788ab07aa0f6c55b830f079a0f2c0bf80f50696080c4cb8c5d8b5220da455c8ab196a211c3bf878f198d22ae20d8381020e24c44a4898d14220d742268da10bc6019442f82bd05d61f3c4554c1b8702035c1f482f9193a2ff21d5c1c715b60eac6cc8ace8757071c56d888315ae0e5c41f862322f5071e555838d03722b7c0b5866b0cc619b42da85891556299c0498a25107627bc4f68c6d17f223440e38ab3020e36842f1806507560fac02e88af116626b485b882f231a12b44558077082e1a9c62e835c9157024c5338a25115e42dc18188b71216429c11c835c888b1f4c77243ab907627b4468810700ca36840dc8adf1dae20ec4fc88a513da31b40498a2507560a6c02e8c07135a111435381df083221e2222ca670126106c8ca844e8757299c049844d082e106c20c889b135a1a9a0e3c5b503722b7c555883b13f222944f688d1107201fc040808302d6198c563866b0cda197c2c485d70b5e028c04f8093144a071c60d806514ba03f4571887d0d5a2b5c370918f0c56301c45584451a963b5c2268783081a0eac5694d4b93da234403280fd17c627d44ed83e910862abc40c8d4b0a8a1772222c4d105ee011c22288131dad1116222844b107627dc679814310f2035c1ed8aaf156e0e3c2188370983716d40dc8adf155620ec4fb8cf313da234441c807f0102020c0b58663158e19ac336865f0b12175c2d780a3013e024c5128c1b10fa1ab456b86e10c5613448c78c0711563e9c08281df008e05028c7c3eb0f2a3b5a7d3c859134e1a9c2ee84a50e7e2f445674c1b8b6a06e456f8aab107627e445289ed11a231b441c807f0102020c0b58663158e197c2c485d70b5e299c0498ae30bb6367c367862b1f4e362c65d8be110be2b3c16087c5089a463c1ed85ab18362ada7d3caab03722b7c41d89ef19f605ac335866d0126020403f8a250106301c1f58ed723ba1e6414f8acb199a3f3c717c0d7066d3696242888f015616ea6cfc1050d4617820e3c5b503722b7c555883b13da23442c490fb155e071c03280fd14ba2b8c43e8ad7190209148e54d4b895e22345674be38aa63e9a52ec8d118da2f8a0e3c5b5155606e456f90fb155e20ec4f68c6d107201fc040808302d6198c563866b0cda197c2eb85af012628940e38ae3110a176c367862b14ba2adc6a583eb180e362c42f88610f8a1a8c65d8acf231e363e2d58c1a9b17299c049841d083e2f826a5c5b503722b7c41d89ed18da05ac335866d14ce028c0508093144a3b5c8ee882b0f8a217c513841d17c2301c3cc8cc7999a2b2a52eca67012628941ed84152325071e55581b915be43ec557830d00fe0204041816b0cc62b1c2d7806100be21f456b81c7156e10241ed8ed70f1e2b2c71285ab0b5203d44cb898f844a0d2a0e3c5af0b6a175c0b5807f0102020c0dc8adf0cc62b1c356887d15ae2aac87d8aaf061a20ec4f68bf900be018c0e38871131e2b4c4018dff0f0620dc07a812923b616a47408a5d0695263e1868e250b5616a46cf899706ee0a0c75583d307aa194c8ee877a87572b6c56b88710fe2472a0e3c40d0862305c559416b875616d42c48aab03722b7c0498a25131e2b5c441887d15b62b8c1c68d811a5227bc4f689f9019e035463d8cb518da16dc4248845198a11cc29582a10efe226460388e902d6071c65d8acf198e369265dca670126333c5f08c15883a1f7c42f41c7820a1a8c880841f038d263e5558d4b131e2b8c43d8d8115b5263e6a5898f157616d42c48aab0146027465d8adb0672188c8e684ed09d611cc2528c14997720ec6c591ca931f01fc040808307562b1c2da8589155606e456f85af09a21d2c7228adb15960ce470f898f108a281472485b71a6e11cc5e58aae931f018c3bf878315a61c3424d85a90a1e19544c78cba9a9716d42c481b915be27bc63d8cb50b6e) (ReplayFast.packedGroup 6 0x2742754061814605ac55f805f1576185c04e84ed10fa2b5c0b58abf00be2aec24b91c280bf06e456f805f156e0f6c0318adb0142024c571883b23ba3b5c4f78cfb00c1024e0318adb014206e456f805f156e0f6c0b58abf0126289420a875d0bb62b0a3aec16b157e017c55b806315b6028468080a3013e180c3708695026f317c78040818326113a030c1371566018c56d80a103722b7c02f8ab707b634040b58abf0146027c43e8ad70f061e3c5698acb00c21b840408713041e393c5578a7f061a089486640818b821244716406182d62afc0408061010621a4356877713f63d84142413780c62b6c05081b915be017c55b813717fe3c7209bc05f156e0c04207806315b602840dc8adf07b6024c512813715863b5c41d829b13de27b465a893d17f233141d88c170a5a063444c88f910f206cc0f1413780be2adc180840f00c62b6c05081b915be34040b58abf0146027c049808100fe289404185d70c06166c45586e115c6221434a86a91546328c4058ac7142632d449e8dbd198a3f5475b86670cd222c4176406383722b7c02f8ab707b634040b58abf0146027c30c887b11061b845718ad70d2a10543ae8ac32346166c72d84731a662acc5518301142628644938dbd12ce22940318f1d1ad20d6422780fd026e17f4252881709ad018e559808100fe0184041806317860dec7e7475d8eba34ce0b58abf155718644cbc397107d1d7602f8ab710f62b8c20a809f1a02028c0b58abf0c321b8434a81b915be21845098dbd124e020c03f85d70d92416406583db01022acc180875d1e7a3f3a3aecab300c2018c6f78bc317fa2aaa2edc5db0c3621e476b883b155607844f789ed13f232d463688a5198a45dc226852d05363f1202fc05f15c621ec6998ada814305ac55f809f013a0de41c6838915562abc30d8dd880bf05ac55f875d15b6186466a809f1a02028c0b58abf0eba2b6c30c86e10d2a2164050807f0106017c4cb8ac30d92167442e8a131b7a374a4cbc09f1a02028c0b58abf0eba2b6c30c86e10d2a06e456f80a1010201fc0418e5b019621745098927132e2acc6a2816b157e166c710499782d62afc328c59b1b99017e04f8d01014605ac55f86190dc21a5442e81b915be020c040807f02d62afc5558def1f9e0fa402f80610816220c56b809f1a02028c30c86e110b2284c5088927196a2fc45f78acb0efe1e0c5698d690bae1b242ce90590b96032c07184910662265c17b82830ca135a6041808100fe05ac55f8aab1bde3f3c6808ac31f06396c17c8eb28ebb0284680816b157e028c04f875d1586180c6e786e10d2a352662f885c9a8b3f3c543c3e914cf0be4198475d90b206e441c888510162b7c0508d0102d62afc5338093010201fc04185db0c361b3c555838d107627bc4f689f9196a31b45fc88a510ba217c5138a870d421a64206841d1b1622ec56389751232167432a8d490eba3514424852d0cde015c17690b89a8b024c51283d507da0fac1e58c070f1635a4569475d82d62afc68086cf1a92167432a81b915be27b4636885f08362acc206861b15560e3476b83d51c5635a41e540a181422b4c3ae8adb10f6220c6a2475d9a0205ac55f80a3013e1d7437086951b462b0c4558dcf15c620ec0b58abf0b3627b4636892d1bf1368e2ed8ae31a6721f43a58ad68ebb06e456f80a115a605ac55f806100c6186c555838d107627bc65a875d15c621f456b87bf0f061d145f7884715962abc1ea830f14fe20dc2ce859f1b4617044cb8f6107a11d760b58abf0c362aac1c68603158620ec4f688d117f231b40508ad30f8a134404187d50fb61f645438acf0eba2acc41b85a10b3e478a3aeca670126106c73e8d3317c102863e2875d11062b6c05180a10e9238da6e9ca87106d36b62c886991a5d35260bf8d1c950f0bdc18a8e328ebb2b5c5438ae310f61d7269cc1971f892a1e3e28d0102d62afc0dc80a3013e01fc0418859110a18643708a870d92167482c85cb106e02ec53b8d38950f027c68080a30dc205ac55f859b0d5220dc680816b157e06e40418063150e0c742e5899714ef124453b4d3394ce2894083838521360d6418183051115340e40387769a0305ac71c8abe9977218419cc1c10bc105ae0dc8adf02d63404307862515862aec2c48d3313de32d46288c7b08fa0ce2628c3ed130719b442443399a6627e4452816b1a02183c561858918a22b8c0dc8adf06722b6c4f68a5d18da35240988a67012628944c18d031132301c45d88f91b1632ec0f1885f159e0b0422983831c1934ce0b58d010c4a2aec19c8adb22ea381a681c3eb14ce024c4f789ed196a31b452e884711761e643c68795083a2b2c5698ad710be340c3ef8ace930705ac680862515760ce456d8d4903722b7c0988093144a23cc45781e31a660e0c559874313062b3a699c3eb10763b5c4fc829b114a115223ec66b08fa16da680cc5115c60ce456d81b915be05ac2d780a3013e0274040807f00c2017c04185db158634cc8ef86e1158e1a54331858b1b5a374c4968861156604741c8815508163abc6804dd383722b7c0b58c5115c60ce456d85db1a6601fc040808323be2b1c331858b1b5a284465a8d271c3536b62ed8ac31b5a027c04e8c6302b90ce66288ae302d616bc051809f013a01fc04183390c4e1b848e2839f02ba03848c9840d0836))) (q (q (ReplayFast.packedGroup 6 0x2dca942c59b0b42167c4f4828316ea1b941348c2f0ec62ddc3c4888116f54a0e3728d6f0f1230a2940ccef169549fe939883aa4fb087c67752738b3649cc1c18b20a4e7166c9398389161149ce1bc859b0b42167c4f48835047a0dcc8c180ef24e5348e42f8cc31a45475e15091d6a3430f1c91c405f80be46828d3c05f234d46be02f91aea357017c8d5400f80be003a828c05f20a1322e02f8c8aa1af017c86b4ccb80be332a7c4c05f1f113c5602f8f149e1b017c7864f1b80be3c6a785c05f1e15005e02f8016802b017c00a401980be006278fc05f1e3d39d602f8e748f77017c3dd4e7980be39e2739c05f1ce5341602f8d049da3017c768468180be1a02619c05f186530de02f8c368097017c0254c2780be309a037c05f00dd302e02f8c0a97ef017c5fb4c0d80be3032526c3d10796074452651218b12448441d527b8fd649e625d8734a4ef2e248bb8bb4a4eb017c33f867b00dd49ce41a859f0b420d2410e8040a4e3166c18a8c9f0d66180c091812510e217e42b39093248a0b741e981a1030549be1ca8f48a4db0e1c84b526b85660d2a7e1c05f00323f0a934c05f24d21b1c3628014a4d3017c36386c5002e3c7c4f0526780be39d43df51a980be08ac8d4526588362eba931c41b06b1498662f9176a35b017c8d6525f856249760d68408a4b728d48885259979a3fee2078ffaa4af017c5fb8776a4ab17e43008613024d40ce02f83730e6640cc39752538e7e20ec1c68af50e9618945a852518ac6493e2d1865d11561954926c1a32301492e39f8b2aa493491c2fd859b0b4e03d2923c0b7024d491621983cb05ba21c276ac1d91da9490e2e785d30c2e1272920c05f0d0a1a24037523f8836219291ec77b0eea0b74142523b80be005c00a8019133d48e616d8284a46f017c24b8fb10e1a1c44541853f056601ba91ac55f08d61442919c01f0a160a1a918c05f0a0e01bc33c81710cad48be0918376a45b087c788522b863a0c6c4e652298116023c2639227803a04a2912c7fd10e146060e79180904b20943705223834a07aa910c7831621487e1ed8b02a43b05dc1e8521b897217e290cc7d51621485e0248f18a42b0e345724385870a2c02909cb1507062c02908c3db22bd483e48188faa41b042c6d3520b87d60bac2264ffb93f222944f68bf913de24f465a83db06023314888903b1e420ec41d7852d031a1e0c45782bd03ee3fea89dc6430c7e06fc89d520982420212903ca051c92366a902c1d50191480e4a98ca2a403108c180835ea3ff044c04251fda3ba2c0a6eacdd510892ade55b8844a3f71ce458951f98162059a8fbc739161d47d670c91f392d244428f8c23f04c547be30685f8a3db31b470c51eb849a1cba8f4c9531422219a8f3cdd51ad547960528888a3c707f413951df8d4621840e085e6a3bb44448edc9691e0147467808b02a39f2c0c1808b00a39b14cc28951c586f635ca8e1d0dd108946ee0ea843aa367197432a81a3030129be5378b12a3272d043c78b3aa31b035c5675181817e06028bdc78f1a4e2c328bac73d0e722d5289bcb13161e1d04582509380be005484950fb9626460458750cf89ba137c2a050cd84820dba859c1a9081542c621a83d71689327664e8c16a153017c00b8019002a278a852c4e909d614dc25050a18efe1dd4547504b85aa0992819c1d5184d3ef602482649f4f0b846e44f93824a17ea6e4c05f1b91308e1c58c2297fb0e045fe4d9585f23652720c37d1c8129ee18c8a7a9003017c0cf806e8fff1ffc04788009f2320bc8c64f8381ae40ca50fc029143d3dce01e90ce89fb13f48dd4f5985f6429279ec38d21f538d61bd8e349b2b0df46ca4f0998d23e4a71cca4f1eb138de37291b29c671ebc8444e2d8b363ef22a4c45f0a9138ae3f691989c37180c8254e0d88b642c2705c315216507fe14a81fe9c0f0b647c840618abe018252cc20314b137e605f90a08ab313a42ac84ec9bdf017c00b8015003226ba6ecce451639342e6858dd2904702fc4114dd380be005400c80171491373e1228b9c9957017c6554dc9802e3dca6e3c8e1131136a61cc900892cb25942db4da388463c826c5d1370bc535e61f48d6986f637426a2c4690b36126a699c31b106d34062cd883698d731ec6cd4bc3819a0cca571c39f107d2b7e18a843106dd2b6e186811d07220dca56bc01b01e52b4e30984ec959f0f7c5354acb81ae0df41984ac381de2afe1cd83489577131c5ea4ab79b9227fa559c3df108d2abe1ed8ed6944b18848724a0d883646124fdc5891c89259e2358f0892870fe442b43f392860fca458c2830eed22ae2d18c6a902f08f41b7475d881e35e22edc39b0c3e03bc77142bf889e115415f82ec85330be41ad41b9820605020b5c7e90e5d028e00e80f28143375c42f409f85360a8422a409d85320bb2049c41f10c1020e1cc812880ff0c3485440638b463732030c46b0991017e051809f03722b7c0b58abf1a02017c55d86170dc21a540308adb10f6220c5068ae315ae2b2c0318ab3125a284465a8bf118f22aba031c16b157e027c68080a300be2aec30b86e100c22b6c43d808300fe2834565888315ae1ce45678dc70d92167404e84ed091238b2030c16b157e017c55d86171a02027c05186e100c2020c03f8ae323be1b2403184bd1b522b3a031c16b157e017c55d86170146) (ReplayFast.packedGroup 6 0xdb439b532587be2acc991d06307614c8618b8084a63f0f7c75e521b8c0a486a98ec24106ed4c6e21b843900314c662e88a8301e54c5e12083748293174c0a485caa62b1b3c9885313896e2f42985c39526154c4636685caa61f1b5432a530d803212fc78f52798ff649e2985c439261304641ba530789860112982c125258d4c0e8758377245e4b1c97d8040a1d710e4875530187d2113a97fc4c51cf210b42178dd2a5ef4bcc97b52fd9f4e1cca97dc4c30e6d4be6277863ea5ef07642b482e325eb005400c89dea5e715a40ec82e3002d3e760f08f9ca5e3048c2d38600a5df424c1b952ed8b4e16944ef52eb8fea1fcc84952e991fe22ca973c6c7024a10e40458e810e563c7c30085a701094b96287923ca5c70c341c78e84a5c3130c262801500894b7e12580170ff63bca96ec1a703d527a600c8015002e27a27c4c24d1f1218027c3ccc50762197c7c352db84ca098c15582f4a5b30c341c790cca5af01bc24c85caa5a701ac0d292d2a5ab069c0d692d38b0a1b82968cb4f16b235bc5a952cf8e5e093468552cd8d9e173a965c61b2482173a964c22506914b1e3fd87fd21253c7e78f85a50c014b1625c85fea5872c645e58b96a58310c443852318d5e48c295fc7e7257b0bc4415472583de0b0c1488724a57708241028260a5730c4c18889dea56f16246d8513f8fb644fa95ac24506e54ace3318642a563396c8d181a90a7a01ba956d2ad0cad4abe2ce8d1d255b19540bb850700dd483e1f482bd065e0a5c392c239241e085a053c41b0e4a1bb40534fdb87d2252c5028a130d06113c5f78d27053646540c98fdaa5571df44fe8e06a55316a42d589aea54f181c63e4ecf87f63b3a952c61d132d4a8e1c7830d234d4a6e1c6838315cd4a161c68af6a4ff460c11e8042814f0fa41bd82f910be284c5088a19124e36f465a88a506ae0d646938bef052e0cc43d981970a5a029a86ac1e7087204640ed5053843e1c4279bc4150b3616741498b790b42167c4f488350b0e3cdc5bd83db24fe4a1442f87c520a64a945bb87c90f9e4a6c5ba8b7306020bec9518b211612092c1c9918314064354077912d056a017c2ea52a58b360a4c4418b78a5371dfc5b788610d3e217c3e28cc315822a14521904f0f921f3c5f08b7516e64a8c5b88847253628141d888ef02ca3e6a951c7a50e5a1cbc91a82070ef9414e2cd859d16de4a1442f8f3716f60f6c1498b7920a6217c66192a311062dda951c7c515822a1452187c925362dd494ccfd7075d414e3e2859b05262de42d0859f13d20c0417d8b2116120e4c4418b770f921f3c5ba8b730eea092c50190530e6d4a162c3859d0b363cdc5bd83db24fe0a4c5bc85a10b3e27a40f68a11196a47cc3bf8849250a0c0417d8b2119622c22942cb6f0cd2199c508893d196a284c5608a8514860ebc1d888ef1faa09a40b2875b11662dd4447877b0eee1b9c2b1928516e149fe2cd82930c322de2939c21d06893cde2cd829310fe2de26e8c72f1e6e1cca149d27324fe27e445289ed18da27bc65a859b25322df46e88b7b05262cdc2ce8b6f15822a1452192a187b610546629111089e1134333866923ae301c8ca529da3da27fa94dc93d12822844505904f10c240ec424869f0cce19a460452998b3621f45bb859b0b42167c4f4874525322dc213fc27f002d4a1e134820c9ba3166c6e88b7111024a22940c83504420ffc1a54dd18b3616842cf89e9043e37427fcc9ef19f6353a78ac73f16e53c4e788872e9ba3166c7fc928116ed0ee61dc83ff08023c4a1dcc83506964a7c2e28c8b10ad0a4e2cd859d16de2b045428a4324fe27bc4f68cb518da0a4c5b8929b253a2df494383d51ba210341dc885f1986218444087c50d3e2dec42388490efe14b4334877716ea1e343ed8c089ba349fc4f789ed18da166c1498b7125364a7494383d5196a16842cf89e9106a37441fe81a116f60f4c42382031bd5374693f89ef19f627b4636859b05262dc494d929d250e0f542ce92730b42167c4f488351e2a0f4c0c181cf186e083c100822506ee2c246e88b20a50f166c5be85a10b3e27a42ce883525424a1c1e58f15840609dc78a5287881a217c3e2928707a207440c152a18b362df42d0859f13d220d403492a3081a217c43087c50d2a490494383d103a2067410f8835041a0b7c9508016a50f0a0c1038b7514824a1a951c59b0b42167c4f4883507960f34755827d0506080c0d1816f033a2dd400b92a10ad24a8a950c57b25414a8e34a856510ba1cdc3ea8b72a5431b842e08710a53f20d4078834aa53b21f494dc59b05262dc42d0859f13d22ddc94cc21f2501170e38984990b864a5e42b929587fa4a461fd806ea503166c3a59280a51713c46044f1380de322c7895285a2061c32149c59b05264a228cfc41b164129366188777181a0ad429a87c28527166c9458b7d0b3a2dbc942927f13da31b44f789c5196a2b045428a430b4220d44408b7b25220f5452683d1079607442068183233e217c6618861030a1f1434a869f252a2dd437287891ad61f6c333862f11761da414988aea52b166c3bb88250c2e4a4e3a48b4aa52335bc4238b750efe1ddc3f1928f8e762dca945c59b25154a3623985d4a50b166c9428b7d251721f4944c74516ed4a1693f89ef138a4a143e2859b0b42167c4f4820705062dd43ea92878e5e)) (q (ReplayFast.packedGroup 6 0x3312a53c1192125529642488451cda1e0c6628b40a947168c3548654a61b4c3441b54a18d2a3c02a4fc7c51c3152760838f3e828f0dbc0a38376a937105459951c18c364702a4bc861292e507aa4ccdc921260dd2a4bc7d5284952562b284c8a92702fc0205221a4422c4a7c6cf8d168d326e2d18c9aa91b075ca465491968e2ed49e59110a91f4f745d9548d839e19627c7cf8f16d9516ea2d885ca91703b42e7548981da4b2a8b6c50d22d9521e1c48b18a90b0c341c78344a9070f747e240c583420312a26c5a3011a513435f8656a90314343558654a8ff0ed4a3ec3af037a05a2a3dc90d28ed51e65b98da115e951ce41a83771b9251cc0215477876a0ec41628272a8eb2c746978b26a8e720d41238376a8e32d8c5ae8d2f169151be41a8f1127354e069c08b02a8db4ba410a546b881e2caaa34c40f163d519e1808b2ca8cb0c044a94f0f9ba63c3c5245463816e0102a30c77505ba1deaa2fc37f07162b9aa2ecb3b17e62c92a2dd4590f9e2cac5518b40a8b32cf45518b26a09b00546f780172099515e11d820ca8ab2c94586837f0661514ea1a8086a8a32dec5b58b1719922bf2a27c21b0419513604588071ef9512e0458806a89305ec042532186324c82a23c78f15654ebe120836f06ee0e549d75445844e0d12a21c6a918f951065928739165550fe1bc8ed6a87b0a9c1a5543b88362c6aa1cc3df076950de2fe80b71e0d50d613f87769efb05c40bd8f7d00dd50ce32a942d0cb53df67be8084a8634dd41a551cf9cba473aa17c37106de01041239092a85b074c9ba542b968a108c59754298c062f5aa13c4151675509620a8b3ca84740b424e853b0ca9508620a8b44a83f105459f541d802a06026b5d3ed109235ac736541ba8361f3c3e48b98a8372e6c3ea8ba2a8331aac2b5541785b60b5415b5415964a0dfc586541384f61dea9f4c1d927d1504641b831d06363c1aa07cdf90bfd50365bd8b17165e390457e536d8d7a4db29f2c30f27c9502e9bf827b0eee1dec2868806a8130754849540796521e0c5955405996a500e69393fa8c8f191c3ba8569100d4f9e2d4801d0a1e4f9aa00c67900dd4ffe5b5858916f54ff618883131e0d4fde5b293f716d94fee5898e0316214fe617d8c22a7ef29045b153f5835606b41a553bb871e4eea9f9cb37020e2ba29f8c39127754fbe0ea81d1010a0c64064506387be379c83183aea7db331459d53eb862e0c6404453e9811a0744729865ca7cf19740d181d103014f968d6834aa7c7074404285ab0cad4f8680c8a12a77b363c9de86549c5300542b085ab1c514f7e3d9920ea63f2d0c5d28bb117564c7c58a53dd96b61d0c5d053d1a6e216249e8532585f64c929eacb4727aa2ed29edc8051ba53e7e7cf8b18a7b314c4233849aa7af2cf43e78b40a7ab2ea45d7931f16314f4e5a18b1505f60ec29e8c78316e94f3e18691d906e54f367da8a2aa7972ea43c18baea7932d245b1874116cd36d617d8db4a78f2da45a18ba516f22e7458a82fb0b124f163758f271481315662a8a36a7872db45a38b1915fe2ecc9e0c2fb1e794efe047843aa77b394c2338088a7770c341a453b98c064eca90cd219161d4ede5d38b2f162e2dec5cf8afd0faa39046df8866a76b2cc41bf8b18a76717ec63e9093024612fc02253b188ca131a9d7c0bf02514eb65d387d5173d4eae59d8b4327531d145a053a787360d1a9d2c01500414e8e1c4837b16594e861c18b1ea73f1b0432a939d8b5216ac044537581724dd29cdc5a90b56021a534ca8f108d127e24f84a3003a29a29ccc06b00da10229cbc3e9161930166028a10a72b2d645cf874117594e4e5d59391973a1d045ab45ed8bda131a9c7c1d903a234729c3ca8f270e2e529c6c31b05be4e2e13e820ca71310cc21a8016a70f2e9c3c08baca70b2e5c9c1c745175d4e065a18b3518462ba29bfc2e305b61dda9bec3db1d794dee0ec81d10cb14de621c8437002d4dde046808f08814dd60cf818099b70bec66d537382b2056c0d280f8a6e32d9c2c48b76a6df2d943758b62a6db168c2fc536b966e162459a53698d8219627dfcfbf17494d9e5c787d517194d961ce9272a6c71d045a7536196b62ebc3a08ba09cab39545c786eb17194d7e3ff856aa6bb1d145ca535b868a0d2c1cd80f4a6b34a245b85357962a2c4c3a28b0ca6ab14dc24d535385263ec29a8c17703520f42826d04d13554d3e29f8774a69b01bc2838f0aa43b46b490e534b83aa073c1e9534985be110a9a3c1cf017e04ba9a2cb9f0cc62e025dbc5a9176d4d0e35a86b125eb005c97a5167861e459a86dc59d21b6394c32d4c878ba6032c64353419b3616dc2c58b6ea67f08748f8533d8c2e48da99dc30911d94ce63f88870a66f20dc188831300894cd610f8c34a6670c4c1889306a663089c1a6532f8bf217ec262811b21253cbe0b08f2ea65b12f439a53298d8e4ca2995ce05188a1b1c3629092a6531b146e4530d86320c5c528530588721ae4438530383a60c541e98ed5054e0a1a78fcf1f25bf1b1c362886d10d2374c36386c525be09349818317260e1cda981c24d06ee4c0c2fb8f0ea5bf0c6400a824d245d3c7e78f801b25e24b7c21b843925c14b7e978831910e21cac9174f1fa5be21c491293051d024c1c3008f1f106a010c1bb52df886e10e443592df25c2374c044930d264f) (q (ReplayFast.packedGroup 6 0x1db433c9622ac4f1b545eb4ef18fee3bc2b12d40124621952b11c1710cb158860f486e0ac3f1bacad852518ace49426bfc0bf1afe19742998656ac3b0a9460155538a1e2edcaa992e4ac3708a47b8561989de39aa9b6c4b926d9585e11280849cd71bac73556158a1a27f2a97d52f1089584e2868a20ac23302c1538408ac1f58340ad8f19086e424ab06c1cd03aa056ab05c78f2221582632b86e1230207a46fc5607908a21241ed9192a1cf005400b90e7135558169b8946516554d3e283934eac07200c4385601a2222d02affd35d175957f61bc8372abf72dac5bd8d37162d57e621a9581010950760e4819d283957b659e8b2707b657b2afbc5330cb944c668e913103a24dd2af2d5e51a3957d63bb8a590e254abe28692ae9faf0f6c65a893d22220ebc3bf8fd6abe710dc7e155f1802e00644d555ef97de2c1aaf6c301076157ae8888b3aabd310cc78d8086abcf27bc65a911113de32d45f78b0291c705a447182ecabc3005400c95e0abcb4dd489855e384f61dda8b6c50f22d95786ac589e2941f16a450755df8d864f8aaeec1170081576e1ea88492151468643691a10cb957660688a1eabaf06d40f15433a86644c26bdcd7b14812f9e1c1841917cd436e7f190daabab0b64103824eaba705fc04455d181da4162ae7ce1918ce2c6aae6cbf710ad572e1c48b0eab9310541eb82fb2a99571e27f8503099d5716312839b01d607a477155c390ae4e9c0758bf6a55f27f495755c19b422cc24d1c05d134619c293fc5a90b5649faadfc37f1aad4ff6141820c9d273a4c9fe55bda6b64d441a555bb8e722d9aadcc73916ed4cee7af933b1111536e18d94daa8ff001c18381f128fd56de2568462ab6b0c6c1e855b385b60f32ad8c2fb11d9364632a8d910cb156be13a83caab5b162458f55ab803603d2511ca2313dd56a648690bcab4f0f5c1c4844cab4b2cdc17d8b08902f0c5c40b55a387362beaad0c32d0b7535b62df85b701b235b2ac1c7a12b05567e1fa8227061e0d12acecb1107be2cfaacdc7b3046d566665a8d6aab2f02242895595a15a22baac9d593002d4b9600f92e4ab271f9ca1a55918a1e27f2ac7c1bf118956366628b34ab1733144cf55898a0e46c2a96c1ab00dd481618e952d240a0052ac3d21d0a0e1dea90ec30f243a01baac2c6492825560e1fa82f304f6089c15b4f1b86363c6aac0c31d2a5955fe5028fdb2afb10748bc557b885e10b47e151e38766478c1d852afa4ea4abaabcc30f235a55c2abbc3091ee555d604b809908a555ce0078856a07b19b481e5571879a0f2c0bb956f84f601ba040c9f9114a27bc65a83ed01022122ab6c41d10bd55ae295884493070fc44c155258b3a185ca92517998a245e288bc66d222e2122ab4c54b224d559e0e4819d03d5559685e876aa5474a8c9cc9484aac72cf43ea8b3eaac3197c6434681aac208b43408ec2aac30ac43d18225001e141c91e555f9c322cd2aaece191605556e5a08bf31655556604686af1cad555e4e48a14aaab19b433588aeaaa719740d190d6822b04540205551973e544e5d687cf2a25553e075834c983f33ec65a8ab3187e1dfc60f554d927e284c6eec3af10be09a46ee554b87be0bec1d755498b463892aa3d2ad0cb220d43b883d0aa8b218442e94d90f9e535aaa1d41b10bd55065088cb5272a54fe5f79136a997532c5d95521a4ea3472714ce291b1d4e7ea90939eaa7b36f48c2553b885e10b400b51d5863a4752a9cc943045a1a02a9bc5a92a6554d62d589e0aa67143c23887750ace53124d8c9b110bd54bea978760aa6316a432b865502ee140c037552f8cbe13bc32a552d82fe363c85f9400aa5705dca8d4beb97d602227e1c0151f8554a63e28c70a34b0c548d2510f8fce443a75ad37f1d69500633a9400aa4f14343f2877480231e3400855258ce6172a81ac3ef2069548e11693e4aa431424044551f8a120062a8ecce707a20b6c143551b8562102aa8cc5a30cba05fc13b8275008a12fca8a55178daa17e2a8ac5a9003205f432e5513a842217aa88c5f90c1e27caa87cfd915dd54361f48b14aa1710547c65509906a192c85f55078daa4db2a82d1ad061e52caa81cd27162153c69f2830f054a53c2a80c045008217faa7fc2a70ef553f62b48804a9f71aac3578018a8632d9c5bb8b2b1b2a2be2553caa7286153e620a8b36a9ef14b44234d59963e356457654f5881e2ceaa4bd49710b953ce20d8b00a523215c2469290a9e346b41e554ef90c2539c6c994d8a9db24b459254eb84820b92a74c5891a5d539e4968b28a2db16a47f8916d28c20062a72cb2916ea365457b4e9986363a62681c0871a05534618d94d0a9c7506c42e54e188362ca2a6fc31d106d537618d938b0492005aa6dc277041930a63c18c291d7953669328b2aa9af106c59354d59736534e1f48ebca99f20d4a6754d185060f4aa67c01704764e2aa66c017048e4e2aa65c41b165953260be86af0cb14e2e9c58016a98f46c404494c58eea5184403548da91a04a2a61c0870112021482654c18e722ceaa5fc24d06dd52f62ce943321b6394ca5dc08d26e9377ea30916d1bbd52e61028836a96f2ccc59e94b58e822d02a59c34b068a0e7c07a54b1989e34ba8edd1db198952be5a1929da53a3312a56c84907b6349c58154ab87b60fa458154a986262782903c65f240e) (ReplayFast.packedGroup 6 0x2ba451b8ab5167a2cd453c8b4716062d041c383e9139a28145098fdb1a4e40e4667841d0cd645e24e6c0d71c92249c6648dfd066d26fe1ed887b15c6346c8f296b51106439c7fe89bf161e2c4c5838a2f14e22ab458c8ae50f9e162470c91f5253a284c3bf87930f2a197c3368e490e1a1c3c4578bb708e627342dd81ed0406033c444877b095a1bb427788c2937f3ff48f282fb072e49fc41f88370daa0c5c5db89e72d1626faa26c2fb16da5a2c57f51e58c4e472a873c3db2d6e5ae4b5d90e726e23e3c9e8966f23e9439e17d96b92c3e506c1cb8e19107e284c5088627124e41148734d1b910621ec57191cf289a346c51b8ab5167a29e49b58b4716062c6c20d94829a370f6c8f28d1b14862ddc5608a8516422c245be87cf081e0dec8fa8fdb0efe249cb4cc70f041e35a28f2c3db239e293c5488acd16c62c3c5d08b272d4250941bd8af52d263f6c31383a101fa249c6b48331041e032c387815703d2435a68dd1cf0c5a346c2c49699162628bc5388aad16321f3c70c91f5253a284c3bf87930f2a197c33688ef0e1e2edc45786ed0dde087c8f289ccad3318b468d858907b6473cb459469a8d210548788ae7145629b4554948386f63f6c6de88ef014e4612a34d0f115fd346e1ed8a3f157a2a045b68b07163e51a45b387cf1a360dec7ed91f50a5a249c3ca9482a89b473c43d9699146e2ad459e8a7926d62d1c5818b1b167e106c1bd944cad33220c43d96b92d322ddc5be965d2d5a2dd2b4cd0f12d315aee5898b1921f65ab458856b997422e645cd941b2d59587ea488ba92c3e27fab5bcb6316da2d9c5b296552d5b1e0c8fa5699ad325ab45278a91159a2c3c5d096a115e95ad65ae8b3714862b045428b0916fa5a845775699ad325ac458f8a33156229d458d8b3116025ace57396a1882a5a82b58c37b07022b92b4cd1cf2d322cd45a38b032d5f2c6c60d8ae8ad330f6cb5696af14662ac453a8b3116025a6457356af881e1624b578d75126233ec8228d2516215abe5728aff145629b45548af7289b51347ed56ad947e2af45408b6d160e2c7ca348aed020e5a4ab55d04514215aa63ce96a78e1a1c3c9ec8229043e48f2b51d3d90e195a2e06b83871953432c6548aceabdb1bac86e55bb844a30d2aa9c22b2352333461a88350f4e554aac7d46114b21deaa26c6eb11dd40261cf9008a6c74efc43851e38f7e1c32873cd2515ed2b8e5718b9f172a220c7d5c73917592b8e9b1887b1106168cb518ae314962e345c88ac916c20f6c5cb9679284e4a748fa8e190cbe19b4335877f151e1e0c3ca8a11176e52046c888b7127a51348738657122a0ae40af91e295c74d8cb3093630b4618342fd91ef0bae220c31684b515c62e6c5b1878f222227fc6368c5b10f62e84a12958f1f56048c57a89af159a2a4452796a115262c3aac7cba1284a2e6c5668a912a8a57b48278cc32b1d2b8e9b185a30c1a17ec07e888310f656ec4cb8739175e295c54c8ad5165651acb458af92d262b8c589569386020decb49568b95aa2a6452b96a118f22c4a9b1c8832d3a5a2c5c68b9116e25a9c3119362ad4f16245c68b3b07b6220c5c88ac9149618b443d8b972cf2509c42f91f5253a284c50887930f2a19b449e8899116e23a448a96a5132e2c92b52cdbd06023a0c47783af1f9607fc11a9200ad17220cb4596a3a9822cf2b45c8832d165a8c5cd874716a15a8eb45888322e95a2eb45969f8c464392b45d69d11065a7c5278a91159a2e6c5b98af50f1e0f6c4238a051b7a35d4593887b17425094b508b0f07265a2ab50c3db05f65a3a6bac301070235d2b4fc623132e220cadc86e30c465a74441887b18f216248e788ef140a44443c78baf15f22cac60d8b12ad3b220cb4dd69716c55a6620a968ea0e33f5483883b0ad2f56ec5b0569591de3f6ab49cfdb2d2336f48e2568f870e035cb46d0191fb55a2e7378e24ad130c044a9893117f95a1e1bd8ca2ad0b1624b41cf012c833cb4508518381ea0d1c1a493992c8139be18685ab0b52460cb328e6e81eb02e40cf80f4ad033864b3fc3d7187559f630092f1008159ee5d687cf176959e65c887cf172d59de31386db02ad512e046944aabf757ec57e567596b627ec5be567396da2df44c38afeace351745cb566fa8361f1c5d4566d8b3a19ccb35c6190b9559a600b93a4abeb1f3c8fa55378e2654dc1168225247a1434afa939b1c3a021aafac8072be9599e15582ad06953646035806d0a0e19d4b128d90abe30054af854c1a9822d02b32c2010085598e00e8126acc31834b2fc5a317ae17e4030924cacbb2df43ea8b74acb7486458c565996a61f545ad5657a6ce2e5ab2acb650faa2db2b13d4a32c4e493632a924d0cb955de1839576abb30364aec5129821203448945653abe6519c477534f8c924d3c5105651965a4c8e18083db2222103c99155f3a60a57cc4384f799ef22de2b27cb9b26e22e8cb0f8b12ac9b353c588564b8ac6144ab24c22b277558e61ff9638ac8f0e0c59453bf811a4efab22c43710e1590e76186572c830ac40d0806eac7f3f3c6a7923a9227113422782bb0366244ab1ec4a5141d58ee2079196ac73089ca42563785f64112b1ac39102514f0658993c115f158ce2b3856308e20222b18c7831cd558be046808b100558b610f820cac57183c0935629967a1d0c5995623a1ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ba41bc89cc9a5721fc38d86ad0d2a0bec31690711a562b045be8a43150a2dec8ed841507ae19ac3368f011426284449388ef196a24f42c7858d0b663f541d78335116607c444755c19a4a2bfa695c58905f634ac1ef88f111da254c48b89ff12462844a7491110efe57044419683175e1e3c6928b9715fe36a4b4c8b30ab833c045ad507185f62af451f8b6d16d60f5c8ed841523ba3c042968a11196a24f4838554d9a6e2bfaa9ac9691545549eae08afe9f5f005400c8faea78f005400c801713a5409e1c38ae69f5f005c4f34f3186f635a419882111e6134ae5bd96851769269e06b8cc9204e0cd238dc205173a0c8438d8677134e1b8c3758b93174a5ad47618bb71ce2590c10f9534934f1c6c1028b4316f22da42c48b9d11022eac43b8bb31e5a1f3c4a0ca111c311c6e10289410e362ec2497c67921ad1c6e1028b9d0dd62e9437786ed0dc62d0c5bc8b690b122a7456c8a5b0c5a4f1c5d5854501b219b46958c508a8b1bbc37686eb0dc61624497879505d640ec5028a0713fe23944ed8c5b0e36178c2ee85452bea269a2a2c5530a8a20624d3c1c30d4e269c4d68ce311363f2c2088db4925f0f5c17d95270cd636c47d78923082a24baa93c3d705f616246938a0513fe39244728c5b1f52223c473891128ee3f2c0b481bf0bc13ebe1eb82fb0b1236c444c88af1246249c474890d1112316c4688a0528ee3f2c7d780652a994f1e1028b9316862de45b48589173a2a7456c8a5b0f3a21f45d98fa52b92392449393c72a4e036433685b8aa4f0f5c17d8db10cd64a747d491db0fbe1a8c23b53c78f3a08145a1887d17662da456c8a5b153a5a8457d9527051a4b9426796a91dd318942c18ee89b6322bc459888911fe034410b8334928308145b48b4317620bec5bc858912a6263446489bd1066250447689ff11de0f5c5ce8a9d15b2296c190862d108e3314628877f0a5a4f1c40594d317e240e498f8c07113222bc45988d311d224344ac95c91b625534257855300ca1ca47e5943903ee51da6d8c2fb0b12254c4c68d2f1b6155361eb8847198a14b417d96bd037e3e0e2098db49b630bec2c48953131a20cc4a088ed12fe36c47bd84ad1f9612146da85bb0826103c7c153c7840a2d0c1eb8b6916f2162417d88ed13fe211c3bf88ef06425afc5d984152a9a4f1ab5fc87d17555af635389a7135a301c44d84111fa95aee06c85b8ad732ec4b488b92ad4b108cb52519b8b16466ab47c3e92d1d0f8e81d83e2993b0be464e4e6f8b4639baa88c5a52a214c0e0ec9302a567162c959550b9016542a958c05f256148be18c922ea337009c8cd4ce58aa633924bec09b12f95a4e20d9692a9df2164a77520582fe4812053c03b014d465604c9194a0c70bec831525987064962398c6a10e613e962578fa4aa23130ca88551d861e54729d7c08b275d4ece2cd93b2a773166c9dc504d80324132526c28314994c0e0459302a5a706ac96950bb861e42eab11c6af2c452fae9ce8beaa9e301b4a7854bd8b9252f29f1c1d927c5533618b94cca7170c6c9c5566f803e4cd2af4c39502ad493e35e924ea4e310c49384acf85f62b3a8e2c2f923893a4e41a8e92aba3186cae855698ff257a2a85c7172cdd50e617d9438a887180ca2153e7a7ce2eda9b2c31126c9435635c90d4a5630ad4958521b8b36486a933c53f24cd4d0e1d2950aa5ef1474ab445ed8aca17b2964c6b3268548ce18892c8a457023c91951278a3a449a687c5c91a1d03161df80c490df21bc97b4a97861e48aa2f9c5f3152d440e233910280bf0ad402f56b7812e026422a56b58f461c3ab56c817047a10dc96d55278f3a549ab53c0a928ed5a463d196a6ace70f5c6b4420590fe08127b3c4151c323d9c6da56618b5230d2b0fd60514212a7e3928a9eac13214c76d800ea8f351e4593551396ba2bb46ba8b1ea31b14d43de4ea3845a1c3a571c2290e1d26feb398b1886c73a8c5ae4205937e168c30682052c3e5982102c9bf0c1a20fc2d185fb040a0c7e1b18836840b26fc2d1860d0bf603f45718883107e21ec8f7918d2cc220dc060831f040a1c4438784d90f4e5004b04518d86f20e848c68b45173e2c5c5da942115fa2cbcb3f9512a31b473c8c6969116062d0458d8b3f0f0638d2b48d41b1c325aec8fa8a132d22501a8c6cb6d16322d1c57f93cb2319587e7498836aaa714d43864d77845652122cac5951aed46ae11291aaa90708ac8d4871109164ae29e8c53b0e1944a629489a2993b035c1be8c9c937f26fc5a28b9f16f644a443d8bb5110659ec70c8a131b7a45e49e88b2ea2f335d42238afca25326fc5cf8b7b16d62d1458b82fb07ae220c89491e515fa34944918c6d10f6544c5da5129968a2c5c1eb82fb16d616245cf8aa1165e21ec207837b22522ed4a898a131432249c47788a51c9e0a5c44349bf937e45e49e8c393061a4794737883f2307460c87c517995c626fc43d888322f22cf459a8b3726d62d1c58d93d108362d043e7885f142232d462889c5142626ec53c8ab5146e529459f866b0f063af482286eb0ec60fac1828303116e22bc48a8889217a12b4675517995c626fc43d888322f24f461ce955324ff188c63c5179ad6e5ae468d93711f1e4f44afa4d1bad72346ca0d91f521cf1dfc6664d1b96622ea4a4883012bd926fe571888310f6346c8f296b5137e) (ReplayFast.packedGroup 6 0x141c27e939d29895a963d29588a29b392447785b7060a0c0c8a656998862205ab4bc305111d2196a0d886491bf162446f411381c2044c064544da42e005c9c4944cad2b1dfc7c2568b8f5e3a1ab42c06b00d21efab41c30f044a4ff2b21c069045a30dab0fc30f235a46bc1a3822d01ea5472afcd1af0f5e3b6a323c39f2b9113f63d2850728c253146ef864709fa19740bf94c6abeb0e748d455c9861e46b48d78347045a03ac037521d8f4a4872a9cc7a32a721c3a723cdc90032424c8cb91a51c8d56e6b518774a3431df49ce91a0ab6f42fc1435577882e0ba42295569862a0dbaa9bc109053153061c389cc814f0be41bd80a7205552a665a884ea8d310d4a265217a42e0c740bf9152a89b05f4a68808b0d8657e4a03c50f2a29485e3fc82812ad245e6287877ca0e3218442e840d0f8a3c6a815c2f908360decb4a4fcdabb20cba68fcfcd17dd346e17c91c29887106c64648eb8a1e0a0c0424727ab722dc22a2c2050d5a1abc34a8545166e2cf4581936b166a2d1c4418b410f9e217450988e529d22ccc393839320191c9e34a8b3716821f3c42e8a1311ca53a4599862316363684574839f0da6485a2a2c2050d5a1a5468f8c4310fe15145d09469173d151681594071106081434a90710d5a3c04508893d196a284c6de882f0d561abc9a1944d0e4e2b045218b7b13d2331488883db18a23f5415c866b0a8a0eba393c6950d5a3c045098dbd0dd620b43558d1b0e4e45e45974727a6861a547808a11142623946de893d196a20bc7ea882d0d2a18b4662911107b631447eb865f0cd61dfc1d783b1100e45b4a62870f02be0ae43268507045a08940ff806f010e245448680e5014a0c4c06488eb01fa05a42f380710e4e22bc9008a329a37346c5d35407a0e2081435686ab0d2a220c7808a131422239465a940707264034a54953729d22dec5bb83db22223af43bf94c116e954de5aa8b5907b6444475e877f16a65306a9b93d9298952a65b394838e822d22a03c883040a1a5483886ad1e02284c6de86ab289a501c5bd9469a1ce4772a03d4070b123c045088cb51e5258144a98a33156229d45978309060e33148888c51207619ac3bf88b30e1a5314447847309de56daa03c5891e02284465a8f29165e501c888544d888e544a838c2050d5a41c4815c393205541c61ce90c72906111c025502b9c4a39be8f28e6ea01b188c41f4c439886403443f8b9ea01b2e3410286ad17421a548ee878f11062e6a621cd1f10fe310c5b888832b71310e10286ad20561a543168589188620bc3718e55172a2e5c5648a4b07b6476c8ee84151e0219ac336877f1426284465a893d1faa0ebc4578269117a24343bd96a50c9a38945924c43a056162410286ad0d561abc34a888320e2310ca264fe79f562e52621cf01142623941c9904d1fce0b7c8068c42a89b08143569317972e1ce45d75071a0e24c5c794873916494c5e5da8b9716620f6c3c7830121ba211a815c8832d2d347e10286ad0d561abc34a8a2f155a2c3c5838fcf16320ae420a9317105e1bac377887f11062c5c5898fa107b6476c8ee8d1f0f2a19ac3368a11115e24f4486902aa62f08143568b190d5e1aac7e782b916122c3c34a8b070b122ab451791d11e52284c58088e529d22c146d48ae511ca23bc2ee8d9f2aed3ca61808f28a56f08ac38891ab2352122ca5450c7845646ac133826305a6093a7f3c30d1fce4e6c41b5071975e587caa24d2b95e62c944d3cda11b6635d238dc4630e361ab45d98b4305f62da45bc8589173a1a541eb8d2b0dc61bac37686ef17262e9483888410cee1e8cb5c916d1e061b3c36895c909d639244938049134e2bea838cbb3082a0f5c17d8a9d15b2296c5d891dd23b63c04296866d142628444938cb5127a3f546d84d2bad062eca27dc395262d118e38d86950d5a118c41784fb167a1b8c37686ef10fe2d145a38b35156a28dc53c888316821f3c42e8a131422249c65a83e917de314469390390a5a36c2539c6e3105a2dc45c88e17169d13ee43f84fa92e72e5c3d18ba889f720bc35686ab0d5e1a54316907109f6293c5668def17422e7c15c942523b64774430866b0cda284465a893d1faa552c2a2c8b7122a07fa27dc62d0d2a1ab4838882d0d561b8c37584fb12e615147808d2b142623945398b7b29d22d62539cf01142232d4888877f0e1a4f64a628ba316ea385c5a94545a0e22df45528baf14c62b845da8b5b29d215144c68cb518a125ce4b98d2b2d52507c5ba8a7316a534aea138b71169e29ce4308c4f29d125ce5cb96a9175113ee371862d0d2a1ab48388321080a20bc41686ab0d5e188c44184fb1e02284c5088927196a24f436986cd0da225cc53983d71a4a2bf46d483a1242d29ce1ef91110efe1c343878495218e122c1078229043e13ac19a806f007e032c0ba81ae92e71bbc37686e3105e0c845ca942715922a345258b9114e60f7c4c18fd50cd636c227dcb7d176a2e5c1eb944d2d1636a4a3440a7814e4432231c71b0d5a1a542318b6316e62cf4b428ba088c71c6c35686ab0d5e1a546958b3726d648ec5a38b350c5a21fc15c8ab5146e29e45a294c1166612aca7492b71f4a263447282fd05fe31ec509847d10c23a6c20f889b17c225cc44584fb08ea118aa60cb4507d20c843118883168253043e7885d142623bc8e791e5107e)) (q (ReplayFast.packedGroup 6 0x578c9b08a730c961624a209545142623946d084470ae929cea20969b2a8a192c5098a110b1232d489b82f911de29cc5c68bf11735283e265807f0d5e1aac34a8a0f26c221fc82696c7270e578c96c8cbe935f327457f44cb90fe01fc357869521e2012c62e89af2dae4d84a718a11196a4e549e484cb197e488442194311d7a539265fd4b329c5317603f839715971b3c41f49af959620dc6998ddf063a143c4d74acb8b5216ac327864d135e30c48ac94d0941f01fc35786ab062a37347fe8c5d0c9e41024e9cf610e1a14d40374727ab5a2c82325c72716e5191e17c8aca8aeb2bd457c873915e513365db8d8f298e5ae432c44cba72a50bcaa194d729b253849de8e028733500495640838a1e2edca00805f282501fe03f887f0c8e578c041944107324e1c8ba934f14d221141ea865f1b1e106c9548e2126ca274a1ccd4412bc60e6441a85a90b56530c14184cb22b2110c3be8a4d0ca656ca265c5ab0b52534478d8e990ca61f141ea94c70efe54fc6218846873334cca6f94c30a1e2edc33a84a31442283cb1984cc810721fc323807f26f61ffc9c391751b9a16a42d594c30106103473792a8810716ac04186530c960e62041c31507a6081c65f80832ad10e662d484cb0b560c5432c8177073250642ba806f04ee0f2c158823d29b54dee18a887f0c8e578c62e91e30b56530c141937b081a5b1c28694c70efa1dfc3e2953f1cde5412a9fcba116b61cf45cb550590be52ce5088cb52a7d4dee2d594c329a23a640bb8653298e5b04737c3931cdd478e18a8c5d1a66530c0bf95810cba1434b63464780fe478ca00937b0c8e110ca59939b04464e32a59d1e326f6500441b83c50cba4f647b04647a3c6500418a86470b56192c4e9827704460f44681c05f0e1d191e9bd840d23c619d432f887f1a0634cc323942f2a864d82a17ca11196a4e5469391368c8f0e4c323961ea6f7478ca00865f1a0621fca848dcd106e0c3c1148f610e1e11cc3bf937b16da3e3c5d78ba91c862ed29bdd2a929ae53649bd8845277b4d3c3a08b1ca6f71d045ac51e39a0601fc6c7937b277a274c8f18443043e4e328f1cd8f13a616a426588350ffe54ec8f181770ca650642ba849b1ec201ba954d41b2a82217a8f1cd8f10fe19649ec84ff23c601a413b822307a21c3ca8296c093a716a495489d30e8200829ded37b0b52132c41a8d8f1a061ffc03f887f135e4ef40bb8653285e0f2c13b827d00de005c2ba9418a85f50bca8d96c10e1d50be41a95f4a77b196485f83d327b209f410180170e2613fc3df4399906a50bca39839910454dee6818d33277a363c4d78f612a61340e68186792802435cac2941304f6502c699850d0a1e1ddcac08087100d340e6c78bb71a064dec0bb865321ae531a9bdcd03106a13f45db849b1b1e01fc32c850d20824dec9a48443050258b49cd548da202113a9bdc3d30ee21c32820d0412a7626be4e980210e8226ba820d4d1008251ca681cbb71b1e520432b92ad1a6620dc1e487a71a053d8638882b30e1901fe43f807f02fa3d84a2095e320822a3c72a917528364d3c534884507aa197c6c794c90cae55642818587106a01ac04283cd07a2080c20694b310be284c47782f9226d4d3e4ff8c6d18cd45d65d09175172d319ea0d8c66a40b05f4b7f94c8a0833d84046808b100e21fcb80970320824dec9a786750cf25004699827b2986475490291ad01f54deeb80817d1b1e4dec32b93e311d620d452683d0a08321fcb8197011ec2578c03f9441011a022c40386272082197c9a794011a6609eca6191d5240a03841ea80cb291941060e6808d26f6410437055e3973e45d45ca548da7d244daa20d441164d4fa617c837b22853d8643f807f21e25234b0d8f612bc65004114966127d13d860be95810256076c36b94c90cae55649ec8503106a14d40428f6107a5586e27e97010936586ab82cb1f139a2b9ab81d70102fa5604a688084ac375c0461a961b043e50046c78084ae03022c0469406a91b21fc03f90f1291a05f404695e30db619d4a008dff045204acb3081db27d34fa438855e382fa5324aac93d92aa55236046808b100e13f4a4681e521ae578c03756ff8dc214bcaac548d811a022c40384fd0b0a1b8433c940121ae578a03fc17d062a10bc65f83d3217e56041e68119280254c4a46808511d6081caac807f00d6102a977cdc925dd5bf65d7878f172d47ee58791fb16195bee1be8eecadf301ac03487c2acab59545b14c0994a62a545688c08adef292c5468ac918115bd629f87beade701140208600ade32c5c59782f9162e2cbc57e96ef86fa370ab76c44129315bae178824104c95ba65cf873d17295b9e7298714ab6756cc1e856e58bf617e408b84b51a663c1ab71c78916215b8609290929d2f3c1c0938e96adbf0bc413254e7a9ce535c43056dd95da2dac58383e918755b6e17c968ea9cf3a6ca7356d995da0e0458f56d7873a431ab6acd57160d5b4e6e492daa39b19748e68656a62f4c5c5d050cd862a10b486656d190ae150494a4d5786f6355ab67c2a50e295b361148714ad970be457256c9835203ea432c86529ae219474d94e0ad8f10b4217904cad8b168c2fc80610ca95b0e16b8264ad830ad42054cc1823a3302b5ec04100860dca6efcddf2d72196ab52ce491a6d13f6b5284fcad7305dc86b44fd8f4a) (ReplayFast.packedGroup 6 0x80437084d90e652936141831b25fa533c0be83d1039a168c00f8c310e5a1cbc5268649098e0804388862326f7136437052fdae064bf26ffcd33040b21fc03f94d5040a0e646ff94cf2b024deca1787a70a1e00643fa8a209bff01fca6a970129be02126c7c17f1bfe363a77bc06b1ded541628687f3186154062b1855f1b11539613b83d09bff57dc6ff54d58b5216aca1754cfa3c632ac613872ea98f0b8c40254b38f921e0437294318ec2555c42f542f8086011439954198caa195c0be91e308d601125f4c4c117d1502e00c80172de54816b589204a80b023c04685a92a3e19529f1cb0d05f22c929bdd5812e06008c00c8f0f802e011478753738e661cb41708804a6cb090c39952fd9e361fd400b4f0fa5fa3c3a956c7c916c9481620d8eeca3ef0e5c77d51e38e663e9c3964d1b898e2f5468d500d898e403461a51758ac6157c39651298e5e159c399504d9d86409e386849525294036b3287329beb196472b85312aa5346e26380430e6501fe43d807e94e75ac481349afacb22d42231c397219908160368675255901fe03f86a9040a168c4418e2108c523ae768877888c701fc35482050b4647bc23184b529be34cc02246df8c8e15d2231c07f0d52081443f84630c1a5b1432f88eb00c6510436f9175083626ba475c07f0d5208142d191ef00c219740bf860d2d8a5004a8c887f08c634cc8f194c32882300c3be877f0f8a1b7ca9f841b2a091b7eb748b5888c7168c35491ef1a66118c25a94df0089118e2d18d330d5247bc30696c500c2500432e817f2a0211947b0407f9072118c441807e89fb0aa48ea44cd97362e8c041c6eb0ec501fe041927f00fd020e03f8083099a1b7c27e84cd01061034316887f18ce3174826939707d247dc58944fd90fe01fc2668083081a188c31686df18ce13f462e89af0cbe346c221812d05b623ac539831d02fe4754b6480c89a371abc0e6920498bb2db45be8b3116322bfc1f48c9c935f550ca028a1089fb18b4041840d099a21fc03f86df18ce13f417182db26fe1df43bf87a721ae143ca00817711d6195c34a89af07aa3a7c62e49afab66475418d808691d7022c047939b043e533a27ec4fd0c5a020c20684cd10fe01fc36f8c6708860234357817d2e02201c475877f0f4e5004b1294c927c6551c41a8771043e0f54806820d06f208c44d78847140a27fc6de8c6d10be3e848c29705164123ae357940b280223aa633cb7b14be2ed456e8b2f162e2bf46ca8e4107ce0f944988c7b2bf644a4a2846df8c4601241d0960d0886023c36f424f8032005c00a802129a62772041c4cd049e346c43f94412d36020c15c93170c9616246fa8e5518ce15d420d81072a86284c5088e491b7a23944778cb522de33447208d9f00ca178c8238303125e2ab45f084ad1115319e58b8c67202b0be47934df5849e133468d887f2d36510498b904d07aa192c2c48083050237d434a8e9923aa5514a618a131422300c4728cb50efe36846ef8afc9c1f1ce45cb4df580fe346c43f958101060a04266824f2882188c325904d07aa3a641e594c305ee2edc6fa883f0cbe1dfc1bc901515fa57ec7078bfca09b192ca20969b0aea106c64e91fa9a37020c045808f099a01fc36fc62300920e848de86df1e31020e03f942f10fe1334127862301061ffc9b2904d0d5615dcac0937329860c6c68d83cd0796559c13b94010dc1346e9c38e5528820f5496e86e10cbe4dec7c78bb51a362c629bdd4412836365420d80a09b2b106c6ca53738aee12cca8f9418a6cb188c04686af02fa560409581db0db61b7c32c95591ca64dea041d42f10fe093c9b9904d0d561434ac0808329863a64a6893652361020e28686ab00fe21fc266824f0c462edc041865f0cea5004ab8941305ee1dfc41f83791fce405458c83e9137d4056a20864b0aea106c4229015182d3f9e7f38b9ea85f5a7c03f44cd80fe132e3118996849f093c43f807f0c46265c265808b025a133453985ab063a05fc06496c92b6529ce045808f14e6021c11d93c9843e4e2a539c62d09161c347b0877f280254c43df86950a3629cc5da93b796320fa462e4a73aa8a29cc5098a1111ca32d442388450332377c51f8abd07d63f126efcbef16022c2486f8ae4925f2c3ca6a8b98899b0a04266939b125e341c043492f8a1e122ca99892f1bbd133618d922d1e35132e03f8623132e093c43f84cd276e132c355958117d64f2410f9685277a1c44755849529b601ba9e4ce6317d54ef6b4296c097d72fac2458088a76f188c357817d2b0204ac0ed86db0dbe5564a64849526f7571c27244cda6e6132c35584cca6e71abcb81424f849e01fa683c31d1a0d133628684cd0cf2283ca00424f9b52188c02483a1049e022c78c86d32b0204bc9b9424fa5b6093c10f8eab1c26099a03fc88300fd0eee8d683bb00be14d432c4e9f9d3e21829b2c1772d8123ae0be8d8f299255644758776a69f106c78b52a986c638d2820c2b3045d3ebea0095309cdf022c04782dd1f4e0f4c1e5952b04c126be5b68b7d166226bc58c4d9596f62dac58b8cbf993a2bf262ecb6d16fa2cc458c8d9515fd29ce597841b276d15166c7827d04ea54c404344cba15227a47d792f5232e461c60d8fce80ff20e403f846388c6151203fc4cb0d9a01fa507c27b21ae1dea265c07f0d2a132c507887f2d36))) (q (q (ReplayFast.packedGroup 6 0x5c665d386e5172953d625b84709b2b2c94a7a8d94ae2f2c445898ebd162d5c56a348fc2ae272eb4b88c73f173d50f652c943c9efb2edc32a86570a0e05c47688f7cae1f1d245c6570d83a221c27b8c22d1ee15c2e2ca8952ad8b5b145a8538997362cf49c48b26ae1320c41d857078ae25792af3cb0f173e579c684570585a220aab80d03b146a482ab61c39106e15afe11382608d7b1cfc35e40bf817e21ecb618b57173a1d04b5f56ff97325b2639f8ba2ad8702fc43e96c92d862d42b64c0bf10fa5b1e3a196c58e962e6ab61c73f16a9568e5968d752b455ae6179822704cd5946111870eabcb1cecaf24abb86d62aeaaf5cc8b00de215c158870eaa3f547c5c695e58e862d3aa8fc73b0e922d42a21c2f304ce0acc415542987122f22a0ec39b23514e265278acd24b22e7a978c43709f52aee5cd86bd8e862d521b5c73f0e962d4205fc36b017e1af433993390b3a2fd432b81d1299d13f635e808f098a4d8c978951e817f0dac35e859d285231d4a2180bf039e13142618c33008a49349c48e9086d716741b586730d5a31d45fa8bb7267207442638cab14890dae27e859d0d5a2aec41b836b0ce621dc898865486d71fa443895310e5e0dacaf55131a2ea394c386968513a52aee35684fd10f616743398c7510ee19540af84ef205a44c4912887110fa1f143fd9387255e5794a0e89ef02f619cc55d846b0a061ccc2c282450dc2186cb3b8bb12ca22d0ab3bd29b107558ee3a58b4eabd721c49b194ceaa630234b3b54238e8e2e4a55dcabb01094abe9c38cb5138a4abc5348e6d185a57aa957cbad174e38dc5ca46c18ffa46622abccb5127a2fbc6da8b4489fb4abc2ce84fd0d86155c36046c3892234ccb1d88368d8353cca11902d0d85155e36084fd8b3a1ab4a7995310fd221c421a8dd3283213f48ba865489fb374c2ce92751a6602240bf865d0aae0bcc41582b509f954c6356953129e621ec2ce867318ea19540be9175278e3f0c3a495f0aa631674699870d1ec220dc93395312c770c74a17561b974a2e4c3c48bb0a8ab2e549cb9454aa2b12dc272524da49a144c8e6806b2301501e9d8872ca55f167441b87f11a66485c18e92af1492586ca0346c3a8325452360c6c10d8658eab57c30f27ca0fd415283d0acef21c40e891cd0cba5966235872ca6c71fec9b155ef85f20fa4af7563ba762478aa8fd51f2365565e12292daaa3f547ca809596ac67208c1bb5625887210dcb69561f8b3a37328e5c6212395586e36086c3003157de1f493e8a0270fa442782f906f6404a957c6c10fee4abaaf7d013109d578eb1d923aab8f5b4c7d396c2a0974efc21d8cab209556de1ed95ad940224c2ac4c61d246d561630e8c78aae340b43be556986b2337498055599bfe45d432e55578fea4662aa9c4c723c5553612283972a8f40cc74249bfa25212ec2bb89beaa832c0cb578b34aa7f1f245ba89fb16a554ce8ba846b23c554ae12283970e5e50bca6a8733184e11ac1ba8acb249954663fa877caa132d047908b2aa9e710cc91254df8e8e2d62a0cc7fb09821cb29edc87b0c9d4ede6de8d569e23022c042831d1a0d344e68980169baf375c42e4e6f8a76128a6efc41b165d193e441887f0c9d29365bb93710bb9193e73780c500fe293441a864f1bbe3c4404581d907a6534410388050e5d3c4600b827d299e0f4a6efca4d29aa01fa526cd331499341eadb83d2949b01fc7108e6f018a18b435486af23c6533c9db93db1f023c446838dcd008a1194386877f1bbe43c45264ddf8d2a1b3c8728ddea7b71fd4140877d1a0e143c02253b78d5e53ec00a942e9e2301fc06286af1cde4f6c2318f10a5fb0b5c169872ea55b2ebc5cb900d8e8e2d6a7c0c2d905ba1cba788c0c5270e388435486950c5a1b3c41f83a1149a377e9db94ef142628444728cb51bbe57ba737c0c500fe37fe2b285690e5936565b88b251c822bca6accb7d16322cc47208afe81f35424a0040c581f201fc0628c67847e44a262ed2ad16cd192626291ee81f321fc03f80c5273a3884046862d225245d432a865d0cea50040bf8eaf011203e426084710e5a157439687c508e6197c1188245025e20dc32482f7149a26fc02584a304521c3c3bf82af108a099c50283791c9236f462e8d9b16fa48145904c5d9ab22d724dfc62309d6095c41f432d936a1c2419688ee84b72db4aa68b7c818b220c062420584f61e843bb40c5937e01fc2d180c5003e08149b984c70c4620fc43f839d063608fc397880505ae3c44a63825b1cdd26fe69980c481f34c1c8f740c5840a01fca6a93731c42363c98380452832119423584b70cf25004a8a865d01f2022ca6782431ec221fc3dc807f0e5e0b5c3e2940104ea197ca6a8e210c5a03141e582b705ee0c5410793470c92012c1328379137e29349cb83e9162629be3a38b04949b2ed4597841b18cd26fe4df8a4d109202845028927065e53ca526cd95165d19261d09676818b022c062883687773e045cb420580fe21fc10292fd05060c6c6ff85a3299e10bc0be83d107aa29343e2864914de0eecac491ac94df01fca6781cd03aa103400f801b0c5a4034311883f06f208fc752820d18ce083c62e885f142628444938cb5108e29bc19793e305f21e3c595500d9a3601fa324c07f25fa533c0e685a3003e006c80696230c4646c4387870d0c92) (ReplayFast.packedGroup 6 0x15144f787890f161e3465a8cfb18a238944598b1311fe45827d7c87d10ee155c3568437244a59141708adf06f20c54b898faf2f19458661180d722c1473610b83369f5f1e0c2a2455787b221dc43e8faf2d92155c8e68db78b462cac6db8b4128d632d449e96e4a39b1cfc9c44557ad92168c045808f0d5a4894a88840d239a49340af8bd71156183c94d967713de27dc65a893d19e64f34b72855715a22cfc7fd8b28adcb1ab45a097511655155e65a87831d7a155c99b921ead932eb4b8885a30d5a58d65f6962b8e962d627d7c87d0d5a53ccb7f887d10ee1ab4a7983d92e26168c7d78b9b16561af471080bf16ce168c3568b1307d20be46118af90c1e5b927d7c73f10fa21dc35694f307b210ccac097130f06168c593962b061e49141fa8faf2e4158ae1c18ef5161d51be2d186ad115658ac2fc43d9817e21dc43e974528de5b24b1a83d90e362c521ecd71307b2579cbc6c73f17310f663568b4116260f6468455e78f061cfcaf356358d5a591417084370116023cb1a56c98d5a51bcb2282dd086e0c549d783d2a8df5d1405f887710fa5b245b48ba516f22cb45ce8bb117561624375878328de2d0c18090dd222151beba296c9173a2e9443e8bab0f8e21dc5d887830dd62cb405f8b690d5a10ccac0978d2f225e2c9228a05140e3de44e482f90ec22c5427791ad07ea19d47d78655010e0874a375791973a1bac17b830f1ef22c5450294d2ad935d1405f887710fa5b24925d78f178a5c4c9c4924b179a27bc63d8cd12f222b445d19259167d5e465e689ef0dd61cfcb9e56c9ae8a21f4b64978f9e2a2ddab64d78d10ee5d1443e8bbb2f262efc41d89ef196a5b245808b2f1652534c59556c9817e21f4ba28bc52f1a2eecbc98bbf107627bc65a978f125e5b245df883b13de32d449785892f2241142a282f924415e4e710939b044a51babc8c2f7061e2efc41d912113de1bac65a892eaf1f21dc43e97452e255e3621986ad10e12f9e2c491210dda1bbcbae807917cd151641d89ef196a1ab476b854510895e2e3568e031d7a151632f83d50a895d163569744af135d845b35759aeb22caab6ccb352db200bc583551388d6131a1afc0fd06bd39865ae8b35163e0d8c7309512af0f245c2f15785927a36d2875d2e721d5493e3d8882a89fb02342d184c509fa13fc927564dac9a2cfabc1d251277e3a42b6ad6d5163d5e0611f816aa22b046c88a577f8736097abbecc850e195dee3a58b1caaab168c0ea81d12e1a22aaa05c01528153f3663d8cfb1f9a16da1f1d03b2aaa0f8abbccbcd06024da67eb89ee954f2a9c9b45673841e59ca7fccb3d2b962c3c7fc883aae074ce43f88dd38872374a1d6c30106b20424449975d11d205a41d65505869e10c48b297031c8d468699c87f1086a374c28695052c2a4682a98d5311a153c3e00c8f0e9be737cc41d57778dca5d561bf9754aebb22cc457888f2eba042484e577582d20ed2bb9c58712a55dae388976b1c415dc617d8b2d274656c4733840f0dca1bcc907576f9bde360421c96c315e95db671287112ed708949ce5769861a0e3c8d4576784561c52bb2c17d086a0f3264ccb45165e0e0c180883b13da2fe464c872eaec7319c9cf5609817e388461a822529a94e96115960929090a961528286a63710e49bc931b27495b0e18696c2828b08ac0a2575f97a20914674930b186552661bc88710ff65264971975f15c95d863a28b60ad870464b61575f848a4c2a8b9c03d007245cc54253bb860e4cea0a2c30d111a09149dd9485071e47640a28e1304b95d7645d888902120192badc3d71a9e1c941d757598e8a2c92a98d531114e5352babc0cb22cd5d5617c9120ac77508cb9c8baaa84758eca118b56aea72d5c23f8b929b1f022c2d19255011e363c043831b245a2eea92ac01d24a93e1e65a893d1f0d5d461808f8787b63e1aba7c08f249a514c043574d85be1cbaba5d7392c771d14b1d5255896a4952ba4c049218d593e39f8bacac0b30dc114806e87b32e8c5cd86eb0116023c05f89ef13da5814b279645086e0c347d383d8ac6b0c341ecc3d906ee16ac6bf43d9861a0dbcb1a8376875b0f64226828f07595d1eaba8cc7180e0f642265745a44a022c04794ceae8716a423591b2ae8332047e74f0f802a3c3a728c0391ca15cfe8888b34ae7b58145a04ee796d22d945b08ee716d5177e07e85deae771b94ad8573996aa1d245c8573796961d1c5b840bf90fa02fab9ac08b011e533c99c573385ce1152b98c82705a21ddab97c1411551568ead18b42ae5b08f41bb572b8e762c32b94c24524f15c36b86865cae4f1cec6988af2ae4b0a1c7055723886a21c2a75c24328ab01241305453886e091c18b8376a71f0e5402496ea97eb4f8ca2a4181870e2b3a0a8c2f129d502fe35680bf18ea185c0a880b920b105460a886ad18ea02fc81f88770b3a19cc5fa8bb7030221eca29938f267202fc43d903f1775514e6e48017008a29145dd418181161fe4a298180ae432a4c043571f809246f26cacd95161949ae02f926a8303022c90b8180a4274e8c909545380d601a451087c30a1e514ab8ec43726390e16a2f838515c9054605f859d0ce61ab430b8c750caa5c74729808d0aee157c37084eb033a07ac0a89058ae3b549405f570d8abe11ac8e65149ac5e5c322a2c54522915c6e21a817d217d)) (q (ReplayFast.packedGroup 6 0x507457c4a4d90fa02fc5b38b4107b64dc452b8a9915aa2164316883b1dae27bc4f6878b0f1a32d44688c51115e26946d2912b0a8629349068b9b0dd6411425693baa41b1fec674512b817e2d9c356931b10e2200cbaf92e32781369649e8b4116565cf4a3583010eb60eba5dfc0f910fa02fc1d6884107b236941bc8bbf2496579c18691a917752efe5df86ad0ff633a49b14da587b20eb407c8bbf0f0621f441d8ed713de0f6c1f4921f196a52943a2865f167636946e9c73f1679369604686ad26c638941868ffd273a0894a808aa6977f1ab405f8da506f22efc43e88411006492caf39305061a4bba5dfc38d07121d2c3a2815d293221ac6e9415d87060de48cb8bbf25362c7459281e7009218945e591ab02b6057424594629b4b21f405f8da49beb35cc0af80fd03b536963c188411dae20ec8c783d507da0f6c1f489ef13ea27b459a8a3714f22ad491d936b243e31ec65a89db11a206c426688b3115e23346d280650e8a2cec1158df5290a492a6fac0fd111a2f2c58d8473020e042406d85ba9b4b1e0c66388bb0f9a20643a5897c81f321f46fa80f92dfd13363c9912a81f337d443e978f01f221f49ad84cd06f20e241c18b1316565a644acd39d1c4113366fa887d26b62e6c3758a5715322b5405f83ad01f2150c5e28589011a0f6435688590c5a20ec89089ef13da0bdc63d8cb5138a234462894051c524e7c90681ed249a2cac33592c10e761f14266878d116622bc4ac89a5149a12ac2568da4949b29346d381c30d4d133676b84cd07aa09a470554058cbe19d4a1f9400a41b21f45cd86eb017e0eb42a18bc522420be4589883b13de32d462882f714ae2a6456a8589011a0f6442c862d1c524e7c926866b1776089490693f99bd63b5a906c83b13da23444f78c7b05ee16241ea83eb069622cc45780cb1f2226942dd84ad20224834353524da49a2eea9adc87d01f237d404686ad26b60de41c48383271210c418a83712b0204a45dd941d17914e2639f8b26a6b70f6407c808d075a02fc41d89ef196a380c32f8e29273e1e0c76b83e90d5a501454b887d1bea0f544208bbb179208948d9d35b2d0a33326fac0f90ff61ab4438840d2582150c046887d017e0eb41ec8df516ca294c54a8ad117462ca45ba96470b122f344f789f918f6229488c8d0b236611f45a951b3979a27e4452920b13da2fe460388f5236537d635680f90ff64b0443e83ad1bea2c845bb8bcd13de32d4701865f271137d61ec83ad01f237d435687fb2582023443e858927f2197c33a94010db61b54a1f837925363c641c18b2b00925deaa1fc841107634a44f780cb196a380c4228849270e0fa4a918b12a7f303e49c4c3d9011a38a4bb1524d907627bc65a8d431a52212458980cb07aa263a8d9d5751d1a042c0838cc71f5f078c2294e8d9b4e31cc1ae4df58ff6023443e80bf16ce342c3a58b4881f321f41ec86ad01f2200cb9180150032005c616cdef109f1cfc01040f987b20eb478788410d5a10d40be887d109e0c544398dcd07a6341c1ea80f9040e37d456f9387287d213e1d683d91e1e10d40be8c2d16522f344f78cb5125e21f442093871d1a197ca00884f2e360c3c5884e8d82fa1ab432b88351d1a5d92616c87d086a05f435688710f8a30b45958745125e2c92616c87d179a27bc65a89c50eca30b432f94011a4e5c6c1878b12985b05f435694c91bea13bc6168b908ecb05f43568ebd1c060f5432f9765106a195a1d6c87d10ee2eb41d697108aaf4b042b185672a0e528a1d6c87d10ee2eb41ec86ad0aae0eb42d19634875b21dc5a2887d017e2dac356862d16f60eb43b2886b1f5e0bec9718b169f5f02fc7d78b6aa2c308943874fafaebe4b8c57e8fd9162d3e661eb8f771b611d9631686ad017e2dac5bd8ce9075b16245a28717174e2a8452f8add165e4d8c1c195ff0602103c854883b0dea44840d889ef13da27e437886f318f633ec49e8bf911a222946ba8d7323224464084975b075a222446580db1f31155e1ec855710ee2e9c43e86ad08624b0418a87c50ff642a40be971b21aa0f4ca008afd04d237d432c8d81270e5c6427789ef138a1d922abc87710fa0f642ab886b0ff642a40be95ff125f1ab443b887d1bea44c407c865c8aaf0f6443b86ad10e210d4854840d165e0e0c41d89ed17f221f45d694190a8a0be458b8d0b2c122d643a38b948a8b31941ab43d981161ab443e887707b2168c2a28ba517622eac3c18d8f02be155c5a191112646281c59689c9086e591491282e1173a48bc73584ef2365155e1ec8d8f10ee15145d8887d17562e943c180bf16d21ab421994f30aae24bc0bb8e91173a2814503909f062a1f143758e49124e272457d92450ec20f5427792d929464ef4a8d8b150cbe349406b88310b7a3e145dd4d8f8b461ab432b970d2a2d24be2a2887d17560f64356843329e63a445ce87411b1e2d5a2abd78b1d7a0c3ca86454587b2168c05f887710fa022c04786ad0aae427c21b9645244a1f14170922f0a8a5d3c8d9974309de394c28195071156395c8c096852e2624bc5b38b4115f20f6caa493f9162524beb8986ad0b4617e492989ef196a33ec4e292af2a921c54497820f2c6259322a2c557086e0f64356964505c20b74912909f0b4602fc43b887d062a382c56f83d506f25c4c7d78b6715aa2e8c52b8af91b02) (ReplayFast.packedGroup 6 0x2c4c27e8bba93c30e241c68b132d862be24bec3db14ae2a6456a883b1dae44844f7877f0dc61bb43778cb519f62e4466284fd0cd62c4c197829f1f311d9600c966887b303e405783d90aaf1ab41d6815d0b4605ec092940a87b31ab407c80af028a0f642ab873f0ec9244e8498dc92e8122ae6668aac8ecb1ab41d6815d017e2d8c6f78b730b1222ac4f78765196a0bec8888b0f0efe1e3c27e8b8c915720ecbb795ca8ecb2b3452789ef196a254c888903b099a31443bf878f11662e3447f84fd20ee3fe22abc6ad10ee0574b8844fd9c4a16a42d596170e1d0f660ae8dd2875b1fe4b22415da67210dcb8141458d5a485ca8240af817e21dc43e80f9028a05740578b41175a2d9c56a8a9914ae2e6c595946b06020e0c6db8b77107627bc4f68081196a24f45fc88d1198a3f543358be6815f21f443b81450c5a02ba0bdc6ad17ae22ac30586d5176e1322057c7512e224e2405783011ba502be1c1883b13f222944f68bf913de24f46e983db081e5c047338d7301020ebc1d881f7015e244a0aec0f910fa21dc0a286ad26721fc4206815d16822eb4bbc8b2a82bb03e4356815d0b462fb4bbd887d028a168c732838302f61ab499c840d0fe20f6435685a317da1d2c599417b8d5a168c5f688772c55057607c887d10ee05143569339081a1fc40bd83ad163605744f78cb51fae44448e7877f0f1e3334592415d90761d2c3a2973502b90eb607c887710fa05140bd86ad267210343f880bf07060eb4418830105f20c1418191cf166a28dc53c8ab5166e20ec8c789ef13da020463d8cb517f2133474688af1166041c44488cd01b616ec239847b17962cea1eccfd71262319479043ad87061ab499c840d0fe220ec4f68bf90a8905ee3f88c98828b1ab490b91a1289a51a400c8015185903e60bd80f9174a21f443b8bab17621e0c1d681450aae2d0c27e9111173a37d450386d513925864a514145875a363c07c887d175605ec04686ad2f0605fca37814509724e421d6c0f912fa2cb405f887d17561d945ce874116ae0eb438d8b150e720e3c95b8b92875b03e452d8ad9017e2da45d2817b10fa2eac43b8bb116f21d945ce83ad0f061f1c4be8b2d07b2281c4e4808304d21d045ab82f70d5a10c4ac0873917262fac11e962c87b303e443b8bb1174a21f45d5878302f602341ec94d31c06444458a865f16860e3c7149699273d25f607c8a5b15b202fc5b48ba502f621f45d5887717622de43b28b9d075a0be458a830116860bdc3e3878312fa281c4e4874101062d5c1348739172608ac4f091ad092a5daa4f0c0bf23aa56f24bec0f914b62b6405f8b69174a05ec43e8bab10ee2ec45bc8765173a0eb417c8b1506022d0c17b808d07b2380c75e865f07aa38a49cf821d23662eea1d6c7c70dd616243c18543208a23bc8e189d9138e2814336866b0e82020c75e9111075a25f41f5939d103222bc0f6890d18711d960bd920d0ec924be0d981871f6d1d960bd8c6702f6506435687fb10e24efc07c939d13c205fcaac417b87b203e47e18ba50d5a21f443b8bab17621e0c3b28d8f2aaa057c8a481cf02f605f44558b43260e4c8c7408b2c8ecb03e45d28877176221f45d58783017e2da41ec86ad16f216243b28b43222228144978b9d10061bacb29492f81f221dc5d88ba510fa2eac3c180bf0eca2d0c8888a05124e0f6c5b483d91f8624bc21c824526164b8c57d8b1521470bec692492f8e2e03e443b8bb1174a21f45d58783017e444450588a513fe28146de892716d22de42c486ad165a5dc41808d7526462c544778afb02be0e6c3728b93256e08ac89896610cb91d9605f80f916d22de42c4876507b203e47e1843510fa1ab4b01476581f221dc5d883d91f8621f45d58ba50eca281c4e48a050d5a10d40be88710f8a24bc5c986e5185e23bc13482f707a53e1e574864716053a4633c9401045230da5dfc6ad1f0d29363c5878d11650eb6356952e81f30eb41ec86ad10fa03e42d18d8f02be29345d18bbf167e428c8a4940b24a25e0c6fa8e9124a610344f7893d19b6552458850a3967e2b4452985a30d5a13f4a0592592aaa073c0bd8b2911563a049834bbf90fa2e8c6c785a30d5a05fc0be940b028a5e32526c0f9075a0f645268d8f0b4621f43568bbf2292502c92897831d22427c6fa860b0daa012ca51855f11560d9c1b692da9beb1ab49b6965e977f363c2d1887d0d5a13f4a059555039e05ec5eb88ab0c1e4c1c7408db725361e0c76b83e91526487a526c0f90d5a0f642d18d8f02fa502c0bf855728de157ca51865f097e01140a283ad10fa29346a18a931625155e3568556949b51bc25c836a828b1314851843128dd03e643e83ad07b203e45268ba3028a5e324eec019002a005c4ee414590fa2cfc5298ba315a2496459481452ebe4a120a2cb3f14a621f45d18ad1017e2d9492c8e6d108218b441d8ed7231e27bc9c3878f0f2632d467d893d18a20f8c45988bd11fe0514b26947f042d0516594887d017e0512526c0f910fa0eb41ec8a4d166e2ddc1ed87831d7a28146de8c251e2a21f45bb874b169636045778bbf06f20e241c18b0916424b8cb9480492c492efe43e8b770e962d2c6c08aef166e1ab4baf953126c62c8443589e906024c8c0f38df4949b0eb407c887d07b22efc5268389071a0e0c5898af916565d7c5dd8da5861a)))) (q (q (q (ReplayFast.packedGroup 6 0x3eb274ec6851d3904be6129676822f184c024839b0236045c0978044a80b0c348d45191a3222d141808b2ea7d7046c08b8d1300814f9e44f8d26a78317dc0eb91e2a337466c42e53bf87aa457a92dd25b1e394eee1b28361127a33ec2068d4f07ae0bec10783af066209a4917c0cb041a4fba916cbd1098609148948ce9245e50bc18b8e81245a5b8285bc8af216e0be4181946c9b1f0a4c2e747d789e61f5c3b04d8d80be06b429d846729fe01ba0cac59f0922174c02f8712815732d463d858b22be21142db82a1032a14ac457889900ba233c4ad89d1277602ac06d832b1b1a363c4a940ab801202ac8838484a77731ec2c585b70a56254423f84750f36363406d80ab0152254c3ac92b29b1b31ec2db852b1f523634444539f84a23c229cec61920b14e465588a3314ea2b9c5808b1f2d42035caa0915127b62c8a9c4d3db17154db67b487e3246a1dd2635cc6b13194da693d90929b7359648ba8db8a6c71f14753535b861a55329a1c5a929aa092c6e8531b8b5216aca17823f1ba1241e11889069d633ac45fe530b803e3742977c92d16413e3e7c780af1d1546de8db8b2ea58b1624b4452b987a20f2c0e89158a50b10341e58f8ca4b32c7c5ae8b6d06c62d7c54d8c4f10bd3a2e7458bc316b9494e3e295ce9f1b3e349a1943a9e2f3c5c59752519e424fcc1ae4efd9dfa2ed2926cb7f17121e245c1524b95162dba91dd1510b76485e5ac847f1729483658f836306b9475633189b0a38b106c5914e8b97863a2a64ccc9916f546ee9a18f20a3671ad430685faa3432c145678b3299ff0be467f516587d229aa859d0bf21660f32895c92d08364edc50950f996322cc45438bb4a077251c636894b1b7a389c7ae92629ff3166c2fe85f903ae3fe2079c06b00da03cc00d822e9aa740ec9234cff87ae33fc6a950d98e722e82862d4d91626355c59550a586365392845d44500dd412e303859b211630f281dc08d03ae32149534ff9a48e049c2e7801d0d1e127205bc59b0ba24c6405b801d187a52542fe4fb7a18a2e2a778cb971de23e663a48bb29de3220c26892ac9d1b08046e84e67848a3102714d69f15fd37d610783369b6f249c5b6864709962cc26d2c6b12589363e87e86f10f35363685582fd0f3635ce379895299ef0fa4b464c9996424c8c59b4c2da2ea144a600cb6d1f1e16ea5f5c06f19163a1a5f3c83508e12f0e2c5858916dd04be00f821d235633dc00b812f09724292097c041025e2efe10e823d04c52afe00e812e954f0e2c17f8bc293bf22cc7ad8fc4934f02ac0ca8c008c6303c40348aa70c3218c41a582252482269a425c59f1095269e2ea85cf0922212e2d089de8c63289457f861919622cc41c080f100d201ac1ea800f235a06b46658bb5168e3e3472d85870b3e16842ce830116fa277c5c58c17044a24c44d3870f196a24f43bf83b10c62212a553c0f100d220d495c84912482174a4f0c58b1715261e2fd811b28151c6e41f86ad872e1c6c3278f8d073a2c645988b6d07422bfc5a383d7193a1ab45be471b873a2c645b6839716620e8457f80d7171621fc5da83e90cc64fa2356cb1916620be457f8b6d0c9e2d1c1eb8d2512462fe48e280fd17ad155e50f85ba89fb389c4b494ac88770e1c1f48663130d0f661c3841b17fa0e666de8fda8413082441a91290e5e1fd43b68ff1002d05ee5a18acf16290536b0e92e4828b06dc0da835882271bc44a940f98da246f205fd75316d102be43d86ad017e03e40578113011a023c3fb850d028a21c443e8beb0876053438d8be71629053607c89e1022702bc1cc80bf10fa03e435681132be605741d685571f861c6c58a8bbb2c4613f2089c0af10ee2ec41cc8b4301f22cb42078301029a3f0c08983d90b4605ec5df80fd023624c46b98a4987022bea1ecc87d015e21dc1cc8bb102261ab40a68fc316862cb4180840f017e2da407c8b790e362c541ec88711fae4f9c86c91bb039a24c46ba95a315f6292432b95df106a08741a28abf03525842524cb7910ee2ec432f86d5198a055c50280cb1c9236321eccbbb2c463332089c14d073203e4356933921b246ec08985a321f22f5a089c0af10ee0e645a18bb1165a03e4180840f0fe23f5c498814d0d5a4ce486c93e71f862de46ba8afb0e5e08c411f918529aa292458a831302250536057887707322d0c5968301081e2ec405f887d01f21ab404587f910e23f5c65582d512620f64553817b01fa35cc1bc838120962bec024814d2cbd2a9e5968b4316f21c6c6ba8b1515f65dfc1158bba87b303e43569734873302bc07c92172e2902be07c887d10ee02bc046808f028a459421d83d916822eb41cc8aa7140a309441d8d8107122eec6d28b1297d71ab42d19626954f44443bf8ef092fb15dc75043d98e7e03e4057814512fa2784047808d22ca10ec59e8aa705f62c3c1ec874517192a9e07c80af028a2cf4047808d0fee459421d840d10fa2a9cae58be787b22eea553d369107527860478145011a1fdc8b28ce9087525f643b808f028a02348b2843b07325c421ecc1450d5a1fdc8b293e727d614340468e251de25854bb685ab0e16500455343998fee33a20a2c50d0fee1ab4618939d07321974ac895d2815f02fc43b887d01f21ab4057814502ba0eb42ab83d916ee2d045d68b6717364c6c1ed876513c23b5c4be877f05f6) (ReplayFast.packedGroup 6 0x22cc47f9111133e391c42789b3008a00fc4a98303042a24ac3a487090eca4f1c239911291b70f647e1852121521e2446d89dc909f27e445289ef19f632d44ca8945006a0e2401982971a860fa45f780810cce0cbc8c488b30a3b08447ad895288b70abc17a41bb80424bd40578ac70032005c00a81bb0cc645520ddc02125ea02bc563858b07b23f0c1278019002e00544ca8945006a424c6e48a3903762794723899f122632041c4803307ae34a441d80d913de27e463d8cfb12a2254c7e688a50b6e58fc14b863f08ba07d428e8db08377006400a80170376267c180802125ea02bc56383d91f860e0c51c858b049e26544a28035107627bc4f68c7b196a25444a98bf90b6e5784320863f1e1e117479084ef0a3a37bc0fd86e30dd63cbcaf889dd051a1e8c91e41bb87b23f0c1c18a3900424bd40578ac70b16006400b8015128a00d41d2884f00660c141818d291076032c4f789f718f632d44a88cf30b6e2944320863f1356062422d847f1f22224c44488e7119e22a40b380db008e077c0dd8140909f00645228a971f9e0f647e183831472008497a80af158e162c00b80151a5220ec06589ef13da31ec65a88d10b6e29444d5847f278e31c44f183f9274e461c6d0884e98e3162c8834a5180322a5c7e7822b22ce576c1a54a4587b23f0c2908d43215128e600b8019002a28e429089e2909f213c4f44a3980424bd40578ac70b160f647e18019002e00544ca8945006a51bc4f78c7b196a25448a885b718a2562c66288451092391c150852b115e22cc45e896d2276116c2a58f9109f21d644a9424f80424bd40578ac707b23f0c00c8017002a26544a28035081a1484854946f13de31ec65a8951049e279c2c5866322be31446a1958b108a16dc1ea83eb1f9e391c2958ce7115e105c20c815f1176420c2a592b2849f008497a824f133b27a48498c9e8a43008443b92f4849f006400b8015049e29444f1424f80424bd40578ac70b2210341ec8fc30032005c00a803521263724a3789ef196a33ec127899f2bc60f6c88883751902244c1bc83952c7e00cc8c3829f12a6425c78788871bdd093e1ec8fc328de27bc65a802125ea02bc2068e47082e1064290899d10fa093a4cec019002e00547e78a971a0e060c03483f71d5114861ec8fc300424bd4723838328de27b446889ef12a233ec65a80af158e164400b8019002a01144ca8945006a37245228def189a22ec4cd8fcf133a0f541f583ed19ce22bc0af86670c861484422499d802a005c00c83d91f86008497a80af158e51bc4f78cb519f6266c7e78995128a212476b86690cce1dfc4578799199a57c24cdc995128a349c01983e917de19a4333832f053e22ba010c019002e00548498dc9234a0082431c99d0a5a22bc337829f1c5d17762c886991e46177422f84f88043005c00c801518e2218c51c802090c7006400b8015006a25144ca83d91f86218c6128cf1215235c442c899b1226110a6b8c3891fb5266e1ec8fc319e242a46388d711bde1f7c43189ed18da330c43089f9114a2fe44f7893d196a006400b8015132a251401a94e5232e0e0c4cd899f06020f6c950913d089e0ec44629505125d266e1ec8fc310c6309400c8017002a26544a2803519e242a4a72919707063f6c7e7808118e235c46f787df13da31b43e294c313ba560c8219177133655e4035934caa0b23445fc8c17020e20c418283031ee6178a821ccf12152218c4f68c6d10c21a5466189ef196a31ec00b8019002a01144ca8945006a424c4f4884f0bfe5bcc9e386030b46279c56391c922be1a7c1509042a9cb33c48548863184a006400b8015132a251401a90931b920dd41bc838f1fb63f3aa61c86313da31b4a618a411ae237baa61c019002e00548498dc9234b103420a841b133e46944f2547383c20afa678d0930032005c6e4801528e62794678840d082a267c8d2d1a506ed33c600b801500322204010886313da31b40228dc929861cdc6788deea98754a44315473a8e637bca6188810ec9530e1ec873f1f8551ce20d8d7190c627b46368017003200540228dc91ae21cd291fc2a304c131c61ec8fc318e251ba427c3d91f86005c00c8015008a00fc6e4860b188237bc864884e92570f647e18017003200540228dc90e7e1ccc6f7486387b251bc7e143d987b23f3c4418019002e005401f839d2da50f6643189e910f64bd400c8017002a265401f8945006a424c43f90a91256465c17c94ff07b2032c8c383a10c4e0562495c87b072e5412460c16303be104c34d81052f0a230245cc2fb0b22059408080cd212e22e44954f4395361a647a14f078b221a6470b48638c1a005c00c8015008a424c2ff86b30032005400b8f0725ea220c0108a39008a424c2ff8695247e2794a39840d2986218a91fc017002a0064441802125ea28e402290930bfe1a5491f94c38032005400b8f070b462b1c2c394e513ce220ca17887f2152530c3318e1eaa0f0be41ec54e58c0e5392a82c019002e0054b5e83152dd953fe20d837b05f233daa72c59b1e0d528e6de894b08a5526634c8dc0a92b03b40f48154a8ff1a1c2e7546f8032005c00a883b179a51ae1c4946992262792a26c6170d0e3ec246dc019002e00543a288db0ec95116034827b24ad044e2c98112a87f174429d8e5aa87703f434a912a99db182c676540b8c36)) (q (ReplayFast.packedGroup 6 0xf7c17d832106f20e5c1988f8d019635649208e5aabc72d1c2cd884b16fa289410f8aff2d6a1c3c3888bb50efe17041ef95e3132e28145988dbd1ae9578e4238bb4abc30a0c3869579220646c2ad6c1a129a127961908379172e28941cb8aff2b5a34cc41b831d010a18644f255ad966220d42cd884b16fa0a0c10f81072d6a1c3c1068bb50efe08c41f495ad0531577e00f801b2cca1c3a3f3c7e50fce0052aedd17d066600c419b82ff07ce438aae9d549106d571e0e681cb06ed56f637186e9047100864a58a052416314401050b787021e3c5098a11136a36f44728cb5182e019462884cd002620bc181830521c642dc38455b595f22cac5bb95a3820e3132427c08d109d562e5858b1916022c2458386990cc62ada545ca8b1c6a2c8a23cc88b08f2301aac0c30f07a147ce8f9885eaaf31ddc2b1877a9de71fcc779555b8b4a168caacc7770efa14d4288555587960f44a8b81d11bf2005436287f7107a17fc2af877ca02b405449655498b4e16940424e2f87d238ba26ac42d09a954d62628dff254d54c63448b6caa5f20f4356552996aa2d3c39c8b50aa473714025551787a20f2c0e88442aa231f3c89155058636384441b54e5886a10cc00a46c78d8e0052a6ac67f00fd3eb630c92d70b9e3eb4a61c0e7010952be17c96eea8df3abc859546b9c6247228b5c4910e2111f62c591510b6e11f406a80cf22d5323e2d48c8ea8d30a0cada544f8fbe109442f4f518dda3d42a19d2db0116571a93ec5a10b3e49f4042523f843648fca27542f896e4f1e24484e49e272ec4a578bb284930924789536d89864d362fc86b1264317f49e085f8a5af490496b52ed83961b82950c5cf24d6499a91ec70f0e1a08b424c806ea34b03c48cbc6890b9d461e57f87c915ed45fe6ff91e2a20f20d48bf50c3aab62eba854c84517693c2e11f820c9dd71fcc72cc7f5002937ce3318b6e99bb1cbc8948804924b16ac2d48084904f076472c44c18f922eaa142c591124909565bf80878e8a2e12042c085010d02264688c6d22ee2a2c2f140878112021c00a4045908a1a64a9a40438fc62ecc02180450f3e1604415404597662204021802d16620e0c5da8e2b211e08fc413877f04aa37cc0224255976a53544258b8b16da04863319068808b00b45988881176a0e0c8478231008638ac11f88270efe20a45a387a11da21f8c3968285002a110ca4084c1008a05cc18e812104a90a168548284905356dc8dd42859052079411f877d050a05bc12a482982e2196a413c7e310561b64368857b002a4db4a6a8f7c84ab20ec4f78cb5176a2e2c76b8bef108a0f5458c8663035e03c45b64121976a069c0ce83cd155e2d1a021c8811052209c17882f30fc63bac0378043002a140478540438fc61cbc17987e31dd64d345c5806f05e20b9c0168b3107062ed4118823f04aa33743ba8b470a6214140218179063a1cb4021808d107627bc63d90c325da414409085fb0192180c0659106a18712945be84c70b2213b431290c31b4d441e8a88b6c9dd70bcc0168b3107062ed43f1806b1dd6461c3bb87750506441c7b4518785ce00b45988b4719ba4556118908e9dd70bc400a8eeb00d64db289dcb6d2227198c6a14cdd9e3a33748dd5107a46a5354854d2312469424e703908ea0872da43318b869f9f1fb43f580149f9b41443004fc38d322e227cbc6030bf13e4659e8b271aea2bd27a4cbb11bae2eca787c6c50d8e12f42d680149d53317c5514e47966e0c045904dbf9b7e45da6f7c3911e91372630b8fb09a571f1477747ad8f5a3332678c0ef1903186ca3f4c718b16470a626d177189e2a6a492c699124a45da613c1e70dc1045e25a8116952f222c7cb84590b75294621b84392e520052522c39b009208aca0e91ab218e1c44189848b285d28e6674922d048a2f4461381d506e6130c99049e9815e27a43bb8775247201b491a49e9815e1e943d3923524721df24f3d2752865279641a84912631278e01c803b053229d24eec85d059a21824d5c6b5024d267e59891231641267672e95cf192a0cba4cdc397165126564078454928b10e400a491396e234ac59d48db8a7a172a427c08f08851d9623f8aea8b8b0e4c1a3452196be2d9c58f83630f9e3d0a127c5cb0b9e14f440041bb8b8a20da01fcdd108da1cca01ac747164900ce335878b108900862668c068033040c1ae4015802e006400a80451b921ccc6f7803f049e1d9401092f50032005c00a803307b23f0c41d89f9114a27bc67d8297127a0c840578ac7006a06ec2c885211c8e267cb1f83d71b6a254c19880a9110d06ee00b8019002a06ec4f38021133a4bd2290c9ed17f200fc1279185046a23444f78cfb196a008497a8019002e00543b280af158e265401a9157189a22ec4cd9154807f372400b8019002a01143998def07b23f0ca3789f9114a27b45fc8913232e1484af88fcf04561d9400b8019002a06ec4f3824f00424bd44ca803f128a424c6e4826304c20e6c173918708a6077c64f89e9020e541411a835c8ecb0f647e18019002e00541c1946a8a43093c01092f5015e2b1c1ec8fc30032005c00a8521215251bc42788db0eca0e0ca3448db9e1e1b8c6f7476580424bd40578ac72126005c00c80150376279c29090a907b23f0ca3789ef196a236c64f89e90b22251476b83eb049e02044ca88450cce) (ReplayFast.packedGroup 6 0x60430c828a8c9f3f3c39a422f872e08ba24fc41b16310c4e2bb84ea8517060463c8a25273a59b433990da830343c40c04253a00e31a2117d0991a320aac117418191060c4c057864f10fe094c0c084cb0516188c38d428ba70e0a2c51a849f1a3528d6b8c8b4527fe2decb448b2e893f473c24f80d7070e4592145caf914e62bf20c0c87f270e0c4c057864f0516127c64c8d1b030229cc57c4181946a035c0c08b409a372db459a8c5d23e932665cb83bb23ea2cea539caff230e47d45744a3581ae1d1c1c391a0893f3e7c58c91f516050a2e5ca94df1759094e12985ab00fe18343548bd70c9235fa129c0af0c9e01fc68d801f2652127c39684b7255a1cbc1188313239e21fc1298ba715fa2eb4597942b162e1f24b7d4253815e193c68d801f00fe127c98393290e5a12dc956887f270e0c4c1298f8d23e64c5a129c31310fe4e1c3dc807f1a36460c0579307003e4ca424f872f0c9e1cb425b92ad048653ec145825300963e7c64c826705ce3e345f78a73146a1a0a64ccf9f239e083c5f4cbef07d229cc6f04253815e193c43f825104a610147c682b7280219640af8c992a8247cc9928f9e893f02bc03f8d1b260e007c994864f062621fc9c387c5093e4d9425b92ad1f1a573c5098a111b7a32d4a068a6917de487a24fc07f230616a4057864f29f620140468be9137e39bc24f8658a65301fc057864f2a5633a4046808b10094c1e00f9307266a4d9439982452651346e03f887f270e0c4c057808518ce08fc397880505ae531c045807f010a08fc68d860d18822f5c0258127072e099268dc07f010a08fc39787c518ce02bc3278d1b0252188c740871b1f1a217c5098a111b7a32d4a069111262f550459b431386260e7403f8c7911061b3c31186d50c1a012c98d933f010a19548c1c0af0a064c5a189c39d18f202bc327887f0b560c4c3679182aaab188c0254035806a2c72a2ecb4116ee2be459593712d114fa697e8260a62f4c5cb2c8c2ca66b130c39653178ac62014b25808b2a654b560d482b10686100a861c3d12b660a1a4ced0ef05e917c67788b5a8b4f55245ea85e9107d0bd630682f50be21ad4441887f22fe20fc2cd85a52a924cd41cb887b262e51042ba91fb0b365a6c2d185870b4d0bd643d962705ea18342cd85a30b4a55242c3888310fe20fc99a952f2d3647ec2ba94410b4f267420d85a714df552441a954310be0a0c3e2955b109e34124ced69b0aea47ec06b94411f1a169caa883e92c464fa22d3c0d7142630ec72483e924762e2217ad6270c1a21ec2cd85a30b4e552441a85872c2a220c43f883f06f259bc11f872f2a5e1f1417a94c7100a3e04124820f14de0f2c4ce42f5aa92589c306883f047e1cbc3e2859b10f654bc41a804b247e59bc1bc887f1106169cb0a85a30b0e555c17a8261041e080c5379555133b4a144ce8afd162e2d14b408b2e94df3bdc96a951a933b473c4ce962528ba198ca568a6f13fe31b4861545d948e2a24562968f1615267658383e9133929bea5696d9140a27fcb128e4918da34d4537945cac2b0234b0a562b906a5532b13c60d132d58965788ae515d2198c01756238cc6291c5448ac516162e2cb508b38ac3b5ac45398b00a28b0fa48a256198fee1fe400a561782de0f4a9bcd379098a3622b0ac4c5024e17fa74bc5a5003e00746e28611096a0e5c2fc85fd03ae3a5aa91d0ef2dae0e74a91561196c6020c5b254fd847e3102994d329100a02344f95329a65253f2945c4f325153fe62fc85fd1ff2075c92385d0ac132c2c2c58b06ac07105459c55f3a2ee2c22af8c0c901093e1e58d8f8716693e8e7d18b0c8417068c89983cd04160a1a08fcb4705f62c62020c11f008127864f08b6cabc72dcc34c8b80a10b42145bf50078c2212f48038569264156ee65a8951109219041ea815f079d1d963b28aecaa9f1a64780549b96aa2d4ca4d914aaa630e6caa753ef809643de1ce822b199a099c157822b21ed4eee2619336a6ab007cadd4a17942e18fa98cc48f00dd48be1158ccd1916214caa74f999c222a4a7c5c311062602127a3c0eb07220d1a072c0e5010923c63db8ea2918f13649aa46b98d6e1ae2437c0fd1e85212e311887b0c1a2d245b68f0716b9138e863883f0e22138c02546b98d72005218ec31d0109165e2b281d700290a2601682451f323e2caf18379072e0a247c5837701fa2ecc399872f094a3f3c09281cf03ae2df46d385870b22165a293d78711e10a267cc8f8b2a62578c1cb8bb3072a0de45cb8b19005a2ea43728245081a0d9c399872f225238aca6787c51cf221bc0e88b4705f60f5c9dd884b245e149c6a783312b82083c0658b6d27de03241068289247e012c27084dd2631149e2528ba90dca2b845528a631252248c4e48c5b07620ebc137826b04da149c2cbd70d1715149e7a385970c7218f44638f2f0a4e1d82917c3d705f6103447788ed127e248c1d78d4f066209a4107922e90970f5c17d858711de23b449f8923075e353cae08269041e2db4106884aa7770bec1bc97732775579e3a48b5aabc70914aa355319f323e2c984c245071e40cc9714f99972e091439984b716b6220c7cc4973872a4c22073d5e30b5e25cc386870f09321244114821f00de021407395310b9d25ce5a386f50ea21dfc4b987a7176a2acc5028dbd124e2ed45128cd3168e))) (q (q (ReplayFast.packedGroup 6 0x35caf74ca183ba1b825eccbb52cf6377c42f4a6f8aee12e427249e7844a55224e6d64f1761262e93e8dc892b303b43448ca08a4301245ec44e38d36042c7bd40c9802e435c3d1879d0efe138c05b80c910f6148458b8b9f17122dac5bd8bb52cf61a648918a1311ca53a45ac8623132e377c597912b225e03f40f48ea48a4343c42908623132e469cac5895913162e2c5988b7d15fe0be421d498b93ce1f3c5f78a0513fe3924636885f08364e44590495996da4aa458f45218a42265c4ac8b6716c6212c5af495992b2262c9188aff15d62bd47838af09317256474589cd0cc6262c4228b19140a392412d49cd96160fa45f78387139a28124c5c6630d3251ac70f80d71f4221724accb0916de499457745219d1614844ac91a72b16279c7fe87cf15de2c8420d83e9130330ec42f452196da2d8c2908b5c92b33a2c5d08b8b16fa198c58c8b3116b62bfc12d84ab1315032687780b709c6005c86b87a30f3a1dfc37a887b0c1a43cc4cb83790d5a032441a954903da087c4c089591fbe0a0c8cf8c0514dd3f7e4ac91cf1f1a52ac4238be9140a27fc50589271b7a31b4452829713c6113c226821711fa46524c0cb17173e2cbcb3d8afd1bbe0be4902885f046230ec10683d705062d12064c87b0c1a265c05b87a30f3a43cc35690ef09c6032474b8c8f1f1a26045a29551162e2cbcb3f8afc9303138c306899721de032474b8c8f239e02dc43d879d21e61ab41bc80170efe260401489591f1a52ac74f88470d2a28145058cb50bf6249c6de88a5194603f47c396d513c655d4b5949818efe1e7400b84e3016e21ec306899721e61ab44ac90ef1301032630680b710f61e8c3ce90f30d5a0de44cb801721de138c3d2877f01921c441078fdf12b226064c088369fbf2c5c5978b6b1bbe5bc44d5c2f91fbd26064cb82f717d125668fe91d48b835bc45b540c98c1a126c00e846523de26ac2fe40b789c6435c98b80c921de181c05b899720961a246a99048819328942e0931709c6005c3d390d70f461e743bf86890c323a3c2e7824f132e21ec06581a928d258744c091cf0192459469d89590b222c222e0c87b0b42167c042821f0e22170441f8997144a166c2c3931709c6005c3d1879d0efe1bd44c08959163227964f280c892b33ff45848b2116ee106c4ac4ffd9ffa1a645458b0a9ffb551450988e51ff94c5e93e9588a60f217478093d6a50b069c0ce9468a4cb035ca355231a1e22be2897ce8b17122cbca068afd225e2dea8eacb0b1f424754583495997de38d41f489ff01fa3a7c636869510be30f44ac4ddf9bbe2ed28fec49f1601469e52b8a9915aa2eb45d790f116262be459592652db62d9a8cfc40d2b5a4a128c1c16f29a134ee5858acf167104ae69d812a9ffb51e4a3a85e11a5e041c5754e8f8d123eb272ec225041929fe53f8de30109387618795f49a231a648cf4a7b907a1b824f3cb9f164e2d8c9a295e3156d1b4e3698bae89c757d4186839d045601542714981975a2ed45bd8b9f17123c1c5ac49598f9e578a369d5b51709194e7fe8ff5010916aeaab91828b5344a4a19427f94f6205c042424987062caa0bac17501090826a558ed6825b087ca2b40178f461e7405780171109039e2ce850f0922279a062c589130220ea00bc7a72802031486b87a3002e16ac0ba86571c3a20dc05d86d3080a06ba00bc7a72802005c04285a9176e143ca7d8fad00fe3e04a8c4017818a02bc86b87a501ce005c1888225234e0e7c1c9843d025a01fc078939c825b0894188883704923a3c2ce827f2cc204ac8c181e503b5039e3d39401018a435c3d2880102e24e7403f8209106e194c09687f3255644a200bc7a72802435c073859d0b4601fc13f86590a1a1db46dc872f0e5a34443118201002e1c440f2937a84ff1abc355864d025b0f6407bc27f2a31039e3d3940121ae196c32b948124621db434a86a9002a3fd4688807f2ba24e7406587a72802520406280af0f461e743bf80f7200a59b430c93b10e5a032407391fd162d039ea2d8e5d1f1a587450991651b7a5032064c0e716310316062930727b50316062869512b2435c0bb80af0f4e1aa4a0086af0d56005414093650c9a143c3b6831d1a0a13549a88cab262e2ecc5be93b52792021406480fd025a41d49cd8b6ca62f031435786ab21ae05dc3d39401002a4d94287831d05021db46828cab26a2135432686a912b21e8c34a9317162e2ec49d194df01924f2404254df96f603f4096907516d64e6e30d9058a6cb4ca49cd865aa65353449798c30a62f1dfc2878771063a0f4c1e8840d07aa3a7a983d0d702ee1e9c2ce9275243b196c2878c8f863a20da062d0d702ee02bc3d1879d0f4e5484062888492b3435c0bb87a70f4a46b490e94690ee2256432e8c8f0b5602124acd0d702ee1e948d69469061e56cc76a89590029487690e9586a43f162452e51f38cd60fa44fc88a513de33ec612957f1176027c479886303c525962c48964863b0c6c18e4df587aa37d28d0c48b2a29460e00a87f31a1536963058da4a1332ebc0578b84a00f03bc9f84f89a05a29dc89687749cdf56ec5084399873246126f0c87b175d01e603b80790fc135fe7ed83e91dc134ae43f8bac9a3f349ca7f865f1f75346e25e8d2b18d10db6a6791291bfe0db47c44c9983b2533a539c20f213128d620d8d1e8517) (ReplayFast.packedGroup 6 0x3f3c178858310555326122927b06323a1495a81d5002a3f3c16a96eb0b5a137c415462b89a218ac41d8e57023222341c495189caf0e349f9462b907227b4636885f10ba103434a9085284e0c540be90bf1a0e31d4a008e812992395c08c81cb0a5e18ac370563fabca5c3ab1ac6bf0d760052b18cb8d0f122e62b16c8411e2e2b245258a8d269e0e62055c66301551d563aa863eac4b586cb11c883151d35ce1818d72ac2b57bc2fe55d9872a5762afad5ef0bfa17e408d917eabdf2f54aa453eb898613149f555d9823a2f4495a84c301d15746ae88b8f0f323022ae8c78d0f125bda65dc6a3197556d65ba878916e156b65b2878916c12d3e5a98789169d5486b0d8883270d5466b718b0ca7e72bdc3c48af2a73f4e7c0e7801aa73f524c0e7801ca327180c26285f8a21714ec24e50b78042350c5a14bd38c1e2f4a809c37f05f244f2752c41b1ae1024e34f80928dff0fa48af45a98dfe442a010c0211636132c2d44a738b7a37f47174a03872e28e230ac40d245916a60108b1b1106280c8f2804b072e09142d48ce8829b005c329814d0e1d13f6aa68bb723ca0c5c186804b045d008643f8615168a0084752887b21e6280c5a3834f1f1a2ba427e8b3514e6404c70f95cf0f8a4e7c397501389fa2cd451b8ab514f220c4b47839d16053a965748883168213f459a8a731676464c7528b032a421d1c599402190f613f459a861515d22cdc9f9834f26d6220c43f8b4507022d045398a37156a29e45a38f8d004242dc70f8b3a8c2b18542238b028c2b546417c832111062d0427e8b3514e62ad453c95ad1676464ca55837b17e2404c0298a05196a576430a936b0df20cb230ac3a106f60be41a78a030c2a169c43d8b471f1a328aad6c2f9064213f459a8a7329560dec4248053140a083c724871108e6439430a8d9b166d3d7693e923689fb289457493b7160629cc51b8ab514f221fc5a2861910f6265c5a38b1b2a0e13f471e8f5d166d562634a8e04ab0f083c677556b8e1e48f411682251d1d52de0ea812894e729cc59a8619132e52daaa0d1c7263552de5398b350cbe28dc55a8a79163621fc43d8b45168e3e34a5b8b0329fe0dec0658fdb209236f46ab8a2527e552de53993b7166952d65498084a76f186463c4eff8c42028a5dbc3192a9929ce539927f176d008658d8a03146e2ad453c8e7b286e573c88d8be10f8a3bfc0104bb7940629cc441865f18f20e7431386cf10fe012c9f78b45267e198c59c828b124a2edc972cf8b106d371e08080cf179f16ec6e3813e94e72c0c5018a37156a29e45398b370c1a21ec43f91d5168e2d143318b3917ae03f45e78b1b1f1a0dec9db8fda979f280c074954c94e752d43138bcf2a322ba4581838700962ccc2c485af140628dc55a8a790cc619b43358b39015e2d1caa0931314e628145098fdb17de39ec972957d116e22bc3508a5d1c2a273c42e897f227e332423f879aa5cb2fbc3bf828d206a2cfc972865294e72c0c501892714e638baa5acbcf0b12175c5818a03146e2ad453c887f168a198c336866b167202bc5a394b523ca2c6c7c691cf2b0e0dec7ed8d7f046207bc4938dbd11ca1cbc6e891570f8a115cbae885f1e820a5aa5ac87f168a16bc4cb9540979f188c43f8b45132e2f3a09cc6a10271304625e85a30d5217e25e7c663167202bc5a38b03146e2ad453c8b1b1f1a473c1bd83991afe5a3c118820f15d20e845e74a0394062cd403f8b392b1252d43118c79296a21ec5a38b3d2ad643c45748a0300fe2ce459a8b0318222cdc6e28397296d304669b8c112a2156263319518a96b2cf45998883296952de4418b4115d22cf4581887f10f652dca558b44ab0f2d1c58d8a37156a29e47c683989407280cab5c8831681280e501839d160621fc5a294ab15560e845748b3d10f652de58d8b471f1a1f3c4c04a039106280ca5b5569ab1e1c3aaadc24506320ddaaa8c553058222eaaa2cf8b069554aeaa48adb26a2090482855218c2231e2a8cc87f168954561148e7287730ee41128182a9f71ad408d8ceca9bf19b4a3cc0d51a5151d641d89ef196a19acab58964a8b7314401988af2afa44fc42f4e7b883e39eaa1bc7d32ad902ae63d80ab22a14f5e17f80d106654f264858238a7372fecadf5391a1ae48f29bdc605246d4db6020816d2be14d9630d85cf238e038a9a8c60f1ea9303e2c58c0ea68b060c41b4ce59eee339281dc34f20750e661bd839897d30c845f4534385f255a24d3c027134d4c6e07488369f9b55247e64fad83063eb267fc37b19fd46ee1a791baa293074c8a44e8f83063a3a717c3871c5d1f5e37587d68e3702bc38d53138b464d0a954c5a3263549c616b9730a4ab169492a4cc1862e3302788c1791e214996b8386bca40b5524a1b4e5d862239727a3c30d1e8d47562d2936ca33f02bc93844d5862a13526f7c30d1bdd16863f8877486334c4c07441838b3e0c62074c31703050216074808482e705cc042416d82da02120bcc1790109048e091808481bf037c04240e381c60212070c0e1010905fe0bf8084817702ec04240c7818e0212060c0c1010902f605e80848633168404240b9817202120c1c3190109030e0618084814b0294042401d803a060a00dc01b0305049e00d81268253006c0944ffda94a0f6c59c8663166938c6718915e9fbf21f45e44ea58702)) (q (ReplayFast.packedGroup 6 0x2ddc99a859b25c90cee3ca8859101e3e7c30c8cb129b22caca0d883f06f248c43e28107067659942c8869922ee284c6de88e506ba31cc2f3433b90b2186441f880f1f3e4e7419d88a1273a52f4b36480f8c321e54918838707d22e8c3ed885915aa295c54c941b0e2e20fc1cb8b2b29b2541ca7f8fdb07322ddc06989270f6608e42cd956518c229323cac7950f9221fc5d38ad114a62a54a0d88590f8a111c39791e51f3e08c459494e107311e563e4887f174e21644078c5d0f2a31e4311860d27de0eec145953f0cc65992567ce7b189e367a3cac80f18ba1f2442c918710fe2e9c3e887d31f3e38ec3318b8327b60084ace82fb01ae0e1c6928acf19f625243ca4e3b90b23e7c4078c5d10b2461c3e4887f1c762e9a407c7c910b2461c43f8ba715a2294c54a8619107e0de440793b71f3e540c50588a51336106ca7f8e3f217304cc980480f8c3220fc1ce865f0f92186441f837910b2461c43f8ba70fa21f4c7cf96811416229440796650cce26543348c092416106c4cd4995883e077c980480facda436c9ce4795901e1e4c3ca89952172077c60456818f9221fc5d3880d17dd59ee2528ec0acd303f42068c4caccb2e143e48b829b6736cc60b56639aba2bfaa85d6652a16506cb31550b90f6542ab32d41b1bc1598e43d8ba0acc359ec5cf45a58c1a16948f785fd0d6a598a2e2c0cb07aa1712b2fc7e30eed596607295f0aca720e439d8043174158fe047823b271558c63e48e36a06f0fbc81b90b4ac5b20d42e55087812622ec89f9086a6233f8c8594f4f8c0e3d3c303859b0bf64c4424886cd0b9e02ec41b53118b36181c98885fa9e9f166c7a785d11506028ca314f4f8922166c7a75625832a08b466585d1068e0d262488f8a832b0d240ca834c800f037400396a68d371a5c34d88beac3721648bb86991f1a41c4a7748a191424f6a2e2c30d0b8906560ca8f8a8d2339d41ff86911cea322c116961b06963e2cb11c4910e25586e73a822d0d22322c2e48712aba30c3c1dc8836ab6b4f6c010523f8cc6391282dc2230096049c0468c850e1e0abc95d823f247d3d3e0608836863f08a413040f38b3643bc306959901e61b343428689187a4a9c840905b0ba103ceacc887f0b3643bc025860d10f6468c82480cb1fc60c7c232849d00d601b40798ef715ae518c61e904b23661a5497089972aae090cb0e938704c243844f583cf0042473cada94ef142628444938cb522223d3c58b55b5976a2b3c58c431fa1de41242cd860d23de17f435a9247063e20faad6d2472cc612742e855998c1a31e2a95ccc12a55559617c841b201e2fbaa04d1d528214fce0d483cea78f19a44595367818e20da78bc2e32811345e9d887109913345c2c24c7596a63af45aa447d8cc611f25a7caf101ae2d7a547c26907a129962a485e6827b210409e962493bf164434d81050bc104f65478841027a21f477e413d827a0e3478b93f2827b29949e389ed18da30544fa89bd13de271409e8e551912594c39d8b8f15924d9c3c68a411d36386420f89df115e5744853890d0a96559467549dfab322d3c5478a650e762e3c9e389ed18da27bc65a8e9b0b061a5442083ed18a22124ad6865f0cd2185c370924d0b3a31d44ef9566aa334404b2c4f17ab322d3c547884106f20e0c78b53c79b024fccacc8b4f151e210441d8bcd06f23c5e1c48f172a324d3e0248bbf0b06189477484ed08ca038408a8158a43712d49e34fbd8d62486a7c9c6b51f25277eacc8b4f151e160c5c785af009213b424484932b6a4e5c4ef83952c3603b4071806f047a0bcc7de49dfa72e54645c7878d027a4d9c5648a8d14ca3954644965310823c5c9a7962d205602844a6823313bd586e5479599169e3ba4024858310b2299409e8ee303ba07a46bd806f269e510c9c78567101156d6077839b2d724b2aa46c41f29195666268813d1082588cb1f961aa1a70e448694fef9fde2122363c0e302b11b1636286c69d9319a47644a65ac6204f64209625108204f4acc8efc827b210409e8f1707064d3c5328081179925361f6885f014228640c9894c94cb04f44208f1714ca56d2b2cc2ed08a556d609e934f2ca6330cada807100e65742adac13d269e210478b8383179a56d44fc88a523ad56d6b298c89180e23d4420813d1e2e24b434a934f10be0e0c5e689ed13f22fe4452965900ee1f6c16582c1171e366422980fd03c6041cada8ced0e922d3ab2cc841027a3c5c5e689ed17f224b49a78cc307061c5c64496532ba2070c89e8d99060622bc4818238aca71e5c3c58b8eac9715942af8654827b04f4674559990fa2a3a72bc6b10d6a005264dcd89266a048cb29462b848a1cd209ecc9b027a56d426180e90c55326e5478fcf027a56d435a88412c46586c0928c9b0c0217fc926859b2a92183cad68e811cae20ec331842f2b3227ba315c841151e1fa477e96232c363f3c09e95b5024a1f14395837306ee0de4b25413d951e220c4208a8f0fd23bf42eb8fcf0fda1fac3e2813d2c361d2431556538e6a09347e6564f885e3c42b26c83b18de448a09ec13d169d592e2068c96ac8b3f3c396413d827a399cada413d951e33a43f488411dfa1f143bf9645036253241cb961b071e54641ca93f306f220ec6a189ed13ee14b46368cf310be2174206841d0d42556cae880fd02795916122927b002a) (q (ReplayFast.packedGroup 6 0x1864759c83f0b9e0de47595211996a349c49e841519b606345f7852d05f6254c31a866ea397220c65a8d27127a105466d818d17de14b4aa582fb1faa379c67d83df2396009c05488b7116622bc4808915119a22f4972923117e2542c727838701ba48442d9816900ee07fc4a9550b83e2085a918cb671a4a48c2972ccb517de349c296893d082a336c0c682fb1faa379c1ef8cfb2a96472c01388b3119a22dc48088af0152032c32f85af1cb603741c38c3f03e2085c83b878f15325c2c5bb51cb86620cd41c3802903e248c445b8bf125c9379ea858ad91bce21ec5704de79bce2af4a858ad90132025c67d8cb507be0bec20a8d2708a2197c4a38c6d2a7e032c1988cff070e2ac48e58aa8aa7f396c5609177273a2b12a85c051009a01cc03a804f00e2542cb7b8cfb196a2acc3818d4eaa1732d4559877f07123d9667d8f4b187d379e65a8de719f63d9456c950b01ae54de8788aa8aa170f7c17d833106f2542c02a8aa8aa170f7c8514f658cc62b1467d83df05f6308c5548f650b1216cc5608331213e0dfc5584f6585f60f7c3318cb515661dfc67d8c7b12a6542c0688335041e1bf45648f650e29542e17d8953196a2acc0398071009a24f4a8588e7122205a40ff9438aa170bec4a9804f19f623fc6a790778dfa41daa6ac673015e1c6c5b68883175e340c5cb865f0cee188c3069675176941a61ca88229d230e4407a4df796b61d2c5d74d03815e340c32f8e91176619dc8348b191bee2ed2a60c65f1a853a4605794011d2208a43ca94bf802e1c3aa4fcc3510361c44232872ca0d3340c32f80af280219dc33c822d176a1c3c3bf80170f761e548348bb2a923008c00a4d03815e340c58c949f002e52445d987950f76535440d8ce906f62cc2a4fc70f04525002a48c0af290e340e1bc94910456340c1a65491815e52445d986d518f152460d59491045a01bc29f93d0a9230de40578d03068a0c34a2ec38316614fa60788c8aa7131ba49b0c30711d94b9648082169faf52fca5383709a3b19cc0be86af1a39313e00f8e288da71b4ca6c8b2b27b600846279187060224c46de8fd71426527a95cc41b22ed4a8642e8d1110bd3d0e57e8ddf165e2dec42f810714263d0c6de8b891aea56d2948c1e107da3fba842d0850e72578a4b4c9692391461e57c8b2b1aea2dda688cd1123891b4ea6c86d2a29f2e0c3318b6486830d0407290d70e1d436e2be849509d93b7676e8b5ca1b35ad43d1958f0e1a440c24a848b011e296471442538b36094a111c22300dd43462cf85cf0b9603b45fb9290a15303bcb12509b87be450a2e2d15f0b8a4542832c59b0c0e4a9c2fe81d72b5940364418bae9e9f2c645cb89e5107d3bc62488c8e9c632db49ed80d71c622e2a75dc30f14fe0a0c60594689c531ddc3bd85630a21375e3318d698d32375a6b1c3cb25725d34a8b4cef879610bc2168014991b023c04586c89827106c64694d28f2b21fc6098b190f2a28145da8ebb16fa33bc5b68d631de20fa4a97883f0c4e530457f4d6396b633bc3ca8a0518262c645da83e91b6e38a2677cebb16fa304c58c8bb517522ebc3c18795140a249c30c8d6316b60fa44cb8b3105f235a41bd8a6b041e032c9ce8cef1f6e1b945cb4d639d762ebc3ca8a050e8218646098bb511ca36f4493899716320fa45988d6905f22df45318aa5107e0de48728aff1ab2425c083835b082e426c0f78d629d77304c3ca8a05124e3aec80680f321de012c8328f4f047e087c9f48cdca0cb304c75d8795140a249c9b0900d975e2c645da969f15fe18341f48387132e2cc487c8d690196083c72d8cef0d9a2e5c70290d89d772ed46098795140a3aec5c58b6d1632392487890d115fd3aee5b68b19124e4f6c010811f07be43c4ae04c13982634ae63c86230c4e4fba609cb97175e49fc806479590fe2ea45d78bb50f2a534c58c47958f2a4edc5b64105820a04045f247959d762ea45d78783108216bc60943698f2a34ac43d8ba920ca21043c1918716da0da4609d0db21510da650288e510f61e548c383691f1e1f14695950b17521f343e59065229e304c58c8b7d0e5a12942239662a30f1e5443d87c51a56542c1b48ba90f9a1f2c832914f18264edc58c4c1390f62df43c18ae114c62a94a6983e905f20dec5028a6b1b7a032c8ab8be118264e747db86f10de61cbc44582312a6d304e5318aa51f1e2db460988eea29f21ec3ca8b31101e542a86dd4910cc64e22832c79510f63aee43f8bb49c7f255c24246ad8d5a1cba71dca5125c531ae635900a8d5b187491b84970306080438845c996962dec5ae8e4516e10da6879887b0742542c3e293350f2a1834356859b18d203cc396872f2a6a322471d8c3d06d2172482492411c7e3d3c06092a12ad538fe82d85d08b930da4a3192470402072c38885c914f538ee12192c88d5b1e5430686ac9c3b083c8a74de19e1e3812695c7951bc132c62c590448f2b1e54695833b867631743ca923110b232c47cf80d715aa295c54c96a107d22d049ed8e312cc932c63ca8ba328361f144508cb10e5e08c470e923116560e0442c94d900425424180882907b636f48324cb18f2a48c44508b2b2b322ddc083833b18ba21641dd8841270e313c9ed966515363aec8e44c4f97461b94878945c9143506c407c7c519d10cee3ca941b10b21f144078f9f0676) (ReplayFast.packedGroup 6 0x1c65a8ab3053e0f7c424852d0052379c28e93c6800f33ec17d83df066a009c72783e31bce24f465a8ab3109214b40cb80070dea02b406e8899231623a446780e70716254c3ad83af076a06f40548c1f02d1039e6f383e3196a0f7c4248ab30a5a33ec17d8335004e001c37a819701ba462c056841304b624f45d981ff165a254c21180e683ff104c12d8bb3153a379c1f18cb507be2124559852d19f60bec19a8027000e1bd40cb80dd231622bc056877f0ff2393c1bc893d082a552c66d93c504de02a45ce8dcf1112532451c84571ba1039e3ad954a81bb33ec6a782fb127a32d47ea841304b610545d940ad800e33ec17d83df066a32d442481971566393c12d8de7127a0e942c385b3015a07fc146878d052a3f541da81bd0c6a05a447388cd01ba0e2c1be8ba516d22e1c59680e70ca507fe05685b3032e14b40138899119e41ea003ccfb05f60f7c19a8cb51092065c0138e4f000e16cc056907b196a0f7c4248ab30a5a104c6f3893d05f6232c46788bd113242b414a8fd5172e0ed4213863502d1001e67d82fb07be0cd465a8849032e2acc29680271c9e096c6f38953000e0e2c0668a9d172643f4aca400785f6254c65a8ab3027a1d4467d83df066a21240cb852d0ff2009c72783e30826096c6f3893d0642001c5c98a8d172e462ca0a82951faa00b41da8b8d01521bbc3768893112e23a4467891503fe307e8af80dc800f32d41ef8849032e2acc29680271bce24f417d90ad2156226445b88e9119e245400394770cc6307a3fcc3e319f6096c6a78baa87c7104c12d8de7127a33ec65a83df05f62acc4248ebd20721dfc296878f07c616bc3fc862d0cd234e47278335004e032c6038899116e233c48a8007071604d454e8bb317260d5497a8b5716f2164470a8fd3189934e63fc893d196a0f7c75e903910922acc2968de70cd200a445b89151c5a18d448082fb1ec91fe67f88cb504b62acc3bf878f07be21241f185af0a5a40e46f38cfb05f6296c5c9870f041e34e419a43e3996a379c12d907714b6104c5b483e3121a22f44c18bb30ff20f7c4248ab3127a33ec17d900d066a16cc0688c1f12a607fc1d850778ff23fc665a8ab30f1e40e41ef8ebd109224f47f8900d031a50e471681f100ce2442806c029196a2acc3c783df109214b481c8ebd1bce24f417d8899116e3df44748901122a254c10b8e2d016607c4a3e4c1f996a260c1ef8849156624f417d85b301a2254c0b481bd183d3fc665a83df0826210440588490cbe2acc296877f20723af46f3893d19f60bec19083a51c9e0cd41bc838b004e065c44c88b7116623a44678915000e16cc0688953183e10340ff8aa527aa2e2c9da916d01d23a148b88ba083ff109421381ff2ee9307eaa58cdb25ca07fa3fcccb507be096c4248ab30a5a40e475e8de7127a33ec17d862d22be19a48218a3f1502226445b88b3119e245428e8e4f066a0e2c003451d996a0f7c4248669156614b46f3893d05f6403460f44139bce24f467d8cb507be0bec057887d1566212429687f90712314c61f833107ba0a7c44c88b711d2240448a851d0c523af471680a9082605a431a8f65a0ee254a209c0770826274683c954a8c532e148af8b668a3b33ec17d8cb510fa1fe41c48c5307be21241ee8de7156614b461f829f00ba274445985af1f8a18a454c8ff10a3a1e6a314ccb507be212467d87f907120f746f382fb18a62acc2968c3f053e22dc48a893d1d7a18a4716c3df05f60ec4a1c82c520f118a665a8ab319f61fe41c48c3f053e0f7c42483dd05f6314c2968de70b5e3f1431a895307be33ec65a87f907122acc61f829f10920f7417d8c530a5a379c31447f98ff23d942068e2c9ecb32d443e825b15662eac3c78b930efe3d92716c25b0ff2103c5968cb507be21f442480af170e19a4559852d1bce296c5d59039116e245444c88cf29a6457c821865f127a33ec17d8379070e2bec0038e2d066a462460fcf7d12a51fe665a887d1082096c0578ab317561e3c5c98321074a4c7c3bf893d2a96336c134815f0eee1dec3fb87f92206005460f83872746435457d52f58cbe41248214ff19bce32d41ef8ab3109219a47f88a4ca5d3457c5405231996a2acc2d7878d07be35bc424852d1bce33ec17d8c53187e0f747e28a4d11fe3fc400282169fe314b46f3893d07be0bec7f8900d12a53fc6379878d1fe14626057825b231232d41ef8849156614b46f3893d19f60bec1c48d4f18a60f7414f8fc511661644542900ca3132e1c2c88b78a0db2d843318b7e97cb2a7452d8be4a03f490480f4ff1927a3d4c3ad8ff0a01b18d47ad81f128713fc679783b48a3b33ec1ef82fb0712353c8c4851c84b721ec12d4f7d853e18a6974907684b7096c8e58cb5172e2acc3c7900c8bdb17b48e58cb507be21ec5c5915f16d917b612d91cb19f632d41ef80af288e0a2c918871b16da18a484785ed047e2492314d06d172d17b6057828b2aae535414487e31ed22cc4b25864725ea2bfc7f88f7d0c52143c2f65231a396535467d83df05f648c2a23d1cb29aa33ec1ef82fb00fe48c62ce9230a0db511c5d7425b84b602bc8e5906d19f60f7c17d861916da189cae0553f9bfe326212dd1cb20da21ec63d8b8b0c3218343138b6d0cc6096a836ccfb196a20fc1bc8ab320da30faa85c20f1af14b9603b8168a463))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc03a809915b2050471c85f1158a01fc04a8ab9207e1c6c0b540958be22b1404c8ad9028201fcb368473273a032c30c83a105ae2b040388073009e01d402680511c72025404b809b0956135c4b588e119aa050a2f8c07100e6013c03a804d00a2050471c82d71582026456c887b15c217c43118ab91e0e1bf238dc0990f2917c604c8ad90be2265c55845f187420b5c560809915b221ec570851d820e106c62643a1813254dc56c42d781322b6428e809915b20b5c1ce8aad072e2ac417c83a115520de41f489cf129625244938cb5066234940658abd1bd2396a16bc09921e62b620b5d6f70e722b520a0c09915b20504556888315aa31e403a807300e20144026804f0c4e188c9f78ab90e8e5bda0a0c09915b205045588397132e091431386231106012c6cb816b25b505060a085f115820b5c56e809915b2025c20d837b260220144a48947020e472c6368aa9156a45dc512871a8be3050416b8add01322b64306899718f22ac455682f90be22af4512859b2c3a273ca04903a8be3050404c8ad90c1a265c5588c79155a0b5c56e8859012e16bc2f88663158a2f5c9ed80fd1f1a20161bd93428be3026456c860d18f22ab44cb8ab105ae2b74877914515510b5e04c85f082d70b5c674414195c2026443d8ad88133013c028807100e601d402680992dee1d145ff8ad4813302646668aad183e050204ccc1f01322ab40a0c83b13f2229440289cf19b502660b5823102822ac460f8099012e2b3455a840f294639a2566c30f0456307c04a80971796507429e8aa919524f92402c16b046205045588805083654f44a54ac9abbe55224e8c6cd0ba920160a08ab1183e026404b841b08a505ae4028ab90e861d2c5668ad50e5e05ac3e28ad091571a442e984990922003caa24805813201d4039807100a2013404d804f17fe2b546f387c51c1e023404588ab1812201467e89f513b620643c189d09157379c4558acd0fe22b245704e0f9bce1f144558acd1c1e005493c8ad09c1f1f143fe8ad195a22b826f3c8ab0e5e2b325ffc141156238b4530894a95a305045588c1f08364174aba4ac982822ac460f841b17fd22ae6f38e2d1296251c6de8c6d1c1e1cec56481411562106c6aa885f15a21c843ce9185115538b60a08ab1183e026404b84530836383e43e8ae09bcf1cfc56a4db7a4fa3ec25ffcbff2ae9274643b8adc82e705cc0374141983e026404b8141155a20ec4fb89f919e62294b5b845307ae103455a83151b6e025404b836f06ee0e544e84db79bce36dc56a4de782822ab460f883b13f222944e7888115b936de0388073009e01d40268051048a1cfc71c4bbf86de41a41bb4141871e2efc0a04cfd983e20ea67ac4b923b217e410e954882832aa460f8095012e050456496491953032c67a41419552307c04a8097195203f467e8140995301d4039807100a20134027888d0e7638e2608cd391821307e60f83831561307e60f838d1551307e1bc8bbf07122ab24b3c96701d12efe7128c1f195218940248bbf01c211a423684e89a732b0c10e8182995332a4a028ac899b72b7443b8ae0983f01d4039807100a2013402796492dee32a460f93f099531d2455c4c1f844e087431280492b8a056403781150afa121c2764c1181de2b0c11392ca93cb03a4244962c93a303f4b9749cf87d25ada467c4890b951fe626185a48f2b220c56c475ba9f63f3c634471ba7b62b1237ec88315a91a0607e8c448ca71e74b2f4631ad6a18c447887a30e1a563c86c853127b239d4ab94631aa721a022f8c87f15b1147643f8adc88271cdc975837287c72a248918a8487bb3b045bb43b597123b045bd4335aca64e0a14ac6af0cad07fe0ff86690cce22da0ffc849108a0fb43cb88b6837b01bc9208ce080ab015431181ff10fe2ed40de83e916da1c6c5c5915f140a36dc8728afe83ff015443f8bb5037a0fa4190862314c62a9444192a5175e2cc498b82f906f62e5c3c790e515fe2fbc5358a05019603346de905903fe2e841298b7d1ab2041c7db841706b63e6c48295bc83ff01544418baf262e383a0dec0550c4631e458c40558be2220c02a8b1901bb111c9f7405581ba54bc0de805515fd06f62f8887f176a0fa419080dd2a5e43cc5be8b6d01ae0e1c7188b47023e32a2073c70d0e1e126410f82291d1e01ba06ec87f176a220c3ca8baf0c3231e441f8b1901ba2fc44f28b9681bb186441f8397166231e458c887f176a220c06e8a05124e35e4107870f11064ab206ec0dd0dea4ab206ec619172e220c3ca90d70c623d3a059c21f04523eb2056c60b1821001e3dd87b129110016209825b000e2ecc19080ad290e0012056c413000e096c5d98cfb196a0f7c1908849290e0f72003c0b3196a0f7c4248cfb000e0e241ee4007996a2acc1ef88490a5a001c0148de705f63df44a98415196a0f7c4248007127a552c66d81f10c6a02b2059ccb504b62acc1ef88490a5a001c14f802907c6379c49e82fb153a1054aa58cdb03e2063445b8899115e273c4d080b312a63d7c90840b3853e1bf43ad879a815b001c65a8ab3053e0f7c424852d1bce00a445b8915116623fc44c88e9127a0bec10b8d6f28ee02cc0b48077037a2742002c2fb1bce001c0148cb507be2124559852d1efa254c14f88b7122a24f467d83310b663f140568635000a2a049189476815b) (ReplayFast.packedGroup 6 0x18e8399046807b00dc552806315220db412d8a9d0d66467c7ab919314f229b40ae8877071a2a54550887d07b63b7c54c403780c62a4401b8ce90f8a00f453695d906da0e54a028a7104b62a741c4883b06ce27b201ec03704b62a741c6803d06da096c54e89ed11b234c4556403d806e00f42eb8063152233a43e2836d06cf31b470c83e32c3e29e201ec25b153a018c548824522520db45428293147248b41b38c99112900de12d8a9d151a00dc3a48a7c806f018c5488245063211fc35684bb006e29b41ca90331fad00de542825b153a0db401b8039007a0e3441d861713da27dc4688cf31d8204fc54480cb20b11ab60318bd1152111fe0318e6715210db612d8a9d00c62a4401b803915020db43568a6d071a20ec4f689f711a233cc8b9813f08fe032c538880514ea0914b24838f061a22349718a8d024a1e5453e84bd0f5a4cb420986b11f9e531a402c25b153a0db455286ad14da0e3441d89ed17f200ec01c88048d5b1ab41b68aa51502096c54e8063152200ec01c89ed17f223448b995d914ea201620d8d988f2b096c3a48a9c8d5b096c54e86ad153220ec3a28a8d06f2096c3ca8a9c8d5b096c54e86ad14fa20ec1bc8749151a1e561c4838314e2501453a46ad84b62a7441d80631522096c54e8389070629c453a8245111a4e3c93d94a688ff00dc01c906a887312f463487fb0e664b9c8f1436d84b62a040318a910d5a2a1435987ad0f2a29c41b695492cde5e04b1d436d80c62a4435987ad14fa096c54e843914da0e2c1b644398c1e1b04038436d815e2a242c58063152200dc01c80d7179e04fc23f88d9151a2fe44f1922d08720db23d6c4bd2bde2fb23cac6ad150a018c5488795097a57bc3598bec8c2712f430995f48f2b018c548825b153a29f43a4874b151a2a6411587e900ea1cb2356ca8104b62a743568a750706175c12d8a9d20e645ca356c5d71502096c54e9173122e27dc41d825b153a0e3453680632ebe2a4212dc79514fa21ec311887f154a2a844418a9904b61eb4546425b80c62a443ca8a7d11c221ec552880518da096c81f86ad0f8a0f8a470c25b100a23448b98a80900b238453a879514fa096c43d862310fe2a94550880518f229c2402c04d08362a144a389ff007600e450d8a0d2256349c5f7837b100a24dc34c819323ae14b448b91731f8923863ca84cb14f91e5649a861910f62a94470874710fe2a3455080e70efe1e5249ac93521e229b249ac4d10262012c49c893511060e1c87b8a70926b24d4546493989a204c4025825b150a2a0449a8a8d127229c44b5c88321ed24e62c480370072035c09f88d911a2411a49ac8830e8e2a6212dc25b151a21ec441887f0c1a2a9454c8aa10f5b1e3c3cac039132e31e453a8e3514e1096e0318a911406273c12d8a8914ea43cc1bc959914e2278c4988cb519f6349c37f8a870cbe3eec540425ba1e60e7443f8aa1015e2a94879837914e2278c498825b004225ac9ed471b872a3302031c06314e2264454e871b15421cec546873f0f5a2a6238dc991153a1cec0318a7113222a7438d8a850f2a2a3449c8a75126a018c538830d0e362a144c88a9d0e8629f4305822b071e54ac8d593cf220e476412090510bf524e649a8a8113222a740318a710e362a1401d80390e862aa453e8aa50836182c6cc8dbd1272284c4fc892d1b021a545368e9328392aa60578a890cc6162c4c88a9d00c629c4115883b13de31ec65a85b72d2a211249ac991153a018c538871b150a00e41498935155227b45fc8ab114ea1d747108a789563264454e873b151a2aa44fb8cf300c62ab6538830d006e00e411596491586032c09f8a6c926b2a743cac379071a0e0c536952b14e9018e4c88a9d00c61e545524063926a2ab454c888100c52ab64c8873f1539018e4c88a9d07121c6c5428aa107d22aa44f78cb5000a29e40318dcd1512166c9744aa993223f0249ac03d0076264454e83890e762a3453a89e3126224d467d89bd19d61cfc54a8a990f3a2204387950b1541273e43f8aa093231c6c54289912b3229c24c8c71b150a21fc550887b154a1c5c4b58a8100fe2a24331887f154200e471e962714e925ae43f8aa10072181c659859b132e0de453a89e305f238f449883e90cbe33ec759471b8e362a9443d871b154a2a743cac73f10fa2a6238dc71b1512164401d8039007a1a642f38991122e26f44fb8ceb152a25ac54e873f0e762a64546879d0f2925ae01e871b1512164401c86990bce239450985d707c61f3c470c88315311e566668d0914e11c6e38d8a9d015e2a942eb803b007200f43a18a7d11c22a042c491731b4e1cec4c88a8d137a33ac54a8017199a1e52470c71b153a40fc39d8a8c8f2b0e24538471b8e2e01fc2ce86190ce6220c54c87390e822a347d88a7c8bb703bc2ed8c1100920e6c0f38f8b061a2afc0ac46fd897a31a439984e50e2208042ae9549264117c6181969686a701344688f7b021231b490f886113ba0d4c82b44d7861a4c221d0c28304f605e40b7850500dd0b5e045808d19de545a0b5d2351441050e7e18b7a82831cb4b099513144101ce0398b2e813702645f8906c813345ec4224097a5424f6cae740958e5650ca03ac71108ca30d2039cdd9164901c6362932e80a319ac792404fa3f65614a944025809a00948148046809b013c026805100e2)) (q (ReplayFast.packedGroup 6 0x2d7c3368af1169e0e1c9368e2f0c8e265469d8a1f164647dc6649437081a3302711d03f16fe1ce48154ddb820628945784d53a346354c72d4a8bac563fd47be4103826240fc5bf887b0c320154441887f170a2e243c78c79132e2c2c59191c507d22a2c71a8c3b020650dc6604cd3910641445c2903f19a62c2c6ed8b5f16fe291c3c78a2515e2388c50588a510f6186402a8997070e2c8c8e28ad9217238d2669c39d1bb6334c5af4ddb9bb643c45784ddb9bb62c2c825927f1699412e815903f0e8e2dfa6edc0d7207e2dfc8258b4d1bb64f9c828504ba096414643f8b88a097035c9f38d370b722dbc4188dc506f20fa48a14e23a07e2dfc7118b84897f11ac25f5047863a4d1281fc96b10f60152815c8831709403e7b2931a92d740ac8078b0b207e012c4b5503fa01e111c585500fa1e2403c5af902b169a21fc5c48a4715e2012c5a78ad91646220c1cb8b85154a008423195970e822e02807caab2056289443f8b89201e3cbc585500f95e22c8c1c091c5148e0c8417c8ad116de0bd43038bffa01e2ffa815c87f1712291cb4f8af124fe2c2c1c384cb1646471417c8ad9183e561c5a75029809650ca25fc4bf2989406e5f3831c859f07e40fe82cea03322fc806cc61046d40160f391ff02a93a36746870e9ff731a47028c450fd64f027f8c26d04d632426a9cd5320953f6e2b292489faf54d411f824320a200549048c3c9fab01744ad46ad862e1ab27dbc30f05064d121cfc621073e3eda4b6c96d115d3f4e93e90048123124c0484fcb8b36406a7e2c30d21a53f0e1cd93309f8310c4b1988729f7702142e74fb781de42a491981829f634ec47b04f9b8fe61df27c8c85129162fda7bec22f254a012a304c3af04d21dea038c60900e13dcea0b95ae9a7320d469c4f658306166c125803e9ebf130c79a419581de0e6c11581949eb73ccc0c14e51893239427a7c5fb25a6420218fc2af063d3cce11f930a9e6301a492782ab186d3cbe1158c79073a2f2c2e38194928b57740aa4437886e2512792c88f0d353c8e07e8f3e9dbf4b543894ea5995a3f3c8f580149d27474458c4e8f8c3e1752732cb0b236a2ce2260c369098138c618a8e3100293966115838f2bf139463d787149c8f46b4ad94e3d833224e2718c42f1a0d38b669f8257827a21120abc15704ae0552260c4c11749385e2ce8ef09c1f0474978926898b3517c62c4dfb87c623b26f4c78d0f1622ba6f3c01519560b6c72e4dd9abba17ea6d8c88f117d35fe7c88b729127224c4744d71961216445854d6d86f62a246de80a69a472224457436386c63132690c41b020e306c6268b0a9a3f28fc5768ad1160d33f61a98e1699ef26e44de8cb5142a31440498ce5917622ba2f8ca4316f62b6458443538c961a648428b84806f00dc2f841ff806e0d4a026c04d03fd2f960268be499b701347be4cd5809a462a663c037009a3a9234dc037009a1a6a055c037009a02aa082c037009a0412660c037009a37ea654c037009a421a64cc04d006e47ca648c04d006e4a2a635c04d006e55421ccc037009a0e6260fc04d006e35fa603c037009a516a5ffc037009a347a54bc037152d11e6026803708f12f8602680372bb511f601b804d08f9269e01b804d134d2f5e01b804d23352b8602680371ae1177602680370bb92b7601b804d21c5155e02680370aad2b6601b804d29fd2b5601b804d19ed218e026886295a3013401b9506925f00dc026892e959b0134a364ac5806e0134bae4ac3806e5d1a526c04d14992b060268e508b2b00dc2ca4abf806e01346d84abd806e3cc2006c03700192ae601b804d2d1d2ad601b804d2d252ac601b914c955b013401b902a814f00dc02680a6955300dc0268cc6954b00dc02696a0954300dc99d49a3809a268a54ec037009a55fa462c04d006e231254cc037009a55f254ac04d006e35b2548c04d006e348a546c037009a3cba544c04d006e3f6a542c03721f92a0601b804d227d29f60268ffa87e701341f94a79806e01347914a75806e3d6a538c0372329287e01b804d143d29b60268f72943701348534a03806e3d7a4f1c0371f35273e026803719c9264602680371e6524e60268fc488ef00dc0268476821f00dc026810e912f00dc44b4893806e224a445c0371115223e01b888e911300dc4444935806e01345f048bf806e013445f48bb809a00dc45d489b806e013444d48b5806e013445a407d806e013403e4899809a226245bc04d116d0176026805c9167013445948e1809a301a457c04d115d221e01b888691bf00dc0268d2091b30f5c80c489589261502402c04d006e1a6433191230e3e237c8058c6b131a11ec8cd4795a36214cc62746ad86e652dc1b7447fa48241221f1d46716850db6a2c8ba086cf2ecc5a18b9d17262cb43718f2884b73bcc72c418ba73e17f20b6c963096105765c2866316cd018e723913c80770ebc1db818b1f9500e6a61816d035d00de12d8a9d006e29d41c1803900c60db201cc25b153a00dc53a83831922096c54e803714ea0e0c01d80391cca0d6a01bc36d04b62a7401b883502ba0e241c68a711a7229b20aec36d006e018e12d8a9d0526161c031403786da096c54e815d14da00dc1c48a71007b0c346084037807a2a1401b8aa5015e2a242c8825b00c62a720aec037154a02bc544803d150a164412d8a9d071a) (ReplayFast.packedGroup 6 0x34aa449d379098a5524993860087e74f6c1f94791815206240b3463d82d2338c49a4611956222fa28ec89302cd12be9f38d3687e7005cb519056876b21fc09a435185f638647b38a13142223bc4e2858b0c7a58c45b24035806a2caa196c60d10f601548f785fd0d2a03f4704886684d713d4278826b1a4506064bf89231e8905364478910826b220c0c081350c22265c0c081350c2231e458b896b16d621ec0568cd30b1605345ca8bb5165e377c17c837b065a346c5cf432d8dc63c9c5ec413592d604d45bd814d070225ac9ed887b176a50ac59781810c4600845b58c792d3e2c5c1eb8cbe828726344728c7b1426366c2dc847b17ad04d643d8bb502862dec09a887b19a62ed40c0892d22462cbc5db9660826b2dec5d6887b176a284c47283b5026a1f442578b9f030225ac43d8bb5176e5a7c7a14135829a2e544b58b6b16f621ec6698a131c920d449ff8bb502860b3c47283b5094a28544ed8bad0302134452f813511c21e441758fab173e0cb4258895d12f2359c80b432d90f62ed447283b51c9225ac9ff818116d605345ca8a5f0012002c23d86e7065a2a5a09ac14d172a25ac5b58b7b10f6334c5098e4906a24ffc5da8143059e23941da8bad030213444af81350f223eac258847b0dce16ec196c32d24fe2c5a1a8c4810cc2366a167ca1112a2284c72486650b720624320413596f621ec6698bb51426239454d8a19114a28540a1896b27fe2eb45b5814d172a297c457813515fa14745978ddf0212042c5428aa91e5223bc80a83f306a2113209ac8af1c922b3c0808aa9126a2a143e9841d11de0b3c56e85bb026a04cc229451d9b520602251c09313ba24d20c0c88316b225ac5b5851d16f621ec2518cd30b1606040a68bb5175a13f467e8b9e8a3b43bc0c0814d16b2012c28e822f2dd10c5e11e93fc845f553418b822e8a3b06040a68b59172a4d6c53d44a3830225ac0a6838189fa01fa0c0c51d159626ac597814d12d621ec5da860d19122e240c093db2552008441b830115fa2dec08393ff16d6485c1c0875d146224c449b869518f6245c6c894511aba128cb1e8f8a99132bf45978b7b020e21ec5da8ddf1899147656589ab165e25ac03f860d0a3a2dea565c627135743944d548f991f2078a53dc73d173d147643d8cd315fa14745da49ab935631e458b49ab90f62cbc57e8ddf176a25ac5b580d7135618b49ed802111060f5c5d68c9d187650dc67f81df198126ae0a6896b16d62cbc57e82f901ae0c841c0887b1bbe2ed490b8cd3225e162c17a90f50b7525ae441814d12d626ac12980f291f322d447c49ab8c322dec4b58a2515fa053443d8bb518f2265c58b8b2f1bbe0be472089311b7a33ec509917724ee41f42ce828b1d66132c835496b829a3f9a265d66d0ce6167468e9481191e11948f1414d829a28944b58b7b15fa053430c883f11062eb443d8bb501ce0e5c7978b2f1bbe50340838dbd189a284c5c4914b002e2e9a0a6c9ab0996220c53d93db19124c4c0a69131072e265c565930e991343c4441896b20d929ee53d896b16f62dac4d5887b176a050c93b8a131b7a239480584a50e661cb411887c519122cbc7a19185088e2c5a644c96b16f62dac43d8bb5028629ec93b8a1311ca402c2528bd1135529ee4d5887b176a1034a1091f71bbd26ae2658883272925ae4418a7b099643bc306896b23aa30d4107883f06f221ec2658bb5132e59bc63c8b2f1bbe1704aa489ab162d29ee2cd8dc51fea371426590ef1966354c61e92a7024e02340e58c8914f6490482d8f609aa7012c36686b10d6a354c00a8f8125fa4aec0964dc58c0e37143668e5b238e41ce05d93449b8b32cc1cb92a7187a03f45d6860710f62ed45978ddf12d64754904946301824b84824847f1f021a246e28a131b7a355c58b926b2ad537168a5885f174e1f1486b877692d72eb42658b590e822e7a265c4cb0c2225ac2cd923692d721ec2658611110637141bc86f5176a297c5b5969f072e0e745978ddf162e0be4056896b20ee162c332866120e6251c49182972de222cc47f821703da07d4aa49202815b02b403f507789963714441887b072e0e7458b8bb516d65a7c57e80d712d6162c839897f124616f46fe96f0a0e72ed46ef8c6d17b2217c5cf87c518d1132e441931709965a7c836cafd16d62cbc43d8bb516f6377c6958b17225e32749ed906b87ae0082834c4311e3530a65d88ba517562e7437587c71851263e233870c86230c444c7505d8f5e4f4282bc0172ad141464878934a09706849cf503f81a20364691502ba2224c8c502863911dd3df644b93c88d8f141c955457984220cba2b9c049237d156625d857909d50aae02483950ae601bc2ac848904c608f408a86c684c7098c15582648ae7124c2b984ec9c470e547714ddb87d6027c76b4c99907627b46368e7b13de32d4628858914ba30946a18ae117de107464c452191022e246ed8b5f11062e1c2c18625072a0124774938f0a424d3c27681e903ce2c2c23980150712159c25c84bb28862dbc5c0806f12ca436c39d906c9bb7220c5c380fd023a2dbc74583951dd24d3c2528b0b0712369a69dc7d11269334e43f903f16fe220c5c28cd3161631e431187471699334e8788883170a40fc5bf8b891bb6334c43d8bf1141622944ff8c6d140a249c72483e906421e3c7118b8100aa))) (q (q (ReplayFast.packedGroup 6 0x304c59340b7816e039a081c87b00e618644cb8a2511060fa402a810315f22caca6c84ae820721ec02a83e900e6220c5128619132e20fc25f86eb06760c84b0e878329a6304c8fa8a05140e27fc5058a3315ce008449389c918da2294936899507e639ac4329437020613d427986370c5e24d48e182fd111512fe4cd94e115ee12be61d9542888f0fa45028a131a4e211c11786691bd10fce70b966c8703106c56c8d6d0196161c2e74073802e01fc5b1838100e50e4e20d83988703005c5af887b00aa220c0ae87cf07022c7c42589968703005c51f83211082106c6b6885f1d1643bcb6e422f8126424445d4073802e01cc43d80551a4e27fc636801716c608bc5a4862311062d9c3e789970132217a117c01716c208bc43d80551a4e27fc6368b6300fe2d7c19084d111062d9c3e795110f064a745ae8b65004226748778dcd097d08be00b8b63045e220c5b3422f802e520c43d8055002e188c4418b670f9e26c44cb809988362c7a039c6f52d39005e04c959907e6220c00b80732e6e2dda039c09900e60e4c1868447081a0dc407e822f0702334a117c87b00aa2a6c117898c888f01cc43d80550702334c8bb822f14210e0603983f30b5e0e0204bc96922ed01ce04c8447095e21ec1f98017108216bc02a809719a63a2c33185c900e61a6420d8861189a284c0838e4915e61d949a0409790f60fcc44185af00aa4f6c0108097027a0cec8fa409790f616bc9ed802100fe005c25783f31106210402a8097164a1e3c27e91f4812f16bc9ed802100fe12bc1f98883002e210404b84fd8f8a050639786c70281025e180887b0b5e015404b91f514261e3c6de8af317fa2dc2257c87b07e6220c2d7805521e21b4c5c843f39106026400b80dc84b7533c7c083ce845f026463d8cb50b89056e0f3811902b502b635886488133220c00b825b009602b404c85af10820e041178cd30aea47ec2c5866301ae4f9c91d425ba3ca02b64418099015a43c4420887b0b5e469c02a961d04b601fc9ed8021239e3e342f6893114220fcc1ab890717e50fce5928ae70f1e035c8b2425b802e21042d7887b00aa334c04d858b0cc613f465a860d133a257c03940ad8132005c42085af10f62c345828b011106469c8fd878f015a587412d802127b6334cb04923e84b721ec02a91f5120e20a2056c099161a210443d85af1106469c3c78055160247f400b8b05145e04c48778b092b1616244fd8e1527b619b43358021295644448fa91dd2646282c3e986a3125e229455484508133005c42085af10f6015404c8cd30cc60fcc257888321de469c056825b0b4a27fc636954329ae47f4874874115d5096e05683f3002e12bc30690ef2c3a267404c8cd30cc621ec02a80c9097e1c3c01094ad239e3e34107802f196a328c58040ad908212bc306888310f60fcc2d791a7107e005cb3790ef133a0264669805523aa4d3405687c50e56191c12d92092365191e33185a518862c048748ae68b4b380ca8144bf910621ec0648c8f097e1692257c3f30132334c43d805521e213f21f9d62723ca0d3c04c8cd3002e21ec02a83f30cc6220c257801710f601545828b091e0e1a6458791db2a9a0c5401043f38cc6162c37f8a0513fe39244728c6d012634d4331858b15de2bac52a8dab15363ea420e8ac08133220c04c40ad8e5e1cb41288074813316bc9ed94ab0042005c1f9887b00aa0da44a085af108232d42f69716802f16bc43d80550c46026441f8883132e5a7c63c864719a601fc9ed80ad0042005c04b8a13142236f42f68b0915ca35d458040178f8a0cec397801704a21c3a323c8410c4621ec04c88830b5e31e44cb91a700aa5a7c316866309fa3a5c32394ad108a380c3bf9503126e323a323c87b00aa21042d780990c46220c4cb8c790c5a198cb4f84fd1d2e1b7c8d38647083621ec311809911065a7c02a899718f213f474b862d0cc61b7c50289271c92162c573896b81ae29ca323c9ff18da2814493886110be1a543e787ad164e2bd41f486468dbf47f436f89ff18da218442f86950f5a3e8236fd4ad108a4fec647877f126d13f631684fd16122b946908b0089fb13f45778ae70836295227ec66301ae1bfcafb8a052d4a2c8204cc883013225ac2d784fd015a334c3118c792956457c4ff8c6d140a249c36f802105f6188c43d80550f5a184c4cb86951a4a3c124b5c5af09fa02b4669887b0c4631e404c94ab00aa457c65a802123f643bc4cb84bd082a58748e78b012bde328a27ec5af10f6188c63c80990042015427e91fb161a2c4c584878f2c1620fc8fa91dd140a0de43e286991b7a334c39783810462368c58044fd8c4631e404c94ab0042439427e85af0bda28444a4887b00aa25ac57989970f1e1054b0e8ae7209e4c8c661892f260125ae43d805512bb0bec55283870056432c52144fd90f6015452b90f1154a2be204cc5af0c4625744418c7927b6334c33184af013228144ff8e49124e31b44b590e509fa334a4b5ccd30cc612bc43d85af161a265c3c7958a89fb0fa427e8aef132e191c59044fd8cc621ec02a86991a6e24b42ba84fd15cd12be5bb8b1321e212bc57c495d910616bc93f93db19a6198c311895d23f6349c1f48a05124e1b7a4afc2f908365a1a36fc99721de1b7ca20495d8c4612f48ea95ef191d24deaf09548890b3f5424249179106) (ReplayFast.packedGroup 6 0x2e1c1c48b3905f60f5c4f78cfb066227e445289ed18da24f45c596030d4611342278db5031e29c40548fc8976f2ce44f789ed000a31b45c48f0110ea2e2a14eccd3170e1cec0168b808433334c5c38af11b0227bc65a8c7b041e08641f48bef2d2a33e210cc6f50dbe334c5c38af11b0227bc65a8c51071a291c5858bb7053a0f6c45b8b3912020c3c10c81ed2ba52ede1078cd327f22e1a565ccd310762e1a560ccd3170e277c024861307362e048638a978e762dfa4efc3912a551b7e6698b870dbe28146128d8110762f34578837907122c8ca958b0a8dbf334c5c3866b13be334c5c3866b198a2ce428d8a9706f20e3457895c90dbe2dfa54bccd3170e19ac6628b39061e20ec4f78c7b108a14ac2db8587106d2786335838912ca20ec29594a913dd1b7e6698b870f2e12043358845140a3924612873b1b022e0457886df16464d041228cd3170e2b6c4efcd43161521ae3d68b4c8dbf334c5c38d3d179917b66698745170d0e165bf80af172d0d6e41d89ed14ba51d4672418185f220ec4f68bf918da10a44f78cfb196a254c81b898306b2060457794751b4e286c83a4181907627bc17c80d70dbe34a2005ca3509a22db443581811f1e002a0c0cd0318d212f42d1873305c258d43008df90cad002e5988aff16fa041c58c80d700aa2ecc17c83850e2e06045fc88d11ab20d6c2f6952700ca178c0e288bf18c22584258800b047121ae58c8a3516da2bfc06b805517662cc417c838514c61c5c2688b8b13c221ac0c088d115822df4083952713be17b403285e30d3624d44b084b10012002c54b8c7b1b052b0651a8b6d05f2035c4358c69097a1ccc11882e106b603f49648cec90d72fe40c0437d86364ff205ec86b0179055e5bc8b5d1612543c59b4153963e2c045738fd9163502f6a9f8a3518d21cbc39691991a1608fc25b81d5039a055c41a80bd15820df40248152958312dc51a8bcb0456333446384db0696017c37041578e5a12dc99b872f0e5a466468581d5039a28d4634837d009212dc11f88370176054e0a9815704a2136c388437d8e5a129443b843510b23e3c057840d10f639841be8b1716f62bf459790b119390df6b0e91cf29560df49c0883b13de32d4002915f16152a1618c883694ff29cc1e74a7b9f9e1cba539cf81050d28d693e933c94631dec3bb944b0ac63e9a4fdd50d185126ae10f91f0932b1f8c415495783ae4bb2398c1830b96173c24994c300dd164e0c18fba8997012413094eb047e0054071900488f32f8c3e68934815b3e2c53f403593560ed400b8b1f110602b401a8253076a005c58f861918f22c0443d8b3113f62b9c41f837911062cac0568b2517e2282c452899513fe31b45909437027224d41da8017163e220c595861918f22c040568b2517e227fc636887b16622c8409c83b5002e2c7c30c8c7916020fa44fd8ae711062cac0568b2517e22814493926d1466278c4b7895710f62cc44ff8c6d286e2c8441f83791416229401a84d1129e281c4e488e5136a1e3c2658be9211a1c2461f82fd08e611e4706952500b6482cb1885dd1645132e1da89ab002e2c7c30c8c7916020fa44fd8ae711062cac0568b2517e22814493926d1466278c487887b166227fc63694371642281c4e482130422222c2c988ef05ee473c17d827122822ca42658cd32c364d12056c9ab076a005c58f861918f2220c4fd8f5d0096039c39887f90b3602b47eb831f248211fc7d68d531e9d1cc64d583b5002e2c7c30c8c79160221ec59889fb15ce20fc1bc80e70efe2fbc50588a5132a27fc6368a05124e3d741f4888316562c847998f5b286e1cc449a88fd146219cc92092a10f4e0da2518c6f50c323acc7d685cf05fa0a3406591cc935726ac1da861918f20cec58049fb944a26ae58f899d802e0ed24cdc5cf0b9603b424c95ea8b6b32d44a885b4926f32c45b448a38b16392c426484b8456322c0079530890b0de4a02929a800300240008484846b08d420b8356905320a43338663147e2382414ca4716be19ac470476593f222944f68bf90832051422741b7889a06dc22a4067916607bc03346df8cda19ac67d8c7b0b760ccc19885a903ea0fbc369c067116507ce5af8cfb1c5e334c5c38b5f01ae31ec2dc866d148e19ac65a9039116623fc2dd81f3001611ec10b41f381ae31ec2dc866d0cd632d41c58cfb207222bc1f48331212e07cc44446c793f222944f68c6d13de32d454c88af11c2217c63588f51f5d192e6f98b5c86fb2cb457d8b4316d22e1c58a837d1eb1192689c8cc08c8f0cec1da45ed85f242722e4c2290b8b185c9208db681d703ac61b45a5a52a3b0ca8a96b48aeb13c4330863e89fb1c6caa444bf8c0a4d4a257c2291f650d4e1418e991dee313a19dc0730c3221ec02a810306762e345278353164e220c56c8b9b01961e3c82c8e35146a03f434a8c3d2bc50d4e5558072867721ec02a810307d201cc30c832111060cec4cb969f288215d4b0e82f9083630ec42f96790f9e1b8c52b8aad15a2161c5ff864a867701cc30c88830676040c1a9899728810d4e079887b0c320c841a990f114390d4e02a841b0c9620e466983530b2244ac4518d6c8677040c039813d17de27fc6368883051621ec02a954329c6106c1a99441254a03ca081c3e910f601540398619110628944cb883f016e0cec25f81031736)) (q (ReplayFast.packedGroup 6 0xf60438b4d19a62e1c01e874b170900f65af803d0bee2f5a01eccd3170e0e2401e45f7810e2d346698b870e9617da434c60325ad1ec67b28dcc8bef2e143d88b7f19a62e1c2fb8b232ed22c2c0548b3911022e240438b4d148e21a4578839517fe3094544840d1df632fa434cb850f622dfc2fb8b232ed22c2c6698b8711022e241f48087169a291c41d8d431dae27bc4fc852d196a33ec4528869127240d45c1802d197d21a61f4805703c2423476282bf05fa246c47e82168f63021c5a68cd30e922e1a398c06b0c3603b42ea90d1093917de0438b4d19a62e1c3a58b8520fe2e1420d8cd3170e0e0c0438b4d148e1cc43d88acb13de309465a8ae116160c3c2fb88cf108a1dfc3a488690e1e2dfa563c22b0695233e1f583d516be021c5a68a471c7a146c03780f1069621a66698b870e9208ac5bf45f799a62e1c20d8383148e17dc4f789f910d232d445291d7108d1ec66698b870706021c5a68b3901520f6c5858cd3170e1d245bf916919991cc639887b1051a334c5c3841b0706291c41d886993de020465a94f712711cc66698b87010e1cc45a647b199a62e1c0438b4d0bee1cc61f48b0b2c861d245bf45f799a62e1c1c18d40810f021c5c08cd319b22e1a2b2c183119e1cc2044c7b11f65021e5af8cd3170e28d4043808911022e2461e802d249a34fc5f784d7161502265af8cd301122e1a16fc5ed16fd021e0438b5e81132e1451a8c40810f334c5c38a3516fe02245c48881010d022651a8b7f0bda2e145eb8b2319a604dc7028b6f0c2e2e1c52391c505be27b46128c6d17f2331c42f8b0b0f8a176c578924b17fa36644188231194a022216fccd3179a2e1a09bccd3170e30f441d869510d204dc64d8b8b0aca17dc5c08ac7191a0b7c4f68c6d125a2c8c68185972ab532f661e8cd3170e2dbc5238bc318a20d6a563cc3d19a62e1c5b78a35158d17de34a85f719362e2c65e8cfc99ff060c4678592952f334c5c38bff152d33f66698b87164624b4509873b184a2ffc5bf4cbd997a2c2c2b285f7187a334c5c38c9b17161a5441d89ed18da3c0459c8e59152d32f62b28cbd187a334c5c38c9b171604dc5b78a47193233665af86170e763d745bf456599a62e1c5a68cbf193615945c54cbf8e862e0265ed07f0bed326e43e85f698af0a046824c418e8a2dfa2fbc5f7170a2e2c35c8869197900f601e8b0a8bef15945c08b8519a61cfc5c3456599a62e1c09b8b6f05be21a434a85f70aca3104563cac716bd31064538182958f3a9c0624ac181ea459a2b2c2df0aca17de6698b8707060e2459192e31615159634a8acb13da31b47808b391b9a24b459141379cae04dc5c28cd3170e1cfc65f8c40826f15945c48c3d19a62e1c3598b8b1cae21a434a8137164647144968a13142228646128cb5114a17dc1f48b0b158e2d345608c5695b70bc43bf85ee958f334c5c387431c562e022fbc847089a1dfc17385ef8da220aa09bcc3d19a62e1c3598b8b0d2a17bc09b8b388bdf395c16f8315263a1ac472b82df10d2334c5c385f70bde21b467f8c9b04fa2dfc5c081230e862d342c1848b09c921b618a8cef0d93412c1e945659102334c5c386b31716395c16f86950aca2ce478080a914262c2c6de92d916460e0c7348231188115965c28e570aca2c8c6208cd3170e093439f8b808acb0e946698b870d662e2c72b82df0d2a0e0c620823105b2399417c8dc085bf21b42b282df011e076434a8cd3170e2e2c3648ac7167210f40548f011616284c56d8c2518af36045784ac799a62e1c5c586950aca10b45918383081a33622b2c1d9081a21a434a86b9158e2e2c221856519fa2e1462b8d0396fe33fe6698b870e7618ac5c04c5798ae2ffa67eccd3170e21a439f8ce9170133961f4839905f24f7a434c86917161f1434a8cd3170e21745098c25187a20ea620cb8519a62e1c3a5873f169a31045c0496d80da01ac30d92410dc214bc96b91b103051406ab78e2887430be42144173850209ec1d080150a0248ac0b944f78ec61d9c378851f0a9625b427b4cbd99a62e1c405873f197a32fe1218b80997b334c5c38b850e7e1cbc5c04cb38f2e2382658ce05188a412435a9246987f060c65e8592807b334c5c38383071a2c8c01e8af0987b30f41bc8cd3170e30fc5bf8c43870650145914c3f99a62e1c61f8cd3170e310c61e837919a62e1c2f68b85269e32263a48b4c98870e0c5914c3f871a2bc261eccd3170e0e2458542c985924062522d40514892ffe6698b871076334c5c3838907060e345858b2315e208ac075964897af21f45c54419883224d25dbd15b117d07c60f8827093530e6cba4463da0960f2a054c3a50c7a27bc0028b890152580c0b4c877171502a61eb8cd3170e0e2431e89f9114a113c17d89ef19f60cc40c789a9052e353c49e83af1b6a07c40d980a902d2239c47f8745042d26a61eb83a519a62e1c1c48b8517ae2e2cb0188e31c323c046618189089e113488082c1116a26a431e8bb70d4918f66698d09170d06261eb82fb12962524493893d06620ebc6da82c7037e02a40c4863c91c70f5c17d83891426284450c8927127a229419883af1b6a113c14b844d031e0aec0d980a911c52f5e5eb8b8497d300146414bd799a62e1c1c4883b13de001443a8b88976f2ce44f7800517122edc43a8bd697b324641764bd799a6) (ReplayFast.packedGroup 6 0x1bc6479257040a29dc1e2c6190ba107660ec83c5268a07641e38d330b3a0f146f181d101ba29f4aac887b109d076653981d9050651a41e183d9189e46c4458937f2af214bc9798015039a2a5a1ecc1d928d2303454596c103524a1477b8a7307860a0c00f80dd10f6186442785d50a2255649948a7d10362a5ca25858509b22f521e1c28300be1e520ecc0dd208e378c1e181d9087e29f43be846708d6468c36692a683b321fc8238de30786060c20680dd026a0f643be877b0f8a29f43bf881b011a07340ec843500aa18644d8865f0b9612242468585152d0f6609a90471bc6060c5458a73081a037401a84670a160f6402a86192c5a174432f80cb086713bc01e95f7161235c434c8a1722ed0f6621a843307b12aae303943e951729cc43f840d01ba38840c18fb728d20f548d683f71d761f149798a7d039a10d402a885f142232d45458795236214bc54bc6190dc12a2e1d3813494fb58648ac4a738b3a347405780dd22b248742ce92752b22323a523cd07273e28b603481a12e4924ae0d6840a86a75b041a9491bac5e075c96048fd840e1b2475548cf944a2a2a231c59b062a378c699812281bb2aac06e439786762c1a081c08d011638c206ec0dd10820ed206ec88301ba04d400b8463072e5a6c4cb959723ca555206ec463132e04d400b86231106040c06e8b068207265c1cb91e50c46220c081804b2b2d22ae0138029066d21ae0108b428dbf01545d946c789ea13c469145f79cea15922b1ceb50ef61ddca8b856319dd17b62e988ab09321c2cab9444b861a003c7a3908a851f1054538844b19c623841478fd08b2b38fc49a452185fe223a280ca2d00750b7e92a95dc84ab165447d42198f1a0f8476b41f3898a193a0dad549050655e20b4ce9929a2074c09bc1a1003502a613d8e72810f4ccc2fc403d807a021c09b8cd3170e1cfc3a5886b170100f60f98b8901522c2c16f8b7f11e202a458581f3171200f428d800f010e334c5c3873f1702135c16f8b7f045621dc5c582191ce614847619531170659dc637914a807b334c5c38087101609540548b0b19a62e1c01e8379188500f60548b0b03e62e2443b8b8b0432334c5c3803d16de021c523883b13de27b44fc8c7b18da229488d914b22322e0c73d8aa9089a0f54761865f1ce625942398f70815307cc5c4821919a62e1c01e8b6f1786021c5238389107627bc4f689f918f631b446888a5223205a416f8b7f01521a2c3da887710ae2e2c1ea911b10f2113455486a3036a178216fccd3170e1d14043416999a62e1c043880b0a360954054ccd3170e021c0548b3903e62e2494a816916460c541c4883b13da31b410c88771716452c5c18ec30f461a34739850104f6283c2858cee82d3334c5c383890432021c41d89ed18da07cc5c480a9167205a428d82df10ee2e2c8a585a5170505a601e8cd3170e021c5b78389107627bc67d89f9114a086417c829713da2fe4720915718f6446463681f31712291c47088f503c6114c554911b02d107ce2fb8cd3170e00f40438a47187a20ec0f98b2314fa2ce44f78cb50bda2dfc2d781370e7e1d2c5c08b4d017a489499c887117061feca69892b16162f2c7cc848b1e2107ce2fb803d010e334c5c38c3d107627bc5e185af0e7e1d2c5c08b4d2ebe38ec57881f3161517de0438219187a334c5c3803d16de20ec4fc88a5241627b463689ef196a2e2c73d94371979086604382df010e202c6698219110a2e2401e8b87187a20ec4f78cb5081a16bc09b873f17024ce45c194d31d7a2c2c1ea8ffd061e33347cc83cb248a3b2a14ec1c1038a3dea10cc03d19a62e1c5b78c3d081a21dc5c591c52c060c5414e82190cbe39cc42a885112ca0f2c23996ce843321dc5c5960319a62e1c043880b04320fec1fe8255010e14866698b870e962fac5a6421990ee2e2c8e29603062a00f420685af0796215c154821917020a74761950514e50a766698b871882021a10cccd3170e1cfc043cb8517ae14840438b7f187a1b1c5918cd3170e08645c0883b13de32d49168bd125fe0a72290c5211706021c5bf8b850dbe00f45238b6f17fe27bc4f68cb518da487c73d80118022301a10cc08716fe2e1436f8c3d19a61b1c591803d170e291c3a18b4d0bee08645b78bff19320a7472c8b0a8433021c5bf86df19a62e143638b23007a04dc5c384fd15e236044f7829d043233ec72c8e2f161513f627e93508bef17dc5c24521970a1b1c591802d170214842fbca05184a2a5a290cb850d8e2c8c0438b7f005a2e043ce87510dbe30f4669803d0b5e2e1c5238c51199a2c2c1f48d2717de19ac66a829f0e862d342908b4f1af90a764fc88a513da31b436f803d18a230f42d78b392c060f6c2fb4087970a1b7c61e8cd30d8e2c8c5c3803d148e20ec4f789ed196a31b446780871716004c90f8e7b180e0a745c148cf99a62e1c3638b2316de233c5c08e671911233e669873b170d1b7e83f8b848d8f2e1483f8b8517ae106c6698b87070600f441d89f9114a27b45fc8c6d13de32d42d78a4718a2217c4968cc30bee0fac36f85d71cfa51d465e86c710530b2c8b146df99a62e1c01e85af07062e1441d89ef196a27b463689f9114a2f5c20d8c510bee0fac661892d148e2dbc36f88af11c2269448d86a500ee54622fbc44f108e113442491d7105229c2043c87d1709)))) (q (q (q (ReplayFast.packedGroup 6 0x186443d8055076a013c0108997144a00d47c691cf2c3a02e4064c03d22ee284c5088dbd2396305c57240b98c32013c82c86732cda02cca5f94bc814f0ed419d91fa8137080c152404f933a013c05c405fa0a209c2027c04f0192220c37a8619076a0cec63c91fa809f20e404d83b501ba00d420d81691426284450c89271b7a239465a88a5026a013c0b5805f05f2349c1bd83e9230a314c6bc829719ca197c61d8233014e085c1c082551f71017e02f8883244105ae06e8035083605a45098dbd11ca013cac280dd006a106c0b48a131b7a239409a804f00be04f41cf80c900965b5a027c01701ba00d420d8859009e03249ed8a3f16c63a2c76e80a7160e51c402f80c92caa4f6c02780dd2012496209ac0dd006a106c09a81698192017c4419542826b284465a801701ba00d420d88590192013c02f8845108e06641f5813527b659545af8a3f16ca2d749b794310cce13d46b28037116504d65088cb5108e0fac422819917de271450989bb01ba00d420d93b70cbe2164064804f00be0e94b2d8b0f16222c345848a2f0dd6020c7e99431160a147c25588af00e756a4675404f819205a4039887f026a220c07984d10676013a039c0c9133a0ed4306807318f22c1a0b4c1690192037443f9523026a005c1cb4169944a181c0b4859b092217445418e21014505a618e8d0082570be455e40c9819204ac1878c792b0a181c7ad88368257032443f812b04a60324303859b144a017c06e804b110603cc3fc8fd701ce0f1c18f87be825721fc0648a2501ba587402f803510f61864441805506d204ac9508a131b7a05a451a80e700963d6cb4292d7063e08c488682f916122b9424f916282d3037443d805500be0324441836902564a845088cb510fe04d409e884707aa05a441a81831ac608fc13e8cdc82d3037443d805500be0324441836902564a845088cb510fe04d409e884707aa095c32f8a1311ca36f401e8619144a587401a85cf0b96032c7f185f10b221a640b5922302d21194396843f23c505ae046808b26e6337425282310bce443408396ca82d305a4047825a82d3220c43d805f01ba337400a8443047e26fc53f806d093904ae064805f07e60a2a064c99d01730ed444180dd006a02e4583805f16ca20e41b48b671826026a05cd3db007a037401a80b918f1026e43d86de80bf017c06483b5002e21ec02a93db007a037401a841b017220fc1bc809b18f25a7c5838d1f05f2346c5ae409b81ba00d402f93db007a02e404d80c9025643bc8ea9409186a279c17a412b8136032406e803500be4f6c01e80b9107e0de443d805508360ed438b86f5002e28fc5ae91771426286449388a519ca0e7458340b990f6015420d83b5002e183405c40c9813603241da801700be33341cb409b876a005c02f969d01ba00d443d8055076a005c02f841b147e4f6c0958b07073208c439787c5211e217c5b38a11196a026a095c3b5002e017c06e803510f6015420d93db007a38841ce8c790b4e02e6313836316b9017e0ec805f030653442ce8e990342006c0e483c302d2186443f86e1017246b429c852f236102e6a688e9903420d4a02fcc8f00be07646f183c901721dec233812b22663f82095c05f1bc60f2405c877b08ce0c3c30c818b0ba102e602f8de3079202e40b587c503b203743bf812b22662fdc15781350cbe21ec9ce80551baa34444d842af83b2017c6f183c9025644cc219412b9bc60c3c02f812b0ba6172c0cf8efe8257378c1878d33091a12242489041025601bc15783bf0316173a1dfc621009620f4133412b80be0f240ec861907b1017e0b581d9191e378c187812b0ede0f3c15a805f181a0efc246849110361f0a1dfc5d30b9606a477f412b991e378c09584d9078a12341df806e89b3323c0958de308670c3c0c5ca25014504ae0ec816b191e378c18782f701721f1406e8035031606a40d580ed034a0f3c09582810ee610cc23285c710f6015421f801503b61a5444194c510ba58745098dbd221a08c4399443f8ad21574370418b8c32465a05cc0dd0b3602e4647859b0c0e2a0c034806b09121244232948920c902e62cd8c8f0b3602e40378aab1bc60c3c87780a2817310fc2cd8d330c0e076413d818b0b96396c05c83bf863a119ca09418b83b2166c303843f031642fc18e941308d61b342fc418b83b2166c303843f03160efc6f19410831709ec1e583cf063a504c601846b031510fe2cd8d330c0e05ac0ec80dd006a1dbc3b692b1268a388464783cf07b22fdc76890d7026a136432f843f2036174426180cb2bee47ea26cc6070b36172c21fc48901e50f660349133049d0f1e29f88da82d705ac1e3831d03b23c6c13d818307b21dd45ed850500de10ce30c8a8287b30f1c18e83d908ca076478d81832cd605ac13d924087b305ac3b883c7063a3cd45f38489076a21044418f88878f076478d934482d7076478d816b078e45e418e43c79bc605fc1e9416b83b23c6c1e3816b0173378c05c83d282d705ac1e381d91e36060c187831d0efa119c2e5862101463f8c9f9416b878e032c0ec80dd006a197c899843f00de1ddc15a8bf71da2435c1e583cf026a0c3c9cf8fe310f61df40b58ca700aa57dc24f8432878f0f641e3843f8a7e14cc3bc43c783b20f6489983c687b3076478d81830b9e174c30e8ef12ae10f1e0ec8f1b0306) (ReplayFast.packedGroup 6 0x131e00b8f48895f005cb1d417b802e05ea05fc017017d127e00b942288cf005c7734433802e4ada1f9c0172af50f6600b8f788793005ca6543c7802e54321e2c01727450f0e00b8bbc877f005c9e943b5802e4c7a1d9c01727550e8e00b9392873f005c9e1439d802e523a1ccc01726ad0e5e00b8dce86d3005c52d4363802e2e921a9c01707450cee00b8b2c865b005c5d542f5802e2ec2157c01716ad0a9600b8b78852b005c5b4428b802e2c52143c01715f5096e00b8b9c84ab005c5c94253802e2eea105c21d28ad076631f8643037e47e20e7c4f90c8507260c180850b26442c2e841c78b22470a0d6c6f9216906365e6816b964a1cec59341698dce1ba4562414f809218948de414b802e4a6c5248b2c826f18d41d840af88620c5405781370116052c1bb945305b20f2c1e99367034200720a5c137062a20dc00b814b015e023c218886d05ba21f413e80c308da3fb45dd4137862a02bc2188169029e20dc057813710e605ac9cf41378862205c1ca85f325821f141bc8315015e04dc134814b07aa05cc0c5887d2bfd062e09e8ed682e7005c5d88ba525062e4a0b5c431102e0e542f992c1062a02bc47e81370406073c5df956703464e2c2f5843e829f341c0a7863c82d310c418a80af06ee091411e8d0710fa45249b38a2d003905762be84e6829710c418a814b06ee05747558e0b10e60b64765809b106e1c4c23480c682bb0c54218814b06ee057410382d90782341a0aec31508620f4c0d0815d02960dc41c796c082bb21f418a843107a606841ea814b06e20de41bb8169015e5c74122838f047a09448a4840b02821c5400e80150ad2159c23980c70c0205742578017272620ec4f78cb52d8e31d20aec0af10b23e3c0ae883b13de32d442486291d7a453a0aec017174a2eac8218e4316d1052e2188315015e052c36483ca829721f400b8315015e10c40a5814f05ba0b640ae83cd07aa2b7c1bc92c10d2a09d413480fd02d2216436786b325b246641ca90b3185217cc6658f8f107627bc4f68cb511a221242f0864a82bb052c05783150862053c16e92c10d664eba0a7cd07050e01a49cf414b88620c54057813704fa052a09bd34b026d052e18a80af086223f443e814b1526053c092891b1f3249f4985414f862a02bc21888fd15be052c1c88a930d724b0443e820304ee0054094919f0bd6053c96e91ad087e14ecb7a8712829f21cc07a831082971ae49608277062a02bc21888fd15be057408c814b029e05cc00a415d84d221f435c89eb2582080c13b8315015e10c447e8adf06f205a40b5962f02ba467c094416b862a02bc21888fd003e4b1c3fd90eb0e663f0426382611256137c270895682bb005c3e289fb015e20ec4f7815d229e350c588415d938a32d4057803d2806198c0ae87832c2105a62188315015e05a40b592c1031604dc13e86b883170c540c5971d02d61ae4960418b88620c540578a47002e03f40b592c10d2a05a45d88431062a02bc047886d05b209d456f83790316430ca49939f03461acc5bd922720ea053c8e38b6a831702bc218808f10da0b6456f827502d64b040c5840b072217cc712418b802e05ac0578431011e21b416c8adf06f209d407e92c10d2a2ec40d481ad031a045408e814f238e062a0c6c0fd0be6005c34a8bb10d9e1acc665818b96f641d45b5416b82d210c418a816b0316063468382dd07a50636057939f00d2068473b8e0a8317005c5d88431062a0ddc7d387ef0ff65c4a0b5c16908620c540578137040e05ac1bb4137879604dc1e9416b82d24b1c5cf82dd002a1fbc0b54173887e24ac105801b10e505ae00b89cc82d310c418a80af011a022c0b481d7039e21b409292c11c620f3404d801f11fa05acb178e1317aa4b8c13084c7277a137438a416b90361c3a0b4c431062a0ddc0b492c12606074c0e34169862a10c41bb81690e562f420b4c08d011621f440141518eee05cc3ba41418d7221c209ac6b9267104ce44d89d681e70a04216815081cf005c52d8b43174a05940b086c681bb091418c9546819320ec05cc389242902de58190b7168902ce00b8884814f005c6d08b7880ff02bc01e40558ec63fc43b0404f8f2e1e645098a111272239449e818d2e1234ba01ac6e321ba582a010c1630765005e1da8017108221ec02a804f004220e4053841507b600d4583807f1106245c63c8b6716c21834311878f23ea3a7c3e284c102823b7203fc3b5002e21ec02a807f16c600f463c860d0c462d745a484ab050900d61da8017014e28fc323803521e22bb201ac3b5009e008443d80552396252449883db082a04c41c3844d089e0b9c0598035132e55546cb40b3870e3cfc0998ad8814f220c30c804f00420ed443d805501724edc0538997144a00d47c691cf2c3a032481d8f1d05ce3d7402580b70ff2039c7eb831f04c2490405940b781724edc1da804f004221ec02a8619014e265c8e78f8d006a3cdc512961d0192328c8e594ab196a210405b9716814f02e49db8619009e008443d8055014e233c41f8a25006a3e348e783791e6e032407984bd18d21f1419640c9876a013ca55884110f601540108a4316122bbc2f891cb156a04cc70040b98c3231e430c887b00aa0ed402780210172029c467883f144a00d47c691cf06f2032451286190b3a4164339828b1fc6287414a85aa8173)) (q (ReplayFast.packedGroup 6 0xda43bf841b1e96307a033cadf06760d8c3bf8783065a0bd443b86870dbe0f248a58a13124e36f45788afb093255cc56f877f0f060bd4343836310ee1b7c19683c92296284c493833b1b7a2bc457d849914322294508893d142a13043c287870dea0d54157828b0a5e28346ab80e728fe032c42b828b06d20f5494a844f077e0cdc0c3806681cf0d8c3bf88770dbe1a1c3c3859d0306166c42b81ed054a0f5494a81070d32113c22682bd077e205449780e70952155257dc5d50b96032c1dc871310ae0a2c2978df495e31a1c301861b054a0a1c6ba8e4110d6250c145435586aa2b7ea9088810f010d563bf835489cf0f5c435443789ce3d5a020ce6319d209145e8870d0ff61194619843701d201041bb45338a66145256ec53b0cae14cc6164a87863a00546898f81150d17d6ae988371b0e17d47404acd91221952565c24519b91fb63f6824305e21cd441585c70e192af61ea83d71aee0a2a55ac5a31b99017e162805e9567166c7a64aab87aa0fa442b82f4952f16746e64a8b953229022e1c183043e170a16fd5491eaa17ec88a82de950f05fc1e94a7f8b4620da53ec2f910d602bc19d4a7b8f0e1e144574a7789de19523aac94f0ea929ceac095b3013529be045809b05ad299e1fc8cd701ea0e3c1a34a5ba5c622341229377024a3c5c68992fb02451aee35f86bb0029294632a942d007929267b78e532976195a523c28b067614bc533461f8c3e3382522c28b145b33a41e240218eae00845404a2592a2289427a863e944b25444a99083060e2a3250bcff5097d0d9643b8364912710dc3fd92df11251e061b1832d0f0209521b2c36513161dfc6668a16943b1ab40618372942f21f49c3478386c61e0c196436593161fc48f58364941f2dec17a80c516d50d963bf87f10eee168418693050d7204d400a92c10abe540491c8a590e6e0a9c1b283449317262c43e8b1293af04f4888498b8516202c4eb8b0d10ee262c4f3c74b1609262e58b89bf051601fc05e898b13ce27ec69f93fa93f7555c09a49e786f2037429749d78e8a0a2a4e6c6b30cba3074a7980148b935cac58745c58d8e1912044c5c9011217124dfc87d0bc1262e58b865f0cc6262c583499d8c0617e464791c708d61a4c92045b58cc6162c2da49978212222a4bec58b21ba457a4aeccab14f5256618695468997092caa3421b9dd212ec0248583285e0bcc26582b3043620ac07190051f9d07ce12281f2926f182c72b8cf5002924ae0f486790dc1249672b84fc923727fc5594169905a05a20a1c6990285245e2cd8ff883b320c40ec45a9905e16a247ec58b2475236e2f590f8919f2fd412a4151916205422f6c3b90bd91976358865c8d2701a4507462d8c5a1a4a00dc62d00350076316801c8cb718b470845178c5a145a28ac62d0a29144631685108a3318b428c403d8cb600f232ac6550079195e32b803c918f512401e417f82fe00f20bac17500791426284803c8cf719ec01e467f8cfe00f20b8c171007905de0bb803c82fb05f401e464d8c9a00f233ec67d0079140e281803c8d7f1afc01e46af8d5e00f2355c6ab00791aa6354803c8cf319e401e46778cee00f233ac675007919ce339803c8a1b143401e46bb8d7600f227fc4ff0079143e287803c8a0f141c01e4891924a00f22d1c5a3007916762ce803c910b202c1294169905e05a20a1c5910285218e45588628743106c6b6437f86fe0e82441c3d712b921fe00f8e8c805700ac5f042cf8b160b3a0abd5a502ad0aae30f82aa90f7163c6e34873a70a1b7a0dec617037917b634885ec8aeb162c2ba486d804e40fa2edc0e926d9041631285da8007000c082483f87224d3a41ec39b245d20e60158adc900700a456647f98c4a25f23f7c06d2d5d0036015800c897f395c9dc444b8722112a18dc5d7097d02f652880bc862f0c6c18b47bf8b363d6a1bdc37b150d1e9e0148cda8f2b166c9bd4771862a33ba38dc08b2c7d1b26302921a8cbb166c8c946598c3e2562325c60b14dd191e30b8e9c8c87186ca4a459f8b3e502a31ece67233918a61cd8a448c4f22441b4424984920cb2311c68f212918863d38ea2866b0cd436f461daeb20cea021c87d00851866bc482948c1b572c12d4607abfe0bd22f9d64706c517aea4386de8bcf2f1414a45e197920a2a2e3c465118d169e38d954917a515a6024862502b615a22c9cfcf19d115a612280490ad113ee02484fa8b0b196401e456986324ad427d96eb26d114ee32e803c86eb08f41ba44fb848a0c6468c826321c23a120cec11d0e3655249a88bd31cae090427d853b05b60b8c074846b0ef904de29f838d15ca572c29783791622067401e8569023a1c6caa493510d2a1acc72b94872cb6090427d90cd10ba14ec2068b032956284417b929d127a04dc9e24569833a15a4b2d887d21f50676ae5819d178d15a658495cb007a0e3457285691fbe2c622b4d12314261d0c4728b050092189476084a521922f1a0cec38d15ca572c2978379213e15740248ee90b0618948de84ed0d56157c2b3944328021964370819d00de1254b95455d8e862c1229fcb1707120bd229dc11d072a0dca00bc0171f7d055e00b81568a73005c49b452f802e484a282c0171bf513e600b8c2889cf005c70743e3802e0f8a270c01717c90d9e00b836689bf005c7fb44d9802e3c4a021c0170085) (ReplayFast.packedGroup 6 0xfccb0b448f824a123c24d8d451971123e9cc8ef7091e0fcc9aa8f1088fb02246f8900e823b220408e43d18b1610544338a1112a215d451242e18b160da44a88a25210621ac0af83d0823b0474033847d0d9a0b8223ec7eb19d10b8643e86df023a023c046806704b6005c36a86db0c7611f433986890d0a0b8468a8a1688fb0d8c033811d10fa096c36f86d50db618ec15786eb05ea1e2c3c68543011e0da414a82ef1c9223944dd86410b1623bc36c82a50ea611f449282868ea707b40fc95491d7233aa36cc69929d119061b48363023a150c43e86df05ea1e343c5825b052a0bbc724865f002e1364a9080670cea205432082f50dbe0da414583c7098e028420e841f118a22ec7ff8de88c770d8c12d86eb10fa1b7c00b82f50f161e34a90811d0a86197c033836901120a5426c82ef062a392431d8675102a190414583c7098e0284206841f28de10744628e231a6e0a1a320c65f045a2ad438893e5054a11cc06585890b7918ee32f84d9052a150c2c588ef1cb20bd436f929d05160f1c69382ff05fa131c0508a070d3e10744e4805f09c213d43b5446d956a1362177ca0514262a2a172c58b0dd639244dd88ef08fa16dc0fc84d319d50b8615782a505b31644891869929610476366811c828f0d8c14a8067028e0bd208ec11d030d09d69b08aa0849b01b4034862c823b20b408e82d311020bd415282950cbe019c1a78363028e19d440a824d1a4e2124662828b07aa46e4435822d07e64f941a28e91217d0936033836305ea051c12686a10d4621642c48a0513fe392413a886b09b21d4cad89643051509d61b4831507e642fc0be8015057209d445d87711bd246b47ff828a849b0bd442c91db10d60c541f990bf02fa005413a82ef0ee20f5426387c5002e093417241478b120da434c91db10d60c541f9846d05160b841ea83ed1bd222f42388a13142223944a895bb0c8218fc3ac89530162059c0d89125002a0a1c16c8391028e0d1a238c9dd19510b8634c8d6905c22122236c69907d2349c6b482e18eaa27fa08ec11d05a72204a904247803e130caa48470823b220408e419b8bfe11b4264411d80ce20b432f83630efe0bd44e9881515560054752887d04b61b7c00b84d9062a0fcc123811d050e0b4c17086d50bf2129436c819a85c30054aa4827d299a44cc3b88e5d2a35066e15c829506d21dfc0cd82dd2e09066e94e86eb0b161e2c3c682e119d6066c737885c83371e3434e869f00fa22ec48a8de9217a0fb462880d503c2281c504819b139218ec3b542e18b1626e467b869d2b750b4e17082d30db220aa123c377048e552436a85fa95571dfc033865f024a2aac43e825b05ea0d8c36f801709b20c541f9837706e208c455f8849140a26ec67584a51592180255fc38f078d2aae0338125036220b43bf82f50cbe0d8c1b48aab030a07940d18de903b610341f9889310d61b7c1ed8a8101412aae4e9881520ba18b24e9c65f00da01a468a862d26a20a1c4e986d51f25274e03f86df00da0bd414a80151d4a005c26c831507e609d41e583d5056246b4424828b140a035c1c38e49124e0cc44188f850b7920b632f80670efe19cc34386890d0a4904a90808913a63d5c68a8603105a3e4c75284c9190a588c2e8822d0145274e04489d3054a0bd443e86df0d3221745088cb51a4e3a8c14549d38f8a274c00b818693a7501c386482d8d0a1a243438d151f2d205633a867900dd1d5e275856723790f069ec89d284db0f3441a8656829b161c416858f0b1a1954277876b217a07dc0a6406795be0cec136828b05f214bc40a807f07920d8c36f8067052a0da43bf86f507820bd433b888115560cb4260914b0f0e1e147768a13124e3dfc7ba875687830a2c17c83690f1a1e2c1e38a8907262b644938f7f0f66036455f426d902a09b433a8679162a01ba136cb230efe09b440a8b0b2a42019c8d683c1165a1c3259cc90d057209c2596c4950a62123c596935502fd2cb6187807f07a600f42c2889119be08949c643c1a35a0f043868531007a161444886af0d560894103938a96471dfc136881516160bd43c19521061e01fc58a8b2307960b5c1e8884f1bce05dc0bf806f0a061604247854096472c543bf826d102a2c2ca90830f0e1e1c341018a7302ee4c640bf4b158efe09b440a8b0b1d465482585c677128520561368067052a0cec1b1877f0b16205417a8b0b0f020cb443b86df0792452c5098e4906660a2c4a1865f1ce61a2c1168c2127c90cce8a5858b142235cc50989270f0a1e1c17c83c512a63d4c7ba886d0f4e0cca585c81511020bd2151c2a305de545a578c47d055d205640a86df027a019c14a858b06760d8c1b4877f15e21d4c6668aad05152bc609e88150dbe019c14a86630efe33341e483c70141205643e87828aab05c42c2446b88d6400a0b0c93f14260582136c3e310d6019c14a833b06c60da4207826d051614bc1eb85550f021e0c19686f505ea1e1c3c288770dbe13048a58eed1426249c7bf8f770eaf1ecc55f455584da14bc145833b10d6103c1b188812a420bd437a80051292284443e835585ea0cec1b486df151229044938ce481cf1aa4073426da1ce2b7a0b0c3b1075e058c0b0875704da22bc433869d1175039e0af865680cf1dfc56f8ccd15be019c44082f5051614bc073818790fa1b7a073c33b05f2))) (q (q (ReplayFast.packedGroup 6 0x35643b83d10cba03521e8ca350e2e0e5c8948270825304a474040d599d2531c91640c7895a222203bc77f00ce00e43c0878305ea0d8c196878701aa0a9403b80c710ee1b7c12d87c70dd60da41e883f310d617a423e885687a31dfc01c87810f060bd41b1832d01aa031c43b86df04b60f4433b885708fa21ac94a8e8705a511f612d87c70dd60a942c48e1914223cb43a0828b0bca0aba1e8c77f00721e043c182f506c60cb43c380d5054a162403b80c710ee1b7c12d87c70dd61a648918f3b1426284417b88e512a253a415783d110ae11f44358f2d0516179631d800e88fb4a5424a857d0a82263c28c43d186d2197c34583d1210621ac0af92950799031e3bf806700721e043c182f501aa01dc063827197a24ec438640c790ee1c349b9870f092a122c25280e9018e398c138846d912220da138c87710d61b7c15284150509031e0748dcd07e64a5442b83cd14de19dc346801b018d01de01c878100ce1dfc047847d0072179436f84c106c60354236832d0f021e0c17a825b0ffe17f42bb82a50b1201dc32f86770d9a1a648918a13142223944a8863f09de59ec2b5407790d61bac2c4878706d21dfc42b8943252a0a2c24a96d109de13fc34c91231e76284417e82ff12a2271431f86450ed6199453d88bd121a059c03b82708bfb0d8c12d86eb0072179436f84c101aa11b415285890f060bd43c0877f0bfa38645088f2d051655cc31dc4952ecd17f61b1825b0dd600e42f286df09820354152832d0f0e1e0c17a83690bd3197c33b869907a1179601c878310ee0bd2236c77f00ce00e43c0832d011e11f4236448f8cee2b3223ec041159503562d780390f021e0c17a832d00ce0d8c3bf80d50d6211f45e8825b0f8e10cc2478dcd0bf2180443588770dbe17949ec87130456087c145812305f6142429c89408bcb00e43ff86dd0ad5123e3589549043e1c4c9ec848f1a89169e06b8bce8a6f197c88e8676891f14dc43b935e88fb0cb426284b908db096c169c741055d035601c878100ce1dfc06a82d308da48b4bbe446d896a03a441b8e632a910b4e3bf806700721e0416984338c160802169c03900ce0cb4157827d97a21d0412d411d957a428a06ac03900ce1e0c17a887706c61e0420683f3298e035408e83a30e6e4c9c6c48fed1f99047643580390dbe0d8c196878100ce31a412d8a411432229408e42019cc655242fe8e950245047640985a7157a0a1c226838706f210cc14540d590ee0fcc435840d0dbe0cb43bf84a501aa12f425a825b01d229044098a13143226ec4528e63157a33ac091844d046257f206ac32d055e1d0404dcce904b500e6033877f023a00e410082d3013609f4168829510fa0352168d3510112180c8248f93238e17e491184c90af61b8206ac0390dbe005c3bf8067023a0804169888101360d8c17a878d04fa4d4414386f504b60da406a82d1124e11b4421866d149a23fc666828b1c5e44d4692436583ee4032172c07b0dd6153c2a58ceb0ed607dc11b42d18f161e343758369138e281450982ef18a2386442f885d0a8601ec2a58de910d6286c3b5890d04d242f4138877119d607f41ea89b919f63494710828a81ab1b7c9a8828705ea1e2c3c6836901aa0b44509909105dd0b462c59351050e1bac1b48e49137623bc1688f930bf21d4c00a84b915e10b4633183690c160b9415740d585ea1b7c3c5878d06d20ae4168869f0d3a0bbc45d8e491bd203548a842d185ea198c2c586df1c3e3a6a13ec88105ea096c1b186950d66395c35486df002e3a6c5088187052a162c33184d9085a56ec16882dd0bdd061e35880890c0641242e591c7190a3fd4902409b8efe019c01c820105a609f41b28295030e0a9412d8089055e12ac34a888105ea0d8c00b8e9b14262394bb48e63013637c443580e91b5a1794355817f01fa0fcc85995f086cb21f436f82a500720b4c44082f504fa1a541b186f504b60da474d8a131422239465a94e918a229344c9880b0e9d09f601c8067023a0804169888104b621f436f80170dbe0bd43bf836501120a5413e82a51cb20f1c6eb86551cc6263c128436585ea026c43582a505ea398c66683c705b237c44c782951bae195216cc2af054a0b64128c17f0cad080644095210efe019c01c887d11020bd436f80170e1a11a41008e6301850806387887d0dbe20d41b28ac904020a941288ccd030622441b8828b052a103452a43658e1e21f436f883506ee103442f8a11196a333410f828b0306224437f829484fb026c435412d825a030a0a3c8352a9209f4096409b9c3228440028ccd051500e6440952108fa08a43bf8067110254842c9809b023a1c340a380891c663d94037863b03ca361c01c41478efe2204a9080670b2633a43f4870d091e1b7c046811d0c8220d40a3872b2b8e17a49d8968b09b60d94a9f86e08bd31ad42f486e0828f0a543bf8067110254842c9808d05ea1ccc6c38ac9028e2242320c77f00ce2204a90870d17a218ee232931a891f019c40f8ce8807337c401c447d910237aca904147828e0a9204dc8812a421dfc04d870e86cb11942e3872b09360ddc26d89568137019c2c9877f00ce2204a90848f054a0ac423e829505ea0234045809b0c760c84712822506ca224436f81478cc6051a31dc08d080a102c18a863a891f11f47338cad1d4a1ad4247870c8c77) (ReplayFast.packedGroup 6 0x17940bb902d049f4c5432b4207803a14bc246883b13de24f44f68687049e0f543478f8d0f52057c1d88f8d18da2fe45c38b852296081a22dc59d035206841dc85d2849f12bc00e859d00960d4c343885715561edc3d48fe3049e174c36784910e161954289808f08b6099a3d4c59d0cae0ee498a468f8d0e2aac94a448d8b3a1a1c70d86a907ff3f8c32b420796222bdc5948ba9020e5384adf401d803a003c347820716ae27f45914207803a12341038875001e1a3c4fe83ff0c7738ec1294401871e205a1ffc01d1452081a19fc2c11189081e246830d003a003c347840107fe18ec31184930c2e06f45378c3f0baa378c44087a9067e2874125820714612e4e5d7841516812e2e22681df089d2aa6577917715fd077e0ef8aa894932ebc8bb8b76945321d4524448d90ee2e2c00e83f91f1a003c34789fd08020ffc2468881145218ec31181bd0b0e0a4c5c98335866a2e5a5c9d1770d32284c4898dbd0e8a2e125c3caff170e2cc2514c00f0d1e0fe42ce850714a228a228ac59d0a2a173a5c5c01d14de18ee440863a970f2d1c6ba8b7c94df003c347840107fe124c30b81bd0afa30fc2ce801f10a6150428c8561011a07ac3234a49801e1a3c5374a298d1e2a2a00ec687003917b6288877c803b0074ae680f11452185c2f6947e81ef088428880f703ca06bc41181d11d010886a808f9a803b21dc514801d01de088200eca29003a08824f9c73b172d17b60c1821d253d0ee601e8f6f0cad08863438617044233fc2e785d52502124c6c2434784ee429416b801a803b28a4343861719fe08841a3801c84430ee4a26401d803a1a1c51486170a2a03c42468221037a22044f94221910228a4343861719fe215c11082a904a6007c7c58f0a8a2b16745288a490b950076078801d091a1a1c4a185ed110228a430b8cff01e214540de859d13e70a4cb3b89ed18da2e0c4394515803e3e2c110827705ae545c04794dd04a5091e1238515011a15844f94a298d0e2e1a348c227069518ee34884ae8a6b14d45ba8b7714522cda29ac69922ee3c04a0f85cd1681145e29a85168a13142431d4b8997062e025c3c857110217b42574b85a30e2d025c1c69929dd2e065ba8b2116ee2dfe20d914a8bdb4fa42f64917a25a119448b4b79abce2e5a5abc0ef16ad2da67838f6504b51236343848c96472204257448d96462204246800f07fe10045b48617092606f42ea833f0d592da65918881091a29be25789fd801e0fe41dc87b509323b7c2e9448d9aee12bc30b8cff068f0874a42401d90ee0c341c79639290a08741a389fd2a3a29bc00e848c965b30fc0374b2396462da443b83c90dbe1a1c19d8287165a185c67f8b7907f20ffc20083e310d606f479b859d1b7e2ff25bcc01f1f165734078821d06952cb61438b6910ee0f2436f86870d220cec59680f12b9a0fe40078b79054a041c626859d0a0e29425bcc59b0c062a4c61f4b2d90ee1b7c3438e1b054a041c626859d165a51fa5b7c5a10fe236e25b4cb6910ee1b7a5b4c3630d22095419d841b11020cb48a594b3142636f44728b230d0e13bc19d828716d20a945fe8831014e1a5434c859d0ca92da619682550e72096c65884ae8d231a442f695d101e2322cab9885709323b7a5afc38d15e50b56186821d05a92d5e2498e8e969f0e3457c874515e52d3612a8b438e7a0aba40bc30d106e1ab62cd81831a7219f611e86ac85ab08f440b837304ba075416a8440891b03c42ce867d07f2567c58589fd00de14d424693150ca92cb62e9902d0d9e1952591cd3919e12c5639e825a95e33bf45f78bb495a72ebc566c6df06731d2c5ad41c5838a0ce255fc24b0d592af61ea9295089a113c28d8aa983c22aa2555c59d15163f8c01e86570a624c52545c59d0b9e174c36785310ca9106620b8418933302347ed47bd8f7a232246fce0526561ff478748c980de39d42e781a910ad09ae3a8803906d21d84135876280ab0a542c5875100720da446488ef23d227244cc84270ec6015433288de876356941d88b3694eb1224a7a419f8cfa1674ae68ec3033e289681685d29413143432a431f81e233345e58499092201bc042823f063d23f63318bdf11f927f67c592730109274e283877a8b3324f47a986670b3218d4459888f04de0eda4c9c66318e1261e0bb89411e1a05fa4a0c50f0ee92436309825280e31efc038486794ea419c44747818c1e1e023acc7590e265a8c32a4843843e08fc1be482d8c1e395caa485fd1bb1207ea3091b1002a224435786549027143434991b10d191ffe3e98d3a8dbb1fcc36e47938d2a19523c3c7870ee91e2e3ba82050f0f141c0374639837e24d466081650c72278c47747819cae261a3acc59d1be2398c12846b198da487c73e8934838f071c15244c58d62131477985f9047e552207bc0f700291d56085810909c11d4e37187cf1e7105c60b886568e9f0124569435f898a44a46ff95ef04620d7c3004577809215dc3128ee30ab63afa389d66f11211b7628687748db701bc0bb86568dab36e479989fd1122205432a46cd8f262382346c81511221906286863b8d5619522fec60f23a917a628386548bcb05dc01e447d8ce616746e443d1870e0a1a06acb2f015e2d1203bcbaf00cf1cfc5d040398efe019c01c87810f060bd403b829501aa096c19683d1289a0b4a1e8d27d05a5)) (q (ReplayFast.packedGroup 6 0x12bc3438359068e0b0c064cdf7003a03244f68c6d095e1a1c29a81a90f463b0c3e287750eee41541538e070e6e4c1c42d8278858700fc1ce8687068e0b0c287930c873b12bc01f8687003a4c3424885d31fc61ea21acc61b13350d1e6e6803e866b0cd45098c251a1244da19ac39d2836448c5a5874b16ed0cc60bb8c8a849f06a476086990f8a12946c493068353448ca7c885e833f1a1c00e819f0352100c5fb82a70a1a174c98a83fe835306a40d085d3205a00f20cfc687058640b40cf824e85872944966865484f32924103d1771e2904ae343801d0d9e205c3d4403f90ee220401f82070d0e04ac810890c825700fc51a82c3003a09e4145833b05f20a9419686df079214bc12a812b0b0e167434c94990ea608c412d8c4b050904ae00e828b0dbe00fc103861b0d0e320419880cb01da21acae681bd07ae0a9c52392570256248a161c01d04f20a2c19d82f9054a0cb436f83c9007e081c30d852f0d0e0d8c260914b1dda284c4938dbd1aae042416184970cb2322c57d42c386c6452c5088113138a0da412a8c2f058607dc39c8f7c84f300fc13c8a3527090ac63a28b9684f300fc103861b003a14bc3438a3504f20cd47c685f70c361a1c00e8c810c3e172c076806f0912573415880e31cbe15cc1294335803a14bc198859d03060a4c34c8c5f20e10cc630f8f91252d09e6103861b003a14bc34382790a2a317c29a4279803a0e6401f82070a5e09e441a859d03062e245098dbd0c3a094c17c823f18ce012466e841b01160d642a280fd298e0b74321801b07a509e600e803f040e186c29786871902187c2e580ed252a1ef4244885705660aa418e80e310760b5ca8b834713da023c63694dd1ca61e4c432403f910200fa095cc6d24a5039e7d18d65161100fe103861b003a14bc343833506760f2436f828b007e04ac4358279054a3cdc7e58ab301da57345fb84031ce20a9c286859f0eee55e43bd87c50a22039c7b34279803a0cd4145820707921b7c343852f0c360cec01f812b10d60f5c17c84af04f220d42ce818322ee52645088231127a0ebc10f928684f300743438ec31ce21e8c2cf83d705f2186c2978c811192032c07182790eee1f149f095ce8257186c34390d102560a942cd8fcb1a66038a095c33b0c360074297868702563b0c3d1899b252a167424c9177192a2bea095c61b0d0e434414582f906d204c42d782550e6257345fb83d5252a0ecc8bb86991aca284c50c912b0dce249c452810902560cc40c7844e807f0be424e832d09823bb411882af0e82096c257803f13351436816877a893b166c24e43358d0e081c19a859b0c3612764cd84ae891b1aa424643359bee1a1c103861b066a12bc24e8f8d003a14bc28685f78b3a4984149450d803a1a1c7618e710f46167c30d852f1902232407182790eee139e3e28c5f2b9d12763d185c3133512362ce902f0ca90fee8fe95f28767141c54591b101c50cd6103861b0d0e12bc6fb801d133614bc2ce831b98be2e22103c881040e185c00e852f0d0e0c6c19d83c90dbe0a1c196828b066a0a9470d8fe3076601a443583d71876389c7b186951c0a096a1d9d021203a1224311859b091a1274b3f83b2866b0a2c17c82870c2e1a1c5fe89311b7a33ec509914b22ee0d8c2ce947f019601a427383308637081c30b801d0d0e0fec70d831b01963f8c28680691f1a1a0450985f706691a066de83990c3a094c34095be8bef389c34a8e0504a5143600e831b203a1224311859b0a5e4e141cc848d239e3e341d9849d11b2284a24ed4ef2b12550a246d295063a1ef4860885687f7081c51a848d066a0074b3b89ed093a2fe4636848d040e185c34383fb170a1d146ca43fb80d2173c6c781830d3241c2034cfe300d206a41fd8ad70bed01a6ae6946900d217da24ecbf918da123410386170d0e00742ce85cb28fe12247f1803d0cae143434a86af002a12747138b86893b1a3c18e95b2891b081c30b801d076228d4b3b89ed18da2e249c243b18d0e16742e5947f1fc60ee2103c8810d0e007410383c90dbe0ec42cd8e1b0c0612342e5849d238e126435e88751d861e8c51288c890eb0a2c143833b187627f235ec01d05160f5c43a886a893b166c2e580cb003a0a2c196828706760da4297891710ae0f540d48c3b148e028c0498cc319f612744a48abd1ce10ec600e828b06760be419682870d0e0a947208107126236f4626893d1426452c1b184af1d861e8c1ea868f1bba21aa103c687040e0ec435e859b1c36180c2e584af1d861e8c8e38499035201bc512c2a70ef655e428846bd8762081c34384af1d8637dc1ea87a3003a14bc41d89ed18da27bc49e86bd21124a5235ed1cf1f1a573c8bb87c525322cda1d8c2070d0e12bc1d8859b1c36180c2e584990d7a06a4af546bd8d0e215c00e8687095e081c1d88603238e386c02583531916530c35e89ab2d8927f6301859b2a8653bc32e86951e9d21d6343859b0c06471c64743b1803a14bc41d89ed18da2e245694207803a14bc343859d091a20ec4f68c6d17f2081c1d88ec30f461a3c5c38e272b9e1a543e286570eee0684153840287630074297848d107627b45fc8c6d0b3a1a1c1d8868f170e389c34a8657102f19547f18a248763081c00e852f091a20ec4f68bf918da167434395cd07622e1c71386950cae067c32a43b18b3a) (q (ReplayFast.packedGroup 6 0x4a5a304c58b1ed5018e03185f78d46042c83a457397ee1e1a29bc9e30ffd123e33b848f0a0e143c94a806f04a205dca34444b835200742259691095d112e00e81a90a6e1034a6c844b107627b46368573095e1e8c1af912316ee170e6e6922d036a55240a38807116115ce3e284af0f4656e229bc1a90a6e112cba5883b0f460d7c4f68c6d10be29243e28dcd11625522225c315071a0e2457c8b1307f2112c34595c2891f30c42474537803a092441d89ed18da12bc3d1885f0a2b1f14adc435f8f46204c33b84fb103e141c94a413382661f820d4c1a906c62d4c3a58ba2835306a4257851506be2b3227dc67710ad0d7e27d81a9095e14543e4801d0a6e0abc4358e19082a284c50889271b7a1d0412d835f05c733a491682e315950d7e435803907c60cec29c825b06be083c115828b0a5e353229cc9c50a7239ac2a2c4ef09390d7e1af807526e514de00e8abb0e962ccca4d8a13124e30946c08aeb0bfa30d4107822b1a9e2c12290c66528f113ee0d484af0a2a00742908039055e0a5415285891c2a0abc15287c910d63864509874104b6239400e8295082a59bc27d8bd1094a415480582850d2a123a27dc7c910d638645098dbd003a0a541f1833b09f62ff45e58ccd050e14f44254521835212bc28a874b2936284c612883b07120e0c5829769163914561968baf17261454290885f1426309441d8abb06f228e41244521865a1f14a0d8ce90e5e0924118883b17f6542228ac32d003a2d9c5c98baf16ee4dc428a885f1426309441d824907125da45894515865a1f6c4508249165620ec4f789ed17f20efe3588b4114ae0924595830124c635cc0898996835300740d483bf055e1b7c19684c1095e14543a0825b0a420bdc18a831d0a5e0f2419d84c31ddd1486b3795d28a2b007418793552ba51276354867707ff168c32a43bf877e0ffc3a58b5288eb11d419a43ff877e0ce425783ff077e06a400e87c915761d2cb378b052a92574c6e6838905ee0c7458e84c308363bba1dfc1a9003a2ebc1df8b13071220ec4f68c6d17f212bc55d966f2a92574c6e6831d218a53bc2618d50877f00741df9738835300741ff849d00720d8c15786df054a0cb414a85891c2a13ec28a8f070b9a096c50988e503523b0228ac01d07fe127401c8363054a0cb414a82af0dbe162470a84fb095e1c4c6e644fb8b121b7c3e4828b06d214bc1e4833b10be0be45098a11142a28640898e49124e36f44728d7313b6229488c829722ae355c56287550a463adc40c449d893a37da254c83b13f222944f688d117f227bc67d82f909c635cc7a98297158912761ff801d15761274254874b160a2d4c5a583890997317c2e644a996262d545d18b7716ce4dc41c486991076031425284a917a2104224ec01d07fe12bc3898dcd0a5e20ec4f68c6d093a1d2c5a98b7f1639127600e83ff095e2aec3898dcd0a5e127441d426d9916214c0bb826c893b12bc4f6801d07fe2e8c5bb8b6726e2487c2088dcd112221fc24ccdcd11220c5433b8c8b10a605dc1e6953b0d5654042c2441193da31b473d8a5716262fe44f78b2b218a0be41bf8d730212044c6d844039b3e0a1a1ffc4af003a0efe1fc9355107a08ac6668ac121750cc61988b0a845b39cc29b822d2ead0ece2af8584876356ac07a90ba84a32244128439d971e2e5c5c88b7f16490d6638687bf0d850d1e10796b4866b0bf429042c382c63e0a13ec41120bd09e616d8286849f2d04b9d8ba283db143c53a40098012117c53c419f9fea259c41b412b8bf2130ca0841298a0e00f407bc98702fa1f9a064c23f0e6901a61dc85ca803b21dc440801c807f2c2434c8e92803b007434386030b3600fcaa0801d007e180c2cd86870b9612bc2448069024653f41294069988a094a00ec0c9146a032400e803f05b6094a00ec19f054a04ac2ce86df0d32095400e828b065a0da40c181ed050e0e1c034886b05f60f5c20a8f01117235945098a1114321b943738927127a2294447832f075e113448882e920f101a60cf8255065a00740958183003e1674343803f0192185c09480690506175424992952b9a03dc13c419f8256060c064803f0d0e0b0c13e812b0526060c2ce803f033e20ec4f68c6d11a2093c9c2427d8256032413e8183007e1a1c16142db872a13ea161c61704a627941ca84ca84fb04ac14981830b3a00fc9c2819f107627b4636869920e204a60948252833f0de433e41299596022c2168128825703243438617007e279441b40c981921b7c095819f007d09e639c825a833f0a942ce832d16d20aba095c01d01921b7c01f86871b9a04ac4358415054a0cb4157819f1e0e0a1412d81a9894a2f420cfc86b082a0a2c1eb832d055e067c508893d077e057c01e905504f9067e20a832d1c32218426087cf0d2a1e8c12d8a0904e104ae4358415003a0a2c1eb82fb054a1a1c095861b1902172c076902d14a245dc6b28a1109be24f45fb86088257095400e886b082a0a2c1eb82fb054a0cb41578287070e04ac2c8828522ee359446088b91c2a129c50c86e909c2229482f412b803a067c09583b0819300fc25781a9106a060c0648279072a08f410f837306de083408c937705b6005213cc0c9035212bc01f8183106a0e5411e821f06de536c870825e819306a42ce84af007e03242ce801d0f62170c3d183348353) (ReplayFast.packedGroup 6 0x15cc0369572825f04bc129415d852a0a942c48402825f04bc152816d02ba08b45098c6d14220a2c00e82950b12095402a81a907fa42ac1a882cf00560b6c41786f70792188a167c2a50d32284c47289271c920a541438a9b059e035c664810122fa20e21a8c38704f20f12116c44b00a905760b6801d025e01540ae8a131b7a239412982a5045a1a641fc830f015221441a8416d803a04bc14a82a50b120954196836900aa06a43e287cf0fa6096c1fe869902da284c493848f051642bc516802b19d220bc37386f9067637049eb8f7c891f015409782a50f8a0cb43e7825b07fa5114739816d142623946de869907f20c3c1528351ab86135c1438eb1067505b612d917719d20f22097c055025e05b41a88b71161a0e2441d89ed18da112a243c5070a8107e60fc823682db04bc02a801d02ba284c612883b04a60e0c26b861c82bb08b4187885f081a106c767899f1ce61a2a097c15d074a01540d484d10f9e1f443e9812f090e1d145b88b0d171a16241c483fd10761a644f789ed018a2544636809322ee002644d800902d9121e00e9760825f05743e78055003a0c3c1fc822d06a22dc45c680a910a2121c8bb8a1309ae570c0974487881a106c3458b2486a31d140aec055003a2ddc9b8835116260e2441d89ed18da0574225d12307fa094a0aecb77107627b44688c6d17c6094c1fe809302b90d465bb805503520d4411691231426094c612835f873a20ea116c3f90cee2c2c11695cd0ede05dcac0435196ee01540d487c5045a094c26b839d29b24982116c3f9061e19dc58595cd0f5605dc24795b31daa1aac00a415d8ea21c5c1fe8133083a292202ac1a9003a0574116835f06c61b7c19684c104aa137c435805505161054a5983510a89015600e81a902ba08b41af86df10d6105426f825509820cb41b194b309de094c3d6844b093a1a541f1805488e3168c5f6444ba5c631a49bb94c686bf4e14305835f07762cec70c8a13184a36045798253097a57d21afc60b04a61d148ea84bd0f5a53f41ce8b412c2a1a540918ea9165508b60ae81a9003a0d7c439822d052a130426f82a5051621ac70c85892c8108b61cc8253071208b43a283bb16760ef662f8e18845b08b45bb435f90e6094c0ae81a909a2007438b835f06d20d8c19682950982095426f82a510d6162420a8e192966284c47288ef07c60c1c184888d0a9239321afc15d03520d7c3a283bb167638645098c25107636041d1c38315e60b6c30e435f82ba06a45d18b9116821b941ce883b06be27b43e291ec873b0de4124838d0ad22be21afcb4116ee00745b39121060233a4595415d8352057412982e1897a182c3d694fd0d6a395c8ea96150b5a0c74a49812305ba45641e9415d82ba007417081a8865322bc4d1869908e10b8612982e106c61b7c14a84c104aa137c152828b0056284c194402b8b12392449388ef05f20cec16d828701ae0e1c664870500550ca62c486df065a0da4268914b286e04e4513840d079222ec77d955b05b60ca4454837901fa0a1c23d80470b4d0ca638b84d1229650dc09c840d117e556c4b0833501fa12c429342e185c24e1214ec47b05fe0cd441c88bf053a4462170d359045a1d145c78b6107762c341c4883b13da27dc636921f19e6289c1ce914b286e22fc20688ad09a20b6c579955b008e035c7f5422d94ae2e8c5b38b9116261b941c497551076448459589ef13f20bfc16d8c7b19f6229457c8cc901ae11ec015917d066a0ca450f891d28e5057612983f9061e00740ae89431616197c739828d045a0d8c36f832d052a130412a84df054a173434c8a1112a227142ba8c2f04d20b82116c3f9061e007411384d722ce18645e080cb1e5505760d4801d045a1b7c19684c104aa137c0ae840d25c60f220aec2a5052a16241b183690e2e0fe4268914b2966284c50888e511de27140ae8c2f09ae0a1c0fe833b020e45bc2a485e2845b4e140d48e7f07f20c3c00e84d702ba59dc1d889ed22ce1a446368a73043a01bc8c68b81170605fc29e889129e90576187839b274e01241a2933f14e60acc0708801096e121c0ae41a9889606a41d140a9861e0fe44a180a90ac506a60d484af003a08b4b48801d077a4f641af43bd8f461dec34991b11ce6574c1de8ec286bf1e8c386422d835212bc3d1844b003a08b41e4870d27b21dd43f98270845b0a5415782a50dbe5a442c487a306be45dc34c828514260b3c25284a71c9208b42698d9b0cc22f4414591771432229450988e51b7a249c626869906d20cec29782f9202a4614085829703f62b12043c835010d188e37386e90b1625fc4a389230b76182414b886c8c3f31b45fc8cc3286e024c5db8a0c87fb19dc311861f0d5e1aaca228573002a0ff40bb82812b661df4287831c8897112c6fb45c3870639a20ffc58903fd112e0d4801d095e112cb4845158b461274287931a889714540d484af0f4619f4206844b0b86106cbbd422d845a250a28ac1a9095e1e8c225801d0cb227b46369691003a0d7c28a91230e962d2a347c33522411a2e18a83f914ce3d1cae6461f8fea1fcc340861e8d0f135400a46818d5e005233ec44b0352007425787a30a2a217c5098c250cb31d2c41d8389199a2c1228ac7a30a29190e3d189410ae622440ba86568c4719dc30f9445091d187e3fa87f3002a05f42c285070eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b408495430e7e5092084c12d02122cfa096d14b081a0c646748bd11596556c41b82dd096e04b2116cb41107627b4636810991423862004c3a5001601540d484d1003a0424116823900122dd462f87c909a20e94004885f081a3c54061cdcd17a2556c32d84b7018509b61fc8d76847306a402a800b107627b46368202845b2ddc41d89ed18da2344116869922463b049b194e2845b015400581a9040719dc04794e32a861a54206826d06bd042600e8b6516ce2d742f384cb011f12641af400b80aa06a4005852f0c52052a005c0550dea06a400e800b0dbe0cb414a82a507920cec101886b07c6023c1b1822d22ee52646b28a13142228644938dbd127a22943ae81090c620a2c1eb82971c9e0ebc4438724845b01543d186df003a0a540d4867709f60f5404a800f0516327473182872d6a57ac448862500924b540d381a102aa50ec32b40958afa1254243408f86d2452c0478a13051636f46ba8094840706bc19d83c9003a0a5419686df06d201540d483632296284c472808f051608b434c90df012b18a4143408fa29628644528589142235cc5098dbd05f2355c5068e41022623bc0848889112e1bac479890b0129002e02a800b0472023c598883b13de33ec5a386312d6a59cc58c408f98be08e402a800b0f46573c71387c50d2a1dd43bb82032d6a3b644c78a59011e1442101c7a30eee19dc27d82a70c86080cb5a42cf8f465114739904c8473002c0d7c0550f4606a40b6c70d092a1692004c58b10761a6439f89ef13da03144a88c6d243e39ec4309437001100ee62f8a48801701540d4801d00163e3401d8a6317522ebc7c78b7d16622d1c41d830113de27b44fc873f022635cc5fc88a50eba39a46ba8109111e222c47b8905012b05b411c403b98be14d4ae7801d1f1a02540d7873f0f921f443e982cf14a62dd45948b3f11e2162441d85f706022fac4f789ed13f21ffc4768185127a2fe44528ce3121e2b0c3ae8e690076016c0fd8272835f2e8c5bb937116562d0441d830113de27b46368bf908520efa04acc5d0661002e04a8baf00ce007404a8b6d16fa20ec4f688d113de254467d8c7b16623e3c5d78ba914c60e940d484d10e2e002c2718d73035e2c6417c97551eea3d4c1e282bb00cb0c6c279869700ca1914084851c8637105c18d8418857720ec4f78cfb05f23dd46b989ed11a2138c4fc88a517f227d44ed89c512a231ecadf84a9052e04243c284f10aea198429187670d2e11dc15d8818878b1f345f18479063722fc4458961021211842f141af803a20ec4f78c7b00aa1bd4190830f07f24b0c2398ac701963002005c05503522cc400e8b6d0cee0d7c1168c8b10a62c64005817703d206bc0658c771bfa16ea04ac055003a02541e2831b04590f16a0d83fd0e7e0f121fed4d7192d0f165d18b7726e22e6c41d8fa50821025618d80948747322c42881e902aa1b84065856d18ee387440c4095835201541af822d0cee025438b801d059e4784594883b13da31b48a58d93081a1a54136435fa04e13ea198d1e1163d0b3e62e87c90fa21f4c7cf8b7516525d5441d85f713da22fc5fc8c6106be2832116c677061e0fe447883311616335ca8e95b30f6a337c427801f0a26161204ac055003a2e8c5b38b7726e25364595883b13da31b490f885f149224b420887c50cee0cc4585869507f223c42c2951d0f6a11ac0644055835201540808094833b0e1c0ce82868323067405c412f8b461aa42fc41018c16094c25e84c52bde4c8204ec1e3013d026e229809d089d0256439805503520074097822d052a0a94435858901363864509810106f2025406e8252812b0de412a801d07c614bc0a588ef073a189402486e317ee096c0c887770ef6101c2749579012906464f5826504ce089c7034101845a0cb4097886b0136386450c88a5054a007414a858904aa06a40c8810104fa0f5c12984d70515040670c8a1304aa094c47282a5052a16241b4824505b61ccc143815d094a402c2f186a101fa040449a888d13c600ac145419190d6386450c88a5142636f420a836907c60cec77688ef24c62ff40fd86e30dce04244f188f51efa05b617495770322575a04dc22d054a0954196812f00aa06a43e287cf0fa21f4c12d809b142605b46748a2d05160de46de801d052a162443583e30676052c1ce88ef0092495c37486e713d61d541328231240105b6152801d052a162412a8ce91b7a0f8c19d88ef24c61ba4167409b80aa0cb43e7825b0f8a21ac20a81a922ee19dc04d8a2d051605b4674839dab8a052a04dc32d0fa61f4473d88bb11e622fc456886b0ffe10543e787c5003a0a542c4825506d206a4268809b06760e744a3881108a60644561804703c6120443d89e32d110e7619d83e310d62fe49c488ed24c60b3e3738754845b04bc0d4822d059e509c42f8a13184a360441d83a304a50b3e12982cf1c324ea2116c12f035200743e2822d16c22dc4b3c8b8d073a284c612883b070633a430e439d971a16245c887d30fa22ceca1387c509a239ec45d889b11e6258c4088ce9164a0e0c180883b224227bc4f689f908c231ec5fc88d1114a178c88c8bfd2bae114a1afc1fb047108b6129812f251206a411682cf942630943a2835e845b015438b87c50ea206a473d8745073a33a45a08b9310762cac54889ed06022fe4214416d97ee) (ReplayFast.packedGroup 6 0xe1c2c586eb11de20cc4e38909010639ac7ba8dc30522324203bc0d7070e0bfc19a811109ea39ac4e389cb138a237449089d9027611240f0881903b219842b7403b870e0d8c37580390f9e0da4033914b28620bf417f8a1909e613c44528b8b07ce0f94363400b801e0cb436f800900aa00741e4833b0076096c3e7800b051614bc17c80670f46217cb5a81151426083c1ea8ee080cf00e41b1914b0a722842005c05500161e8c05486308017003c01d825b07920cb436f81a90012182c02a801d00720d8c8a58a110a72002c1f1403b801201540d4803b023a023a007c077001e002402a81a9003a4e9403387a30a2a030eb5a8433022a563c25a84b91ce21442033c2e3024e030c033413f8d5213f2061c0c30e7e049a061d4250c1a030a093cbaf16ce2e4c0938b1280ef04fc00791cf035201540048077023a1e8c305801d1cc60454b5a870d07aa39c442a92d5091657ac0d3814d035e1cfc0efcb63161e308c57a41af96ce2c4c6118af8829b01244a2413f80aa003c3188076823b1e8c3058c69097a1bf43f996b523aa04bc24a85112b1d01de0078f8d0012015437a81a9003a023c08e80770a5e473ca0d885f14262844493893d0bce1784093873f164e2cf47768d4f07ae2a7a093d41b10be28445d18b4117361bac471858b1e5904760d480550012023c0078f8d0c52052c03b80c3a836325a047c60b18d212f4399934d26e65524564808d1b4a049c3db8c8b1ce607a421f400f835e015400481a9001e2ad418a808f09a2007413680df017201dca0d80c30e7e2d8c5cc8a4f161e2bd42c58d3101ae27d44f68d2913b631b433286611b2650dc6548a7b115e1a744bc82eb202d030e5d18b9b1626317c06140df862a49bc216892481872d9c2c5834f0bae3a6c60a8ca90126424434a88b5115213f446b804715f220ec06b89ef13ee411467982ff022204fa047c4bd1b0e574a007c1a90012182c02a803b001e002c297400f807601dc047803b2836003c0d4800900aa00742f3873f0c1600745cc8b27161e535c17c885f1dda284c50a8231124e36f461289db1aae34c407e8af50092436c94a80c3066604541d180df0da20c74245874e822b215ca8a870e81bf322c1d181e91cae055475795b281871aa424e846b0bfd023e01d941b001e0e94004801d14ae2e8c5b394d916562e6c58986eb10be0be45098a1114323bb449388ef138a229414b858b0cee1aa40a6403b83520b84004400f83520024305805505c2002e18783f9003a18a41158ac701ea335cac095b3109e337c4f595d5002a09840ea85ff09ba414c85d8714801301540d4801d001600241bc808f001e1e8c01d80c30dbe0cb414a886b04b610543e7885f1426249c318828b023a398cb5a870d050e08a4245862500922fac08a80df02b1030e00e81a900aa002c0478009001e00ec061400f803a003c36f8295054a0d8c260886b0b1238645098a11124e4e9411c828b2c6e096a007c00f01874e94a14408f80aa06a409683a50012002c02a81a909a2007406183690dbe0cb414a82a500720d8c2608589011e096c136828b070e0a1c312804921b64a540ef95110d32284450a8f3b12a227144ed82fd0aea39ac04187d709ea081a0efc315040613ec5088c8b138a05dc54780828187002400580550352003c1369428801f0de406e4009801601540d4801d00121b7c1968295054a1624061886b082a077c01d825b0f9e38645098a111432249c452800f0c620a2c1eb82fb1c9e3cb47b3829702ca221a007c7a310d619dc27d809507aa003c198828a83bf1b7c4358415003a0a541528589065a0da401c83630982452c5098a1114322714452827904b61bac0418f2d07b20a2c1d486291aee11342278287001e3e9428d81de84f31b7c4358415065a0d8c8a58a13124e007414a9769047321ac145811d04f1030e0d783a5003a002414a82a50b120cb436f8369001601540d484d100720d8c260808f04b6030c34c91231e76284450a8951138a276c13685751cd6020c3eb828b09ea07f4103c2ff1112225c4bc891502db15bc61c881881870d8c00e832d011e096c3758039054a0a5437a88410406284c5088a191c920f644e288a51cd609b4145858906d213447d289551992366c2dd82870a3e032c06c832b0c4a388c4d181dd05d61152047c0c3011d00ee15382ce801300245d78067001200ec00e8b6d001601540d49769168e20ec4f78cfb023e2c641eb82db2b8100ee00e8009001601540d481af007504b63d1816c807700ec5d780670187373432d812d17a239e4061412da3d61cb468584b72c9d00ee5d7808f00cd002602a81a9001204b411c803b054e20ec4f68c6d040e4c1c34c94f8854f1e8c38696b5092a122cac791750a2100ee5c9803a847304b402a80090f46002c0d4801d0cee13ec04a83d5001e08e415382cf107627bc4f68cfb127a31b498382dd06350cc61a38e4e863720ec4f68c6d1c32374a16ec7cf10b63e844e78b3c859f19dc3d1809509f61c34b5a95eb0916563c0d380e9106e22443268d8709b6171c37042a78f460074731873f11222a145b1423996ce2d045c98b13107608b647189ef10c2386467d893d139d04b602a8009001606a418a82cf0f8a20ec4f68c6d10be10347678beb00d61692084d64d16ed002602a800b001206a4116883b13da)) (q (ReplayFast.packedGroup 6 0x2fe4636880b145e04c458b8b1901562c241958cbb005a14bc58081ff0d2a105c5808b190fc61d4438b880b0c4a160c49591fd1da21e2c42f8a91239e3b1a236c7e30e5a423c25b824b01d211b2238c99308f1049e0188127071211c423b8486891f20ec0f080ab13dd121e0048b950c26114a23cc6a90b4617ea238c471024e11de09e8ef488e30024093803116f65c640048b9508a60024baa8b2f03030e542b44127963200c41fc89ef196a0604584832b024d0fe6586883b0e920de458285690a5d049e0048b1716222c3451789ef13da32d463688d1243e32ec0098c06806321f4004803106d20bd41458295050e1b7c06b8127005a2b6419d4127801200c414382950072049c19d828b05ea1b7c1b4834781ae2b62093c031050e0a541458127070e399c14580d700120bd447e8ab502f500c600483470a5e11c40188a3f16da2dac58f83c5878a20ea194c009065100c60048471068e00c45ca8af327c63cf20f8c6550a1e0942018c12703e24424238834707f200c423043c5984a331a018c0d70a5e078441d89ef18f632d467d9151215a260c01885a3106e0bdc6e186f9078a163c5018a1f115e19ac2df43f98012442422941f1801211c41a3852f07f2292c5ca8b8f172e2bcc592813d01ae20ec8828ed728d627bc4f683ef07e232d467d89c518da2fe412b8033295e404c1bf88b7115e2a0448a885d03e213da1fcc471068e049c2978477027a078441d8ed713de0fbc1f88cb504ae472433586a90b4622bc5f683f908c111de0048b2f2e322bf417c83c50b0e162c3548bed08a511c61a3852f024e2c34583883b13de32d40c09109082d06060048b17027a06048e48b0508931aa42384347824e399c224834708cf2d843a48b48868f00b40048e67068e2e54579813d07164e5c76b434788aa0d1c230c74915d50d1e09e838b1a623b5c4f789f707de0fc465a8cf3068e00cc12b93cd07f222ba22ac00908a71d245ac4449824e399c58684178e922c120c0c7491619049e0048449024e0bd41458295050e1b7c1528c1b0675049e004844908a611540048453089214bc0938a4b172a06045cb41278892105c021800908a61124297846103c220ec4f789ed196a33ec5fc88d1130642b423380d7024e0be4a5785f10df24482093c83b13de32d44c18cfb18f61c9c093446795de2b9ca3a85f702d305a4baa446180122dec5978afd020e377c9cd967688a7112420b852f15ca2c241958b01020e369c41d84a513da2fe48fe85250462366220bc009082e114c22aca3f16da2bb45b58b5d15a22c7a229c52f08aa11845cb8ba91f1e2bfc59886e508a5118609e852f1dae078441d83ef07e227bc65a82570cd622bc230818195e62dc45928589020e0602230c3f915ee2bbcbbb8ae687f320ec4f78cfb18f6035c0188a030b7616a41fc445580122cbc5ca971915fa4ffc229c2f907891126004844905ea09541458295050e0a94229802d0071114e06b838707d22fbc5358a0505fa0bfc72489271a6e33248be844b8cda20e2224c02d0891049e1f481268893002405c841705120a74194cb6b07d2119a14ec0b9107627bc65a8433001202e441d89ef196a10fc4fb8cf3279a27e445289ed11a231b467d8c7b16f62e9cb8c8afd27fe57eca28921f12a6035c855917d09020a74194841d223110fe0048b95086704f45f74417801202e441d89f719e64f344f68c6d13de32d458b8b0d16222c645838ae516120cac0098acf0823487c603440380122c5ca358b0687f30f141f3d4df05fa0bfc41c43c581ae26da000c00100190dce1b984bd0d7e45fa1dfc5a320610ea623585e487473d8c6d18f3f0602108c28043738b4653f467685ab1bf24824287853a86bf282432b817d00290d1e5c7874916a50cce59d874916650cc66fc853a83db168c32a865700c2503a07fc59d03d9028e05185d2816b0c042c5816501fe033c05a41c1917e24d444788e10cc23ea2084cb770d322d9c0849261018a41d41668551038204ca195cb070b122c2218dc58b1da50bae6d98da085771d0c5a440c39f2a16ea032c58b107627bc6b982f91ea6254c63d8c47018627b446889510e960f1415d840f00c90b8e0b3864485bb1fc467441cf8b1631ec2db847b0b72311c304895112a60c0416e88e712e21e440e7400990ee002216ec831228e00da01dc83b007627b2167c24106e50a9e80988c484f333ec63d8dc301ae351a136cb6104731cec5b142079aaa2c92101c24512b107863138a2e835f334452141a98792217a004c8810011069e4d98c7b12a65684384413ba84a2cf45878a9110be04b616095a6824f035c93685571af904765b98af5022b4e3c4924111a51e2dc2087cb712cae448a061c58b0cca5aea054c37901724ad408c8592811f33a412287c510de0dda03bc7d9021d019e2148a9080ab3e344f789ed18da4fdcae7858b28ca558a01dcc6d17f2573c4838356803b0de48d4852e801f05f4357865680170e0c58e87491649002600e81a900aa002400786df065a002c01d87a3274a145409680c28077399c12d84d1274a0a2c033803b10d5019e20a82fb00cd00ee1b180390f9e0d3c14a83690bae0e9455a80df050e00ec20f841d011e0bf417f80771422271473587d709ea138203bc41d083e1f3c848822f116a22fc454897911d2235c0238076811f) (ReplayFast.packedGroup 6 0x60008051078600ac028828b00020d44257402b8012014412a82f500020cb43c782950516040403f8663108a28147248927095e049c14382db0c260cec1528d790df200aa0d6c4df00b223b2080c0090002014419684af052a0a2c12a82f5020228144ff8927078e08d422482a5035a00aa11ac009124e392436f8717065a0bd42c590af024e0a1c16d833b0792187a093c6630b16035c71787050b7904060048bf105e903de06b80aa80a30004bc4800100a22c341c48009172a03dc889838481ef20ec00484af17222e5452589ef13da309465a8c6d151210fc81c84cd1532040409c8b7080a30004129800100a201fc4c5911301b300243034051800201441c480d9095e1d1452b8baf07d203dc16d8b2b14c2331a07bc74515f2035c76b87031af9036600480010c0d014600083988063002417a8bdd0e11000600082550062096c5a1887d00a1016600482fb14f90146018800104b60a54145825500a214bc02c80d90b0e16242c582a50c161aa47aa83d081b314bc1bc82950516002437188ed13fe0bd406c90610e022fba06cc0cb01ae0a1c31280491dd204540ac84a5054a03f429340598012160c12d86e3052a0bd441882fb05fa0bfc1928327064621ac02c8799130a11cc1c382870c4a04543fc971e80b3002412d86df0b061b8c17a836900b21dfc01c87970e0206742dd82a512fe39247d2838718da281454c8287100a349c43086251dd25c7c07b865f0d2a0eca02cc059140a21343368839130901664da8e490e12112c2dc4051801200c4000825504b61b8c14a828b05ea0164028879907de084c19789291246249c60c88ed140a1c242d8884c80a30164000803104aa002412d86df0dc60a5414582f506d2014406c83c7024e2b648a182390675049e004858b0bae1b7c17a80d70b660a1c6938115140a27fc19d83c91b7a31b489e823519810366004828b05ea23b44ff8923078e211c381832e80a3002417a86df04b61b8c1b482a507b216247d288ed12fe014454e405980120004018825b04aa0a542c186e305160bd402c879907de084c8568a05136a249c384833708e6035c14386251d410166004800105160be419d82ff05fa20c40188255052a0bd41b4805910720f1c06c8115050e035c2dd89891c92242450283370e06211a06cc00906d20bd412a829500b220c436f825b054a3e941bf405985fa20c402c89830cda0364093829c86ff002417f82fd10621b7c12a829505ea0da441c837f0b7639245028a9d0cd6349a1bfc009054a0be419d88310dbe160c14a82f506d2032c06b82870c4a0124774971f072a056427684a5096603f425085e30a36239454e434787e219b406c9142824f0fc433681270b710a7644f8a948473197c33186a9077e09e2094c3f10cda036463f4127931239244848a05066e1c1c426400180022d840188238800321f401880012a3d04760bb8ed101ed000600480010c1600c4093811d0b062e545c68a4b10160a74098838900923ba441d84ed096a27bc68684a1196a0014055853d1676168c094843e853b00245ca8af32e4e035c4f78c7b22a2530413c4001801200c4093811d172e160c2688b95171a292c4058001026218941c480491dd25c7c41d84ed0abe156c25989ef1a1a128465a8005015610fc2c2853d01ee2cea000c00916e216245ca8af32e4e0e2ca6f89ef13da51d463d8cb519f62344664829d0dda1bbc000429d80122e540028b3b15e62dc463d8cc90716162406b8d290cc6197c67d94752eaa254c59282fd05fe003422b90110d2a094414e83170653083c71742798b461aa4305858303ff1b84ab38656800340dc000411d8062547c093803103fe0e2413c81a70e762e8452789f10bae04c408e8cc7164d09e609381ff071218942c1803104f20124774971f09da1d5c2ad84b30942343441d853d0dc227e441583e903ba2294b994279801200c40b441ff824e00c40ff8279034e1cec57a8ba1149e0d1c5934279834e1cec57a80d71a6227bc63d800522a22ad459e41ff834e1cec57a8b73071620ec2c489ef18f632d413c8cc9215a0f9a0d3c00902d31cec5cf41278b9200c643e8009024e0a5414582f50062069c30795d906760be4afa816927d600e426f8470834f00240938295054a162436f828b04aa0bd41b481a7005a14bc19d82f907922b545448aad183e392485786e70426014443641a78012049c26f8039052a0a942c486df0516095417a836900620ca405f81a7142207fc122859319d20eac4b9432980120a942c486df05ea0da40c081ff955a0cea093c87d0012049c5b58b6d160e0e2451f832910763094016812b998e2c7a093c127006204ac0b4c7e32aae229c416412b82560e240ff848702d22e5c5b88b2528ea5d542fb883b13de27b463d8cb519f631b45fc921f222e40dc1bf96f682d3121c0ff812b0712078441d89ef13da31ec65a8bf911a242b44c1849d16fa3e3c598805102d1127641d89ef196a42b461283f913d9126641d89ed11a231b465d835a890f00b40934169a2ae05a21fcc3f9082f331c59043f9a8ea487c54e41ff80122e5422981270fc600c4312858300923ba427684b7080e3a24250412b80122c5c58c8b0d145e049c018813110160fe44f789ed01562fe40ff860f0d52168c23c9351025603f42978b011e7e2c0a0ffc00911a2))) (q (q (ReplayFast.packedGroup 6 0x4ebc8a9420990fa2ee20b4c02304a61cec0b440f38fce03ca0b4c16900462e846418023161e0fa452780010b5e32d40028d6f215a2fbc6938b3d17321dfc3cb865f0412167449c800f030a1f9c3c5420980462c3c1f48cb51ade2e640028b3d17de33ec405800104122dcc149951f0e0603546bc8b26841332d41f48d6f107606cc4f641698012008c0b440d58012180c18a8f931f7a1f9c00a84d5085a0a041e584631bc63bdc0d084790a2223aa011c0d50046082441d8009172a4e5c3f8887d13161c5c00089ef196a00144238b3b214203a44e690551fc9082606a80231316320c65a843e81d316ac21a89fa81ab1d1406a4079801201e206ac00901aa008c4c5807f000203a4257820911be2ddc2c882350fe2555c2d589fb0e5a1ae404681cd096e191c2888a20846b00245d186e5046a02bc59582f921ba2fba11acb41049e246a104c07f0efe04f42d087f12aae16ac8ba89fb0e5a1ae40e684b70c8e1442074c87d00450356004802310fa2eb203cc9ef13da254cad882f901a9008e01182b101d201e4011809b00020a74104849f05c62cec00282cd142208d2171c0010ce6167414442cd81d2441404d42358ce616743bf880d10be08d4a13429d98be0024000809b004601e4074874510160eec24f844916e22e3c9c386730b3a364c8a581390d2a1a8ca1383a50caa13bc41d89ef196a27143b087670de640e402f42098e8a008a03cc023101612bc01180010c2e03a43a28079272e292c011809b16e204b641d869913de27b465a8c6d1d9240e442381390d9a128a03cc59b00f103a6004935d004501e632e84bd264101a634c8dec8047008c5cb95e7001201e40118baf176a010c034813d0411008e03c80e9172200245ca939701360004339883b1dae27bc3bf813d000a008c59d40e981d204b42574235801e1b74a48412d800201e4339859d01361c5c2248b77046a1d440968289801e16aa096c009175a2d045c9800511c6386466189491cf604b4099423580122eb404d83e9270e3b5a074c07901d208d2132c83b03c2309457040e98002167404d867301d2003c7e7806908ee008c0e28ed11b7217920c5c59d0ce605c6007859280d300042ce8673001e3f3c0b886170b0607fc355801504860bc42d6806906a6099426e931481d3000404d94ab01d2062c01687e31f1a473c14486950d5e1aac74f8adb00290a5e17885ee851319cc2ce8655205a321a0e2c603038903a60b886170b0603a47c681ff0d2a1abc3558e9f002a1dfc95f813c83ff19cc2ce81fe81d3185c2c1942f0ce6091407485930d5e571c37042358012026c03c805b0002114c0b88ffb107627b45fc818900d300b403441898012377ca0640698c2e160ca17859d0ce6003c7e788a702fe01a202dc00914be2d14a1082fb07ae238c70c8f0119860624ad3948d089e0b04635891905da015c02d82971f8e0a3a10dc41b19c9008e3f186dd1282008c458868104a1049e287877c80f3026c03c8b9700122e549cb8b910002049c2cd8603038a062a093cb9116e21a6441d89ef13da32d4636843f005a53b203cc0090136000403c8baf00860a245d48b310dca0be45788a0511de16443a48b7d1ff62d6a03cc83b024e026c4f789ed184a32d40028c6d11a201e48568ec914ae2d041f48bef1512024c534877f0f2e103420e94d90046238449a8245062a150c34e8377002a2174092855107b901e665a800100f2166c3018433038b47543f18f692aae229c9708e57241217ea03cc009000a254467d8cb500021d2403c8a3b038a0fa401692d080f32fbc09e8789005a01e4013837b146500ae0e2802b082d07166638b1c80f342b47648c6d0b06185ca178bef0e2e04f43cb802d116e22644ea88e900f21a6420b407990ba277471392ef20e201e43f08591014a153417141b391a231b42c886992246297465d89dd0265049e000883b00122eb44f6812716f61d247fd8b58824f00244688c6d0b221a6489191770f8a1034a108ddf062a09143158377094a177a028c8d118da164402881c522ed0406146821322fa490485a80cb251a1c22073c093150255b4654409b961a1d140808b0116322c340008b13013647f43a48b0501ce00242ce8b170b5e19cc2c18617285e20ec4f78127113905c630b85830b3a012410d84ed092652240374127801228bc58b89ef13da020465a8c6d00264444496885f12722c0c34a87c50a36094432a8657019205dc786846a81cf002458b80010efe04f43f187750a0e1b742ce86730b06265495f82f3002a01bc357817081370024589810116022c645868a2f162e00048fe8749160a049c11a8a13142228646de8cb512a227144528013009a444448a891f01ce026c42240e7a2124984584409b80122c5c3348a2f0cce22cc4578b111f460a743e28a810fb631a434f809b1612039c0d98591060a0c0c2e2429d8ec61d8485e84f5006e443211acb0116320fecac4892c824f00245868749160a040458c8b17027a442462f83fa80cf108c89e806682032c343a28b19161a2c4c3a48b050202002458b802d027a3e8c588824524f628bc00085af10763b5c4f783d507d652ac65a89c504ae1dc471e82690a3e1da2080ce671612164434c883b24c227b420688d11bca556a028cc6d00562a04891402b91a231b42c89177224632ec6d582cd0265) (ReplayFast.packedGroup 6 0x52342278cc30fbe23e209dc13b0316202c0cf8337064a043c1c5883b07ae08b20cfd4ab033e28bc5838b0f16062c2419584151076020476b89ed13f231b4452944f23ae12620cfcbe929564dac59e8a37166e2cd4a3a883b016e3e9476b89ef13da27e4612866d153a0a7c14d8cfb18da22946ed8e2f036e305447c413b9016067c09d84d91016067c09d845b97d258a20cfc05b066d04ee30585830d5252ac09d8b0f160610540cf921916224a74153cd7b0cbe32820cfc0f31606182c2c185a30d52175c0cf91cf16020a9c6c08ae50e9e24ac24a9604854f10544f6876518da513c660413b827652ac2eb818b01e6116c26580051422525c23582a689d3559c37042a7800a284449882fb1f1a13a45938cc308520a9a235c60b0b461aa408a8279025e17ec33a867908d6460429d44cb8c161aa4265413b8316116c07987512956182c2d186a90bae202c265800512622524508819f1f1a13a45939013027513a60028a111292513ca468cc0833f160c3ce92bf0c1608047c987e7033d132e2c18d312d162ba4495960488b727bc6128cb519f612cc00294ad18aa08e46638b1a83db168c35486410caa01842878601024a564c091418b81e602240c582f505161b7c12d82af078e132c0f6845b054a0d8c01c80170956211c50289ff1416249c4dd8c6d114a33aca46885f199e0af43d9841b2031132e17a80f305160da443582fb082a001460f8a11041e38642a38016831703cc04493dd01e6062c26544d98aba2c3a02bc05713dd116e339859d001e1e743f38941191d07b633981ec831719cc2ce800f107627b4636818b09b21eec0bb845b0cae1a5435594e7002a0c54ad944d98ce6398c6f8817f0f51132e079808909b220ec4f789ed13f232d449e8c6d114a132c517833716062c24a5594ad108e39ec20a88790a5a0204147c28f0899132e26584e385e213763a182e289b7001c731936489b319cc07981ed8112167430190490d520b440f68e6309ab1eec0d2882483db19cc30186a90b3a4d940f644d38e862d6a265c9ef000a58a2262cde923a622ba081c17d0206007c56e44b3864a001459a449f98f6198c69b80aa84272c44a708ae083171e740c58df10639062e3ce88371cc6060a080c67f0cf601ba079c87d01e6008c36f828b05ea00041e3810106d20bd436f833b07920be42698a890072137c4778bef1c6a3a7c2c38cb50bb20a94301895e8203008c1b482f504aa0a2c40583c7042621ac000802d0996062c01c82a517de1a644ff8c6d101e2172079c02304b61b7c145825505ea0da4079833b05f20f241c98c1f0e421c0c602885e81e70004011825504b61cf415786170dbe0a2c17a84d5078e03cc01c8363002e05cc5f78c2b140a27fc50589b5124e31b44528101291a2174520854b00be0bf42bc40f385ea0f1c14586df0c2e1354435825b0dc60da407984b3054a164434c84c509820a1c24f8bef1d3e281420e841f124e2394857926d14da3b0226ac80b05ea0da41ef821289a70da417a91550725062e0c580008997166c301865d1f26131e7158014898b21ac36f82f50cbe4904424843f0f4209ec50289ff0f8a1f743ef877911de31b44a784ef05fe29e4430449f8b0612cc18a877f098a02342178957093e175424484930a2246c40c181792be113162c1877f0fce22c441582f30ac913062c180492e3e0aac2ad96208967167433984b1801e0474320868681e7180c2cd8f930fce03cc72b93b3002a31f42af8c3084270bec002841512922844430868310be307ca468c6b0582084c5ec44a9837e18fa126ca811dca22ea004c00904990d560048354894f002431644a38012283a250c0090a7d04de0048136815f00240574173801205ca05bc009016d127e0049310893b0024b7c4487801213e223bc00924bd11c60048f8888c700242e044578012377a229c00928dd112e00484d8887f00242634433801242ca216c00911b5105e00493fe881700248db440980125c62202c0091ded0fc6004913087df002495743e780125a121eec0092bf50f0e004925c8777002495143b580124eb21d9c009270d0eae00483b487330024a28438b801250821c2c00923210dfe0048a5e81670024059437b80122e9a1a8c009165d0bd600482f4866f002458b432780122bf2192c00916d50c8e0048bac85e300245cf42ed80122ed2171c00916b10b360048b7a85630024202429d8012102a149c00908110a0600487c0849f00243e1419780122e520b4c0090f71043e0048b4481ab1e6465940238046094c43e8009004605a45c68b0d172a00045cb80d5032e595c72a8b8f027a10fc50389ff139231b43b0810f1d3613bc2ce86730f25065e0cb8c82841316743398654832f00243a8816901aa2dc45ca8b971016008c5c68b0d149600042d7883b00af32d46938bef0a5a00144a88cfb13da27e46128c6d11a222945708ccf1cf6305449a88bb12de25d44bb88f30f36015c04f829f0cde078c55385dc81ab00240b48b95272e2e5c0118b8d161a292c2eb80d52cae39545c7813d087e281c4ff8a0b139231b44528761182a3a6ca46854b117e231427a8637066a23b206acc8300121d44000859b02d2202c0118b8d161a2e545258cb519f600146938bef167614b4af280d5164a233c6bc8197053e33520b4c02302d21cec10442358862)) (q (ReplayFast.packedGroup 6 0x1ba11ccfcf0b060a7411c829a853b32bc14e429b946a3f3c14d80150fda16b43ce87bb0f5e0ea214dd27b0d56142411f82508427001c10986af02fa0a6c389800f0a760a8e33c83c08537079c0be86af011a160c31291a112561b8418e87bb0cea205485f842f05362654289853b2ca22242109c0070426088a14ecd1311210a6e15682a284cb195c32a81770781088e7e781df0e26088c00a82430fda193c3dd90550cf21792111c57b0d56088c11ccf311029088e3ac865702ee1eea109c5830c4a4684657895d150d077e0ef8cad0b461aa42248e2b002a05f4007853b0cf220549ec87bb2d99077e2d186730c061b0c2e5405b80b6017e27b82ec80b7011c07986f51016016c51783371606017ca558415031616bc41d8ed713de27e40408cb5114a52b48eb852d1271062e20a8b09066e28bc583947510763b5c4f789ed13f2020463d8cb5114a062c8eb8cd483172344636833704322c245178b07065651d490f911719760d6c4c88f6c80bf0cdc58185d7021a2b9441d89ed13f231b45fc88a500be3a940d894ab2aba105422682c11981017e58191cf1602108c214864880b7202c02d805f008e03cca5581df031620ec76b89ef13da30943bf8cb519f6001463688d1295a315459b8b3315d22b843878e7b083a083c766832f10c620c46d588ba831752ac0798a35107627bc67d80051f0e11b40c541df83be001c41d89ef000a5aa40c540079c661674339861b000e173c387936501da088a0efc583146a18940ef879d0dba26543f682f3002a20543578c2683bf2fa40c5ca37166a2cdc0ef8b3e80bf202c02d804701e6017c09dcf8d04c9017e08685a30d5211247528f93024a180c300883b00be130c4f78cfb000a2ba41948c34821b168c307934d27d611e202fc4b31905011e079818b02760e9402382f506d20a2c36f825b052a0434152858907420cec18a81f906c600e400b86eb17de281450389ff07b2272463682fd010639ec667885f00be09a4206828d07960f4c0bb829c83f30c543ce811d1026443c1f98015217e534440a8891001d043602382f5078e096c36f828b027603cc2eb86a90b4613ec1b18039002e1bac5f78073140e252450889c9291a217c42e8761083a0a6a039ccb5138a21143b0865f14ed011e09d818b01e61bd40238ba116da0bb45318b1907d201cc5be8f8f13c220ec6a18ed713de27e432f866d19f622940fc8ba90dd61e3452690452eaa235447f82fd05fe0cd425680c51b4e070c08682171c5d07e63bf86f510161d44409881f221e3354283850f002a0a348eb86af00de10348c1825080e7320c2d186a905da2c6465a8d270cbe195c08e8ba900e6064e11c84d280e733ec58c8b31085a0be42d99044808f04ec0c58047145e2c1c19b8b0f00e62c24195883b13de27b44fc8c7b196a31b446888a5222e32ec60a835b051a0fac40a8ed70f1a475c588840d23fa04741af84b080e7011c587818b160e04ec07984fb24322c4441d86eb0bae0cdc51789ef13ea27b465a89c5137a31b46288c1510be21746aa841f118a152c2a787610ed633ac1b28a4c808f062c079804700e6064c52782f117322d8c5b983e903bf51d441d8ed713de27b4612878d196a487c54c8ae08327064c1bf8325059a105c1bd883b1f4a1bac4fa89ed2eaa44844de8c6d05fa0bfc60a8e7b14da01f4675890b03f1064e37a880b032620ec1f489ef13ea27b44fc8c2518f632d467d89c5137a31b445281af13062fbc6938c15291a331c29681df0faa40d474d8a4d05de318417241df96ea33541cc921f1bb604c447c4193901628fc5ae8b6510760fa44f789ed13f232d463688a517de349c81a8ccf182a39ec296807d1272247c0c982be80e7011c0c586a90b4601cc52782f117322d8c1f4821316a220ec4f78c251a863b5c63d8cc70cda2934593935115ea077c23a8cf8842720ec1788a4f13de309465a8cc71a4e08e45934073808e04ec03983b506f6137435480f30b06182c1098d31064e0efc495804908ae0d4486d82f900de11ac776421393da31b46aa8ab506a101ce023813b074a062c07986f510160a9c41d85a30d52175c4f789f513da27dc6128213196a33ec4e289bd18da33cc9a88983279a350c5f78c1515c2197c335865509de0e6437587d5206a3a6c6f4876b143601ca1cccaf719aa0a7c717421393de32d44c189f9114a27b463689f5137a271467d8c2529ce0fa45f78c15291a22ac66088c50426216c2a5854f0dd640d46f480730ed50a9eb2a8b6507d20aec35485830c160a9c20d8ab5163d0a9e15380a0808f04ec079879d023a204c8878015008e293c178883b1a86309432f8ae1001e10341afd4d11121011e079879d0276204c8878015036213ec0c5835f059a105c41d8fa513de27b44fb8c7b18da33cc60a88b51176268445484dd01e61e7440984d1064a053c023832707ba0e647ce85290ce10d7e37a87510f3a1404887835f107514064058a3f16ba015c41d435f8f3a204c00a86af023a27bc6128c7b196a06bc5708d27081a197ca68889106bd053e2c1814e89f7047435485a30cae19d433c9604827704ec27cc2ed0dbe13de58c84cb97d22d1a235c22905e608c4a2a413b831604ec145825b052a06dc435429b8a962312116c65f03d906de17a8005142225241ef82fb06d20d1c55284151c32) (q (ReplayFast.packedGroup 6 0x4562cd84db013f1a14344960480ef011c079808900ee2c1c2c58b0f066e28bc0a2965b1622027c57294df1b0227bc4f68cb518da472460a822f1bd1027e375804701e60224583858b066e198c5178583022a3ba43a78b0123fa12942398d55278a02844a689b114260c1418183eb149a223c36388c280ef03cc044805b008e01dc04f818b85e2051e8898b62813f051404484d10dea027c192832706f636042c580d70dd627bc4fa89ed1fba23b463d89bd18da198417e82ff05f216ec60a90910126003480c845919d5027e0a2860b013e198c2c58fdd15ee28ac1f486ff0faa0e8450289ff01422b9c49389bb18da107420f818b028e066a04fc5830112182c04f883a8337424474d88bf0d2a31842fc84a52b3633aa0c5c60b0b06005472b84b90c960804245881b0a2e15aa0a2c60b0b061e742a387e7257e1dd441580150abe0964275409f947e27bc4f689f9196a31b44528ec91a4e2fbc60a822f0cbe199c3bf8de9115e2d9404f92bf03ba395c370407781e6011c09880890b06175c08a8ee9097200540c5819b1732293c1788b6329ae2c9c33183e915120be456c8fef014236f4068814500ed066e0cd832508ae0d441bd858b14820be4b55419b907627bc6128cb50dfe04aa0c5c79d257d04ae51f812a81ef293c5b1849f16e502de02890350989017e63d80f722a1016e023880b00b60bd41b4828b0dbe096c43582fb000a0f7c4a48a111c32105460f87df089a35841178bd880b7017c0cd82f109ba066c19b80b707ae0bec02d804701e602241928c2303160c9c35a860b03ce046c27e8049087a055475781da833702dc02394ab03362c3c2ae841501e6160c0448b070cc6457c94e8a0b0f8a4864452879d147a11320cdcbe9016d063e04686b51f2604940cd40b7808e02dcb14418b859a1054930405b808e03cc02d82f506d20a2c36f825b10d60bec00283df1292284415881b7082a3c040498e19052a45dc56a8c1f260211346b08017054a032c107818f05ce31ac457879d08fe0adc333826920c5042e14a82f51eb20a1a02dc10b09c6016c32f8d3f2959047e3448c368217011c085811f04720bb208fc04701e60224085831b09a2016c32f86f5023e2c645878b0316122c1c34c947524c225940628425084e05367d284ad0b29047e109810b01e602240cf410b81e6022402d865f008e042c5d082ed16322d1c08f8b6d07be00bc4be820f0dd6151c5d4410b8c1603cc044805b008e062c19b82f1021e0c9417d858b07160f5c085844f089a308c0ee82e7064e3ba402484b9096a436c00a84a70356053411d821f28a9062e079808900b6197c023818b161e2c0c583858b295a4a745028719184a23bc6c091cf022a2b920c5cbe9016f03cc04480b680b7016c26c805b09c6016c22d41878b36061c168405b81e61bd4405808900b60a6c58c8337160652ac0c5429b80b603cc04480470426067c11cc2cd07164982109c4cb05d9040e59b95632c99016e07980890b06011c305805b16320cdc5818b072956198c20a91db053a3fba02dc0f30c160224023805b020604a61cf82ec820703cc04480b717d204a205bc10f166a198c05b405b81e60224023805b17420bb45a3811f16da52ac002897d12621c748dd81151661016e079860b008e016c081812985f602242c182f107160c941eb858b0216569c22782e703ba1b8434a8f3b06f61e743f385ee8217252c4a388ef18da1c6470c4103808e03cc02d80051422528430585830dc207a43dd82df2ca25a2c037405b81e602240878b3d146e2cd42c583a1022a2c6a023c0f3008e016c17a836905161b7c08581df042608e41528287011a1abc0be8ad106760c540fc83f3020642fc14d881504c9042e023805b05ea0a2c43580050dbe04a4143810b054e03cc151808d14220bec1b484151c32307c3e2820f1a2e1cb2153c2f5051621ac002893106d20a9c3018aa505290a9e2d18f9308f23c8c19d412980b603cc023828b021606c417a886b000a28444a482fb0dbe04c40868007054a0a542c48129082a1a0c78082ad1c310a8e17a886b000a252436f85830546197c40a844b082a1a0c3e282e7249d0a8e51a829508921b7c17a82a311060a1a085c05b05ea0a2c4358005142225241ef82fb0dbe0da4079804702160a9c32f8673052a112c1a38415291a1a0c7808aa5055b4c046358d2c854f011c7e7805b05ea0a2c00289310dbe0a9c14382ad067647ac00a82f5051600144988cad054a5274674833a854f016c0238fcf05ea0a2c00289310dbe03cc098810d000e0a6c153801523d60cec156cc651b450a9e14a82a50b120bd4002898d055e1b7c6d58a11129219041b18039082a386498093250fb624ba085cfcf05ea21ac0028a11129224c41ef86df0e2e1bd44058c69054a4b3c19d84231e7e368c08595cf06aa330c15e81328547160c17a80051422252436f8625082a3c04980829d8d2a328202dc0f3008e016c10982390d5e05f414e829b001e14ec33982a2853b05f4357808d01e6077c2c18a35107627bc63d8cb504ca197c33c881507ba21243dd83d5214a224429d82f304522654b73426582fa1abc0078585112211bcb458843185908e610982390536099433982228537167438942658472012c7e78265002a47ac1a982432dbd09962bd86ab04ca195c71981771e62) (ReplayFast.packedGroup 6 0x1b7c58c8b6d166232dc37f4009807e00ac02f804700120bd41458295054a0f2452a4009807e00ac02f80090e2e011c07986f5014a01ac0478663013a350c8fe9260814b0b3422b9260811f04c438b80f30dea202c247806b86362c1c5ae8a3f163e04ac17c869907262ab420d8927125a07ec7a0920e807f00ac02f8009008e00fc035809d062a0c6c674824517a239e41bb84a501fa023c6d386de813b0c6c15282cd16122bbc5ae86631fb9022e166912326c63b0202dcce917a20e5473c8efa807f00ac02f8047101601ac01f8a13184a20ec04e403f89f200fc05d805b011501ae02f800901e6029403540bb871645dc16640a58302002204fc4b3160d022e435828b050e3d6414a402b811603cc0048a351c66017c38b80470dea202c3df9605030a1a2426d81e100560bb436f8b1916fa2cc4021883b1a860fa42c882f9175227bc3338ed71ae631643c686d28057078401582f505160a1c1528ad1067500ae0f0967713de27b46128cb518da2fe41fd8189005640d4049c0e70989022e0798009146a017c035cce90fd6206c1384061933e448c5f98b3680bf024c079800900be0184045809f00d6078419d83c905ea0a2c36f8287052a0be455c406b81e60024023805f00c2022c35a87ad0096024c04f8353135620ec4f789ed13ee309465a8cfb18da33cc9e6806b0efe1e743dd87af03ca02ec3e2881d014a099c3858246817705bc41d89ed17f227bc67d8c252a924cd4397831d241257c411881db019610342168403230a2a241a8406b8096027c1a989ab2a9201ac3e287e3014a130c41386011bf22b8c3878e77041e0f3c23183d522be2c1c0958b6c814b552418e920902f257c406580fb034a10b46dd81da813f10bc916406ba66a1cbc453831d02f22b2490495f101f601ac24d870c812703cc004804700be01840458093013b0a2c085886a812704a441d89ed18da2fe404987c52b9e185442f40938e5e33a41188f8d239e0d5c0a9408b81161d6c041d66f1059018665684c680bf166c30191d500be1ad42fd81cb241252e4387811f1049017e6568d132ba632b46898fcf0c0647542cd80bb018211fc82485fb0d963cc202dcbe9107628dc02f8b348013011c079805b00120bd414586df04b60f1c02b879d00c20a9434c859101060a543318dd70dfe1f144ff8775129e4be2041c36905ea0a2c36f82a50b220e8419d86990f3a0f1c1d28089055e12ac0418093050e36b47d28285131a239420e8cfb12a2284c936912314f21f147f44093885e023418a82f5078e186c0f381192bd203b421981d302a225b43e2806f087e1a4c32f859f0a21020e1528089055e12ac2c886990f3a443c1d281150fce005492088b10eea150c0c184ef0a16158405282d91b5a0a143ef898d12a229e2030c79d221e096c1b482f51cae020c14a858b0dfe0e84502833b1c92024c030818f0c1e454406b828680c3443c3f3801511621dd40da80610a1659f2049c79d20025a2c6e6848b2a9206d428891b081070da417a859b0c06373419d809f0701015e12d836905ea0d8c01c80170dd62fbc50389ff139231b404187d70ec2024c74d8a41058a13d431788bf066a270a028c96910b9002602380f30dea202c00480df09c61364028883b1a8627bc33180f700ae2db2028d3dd10160fa404e8a4f16e62d4441d8d431dae27b433481b300a237a204ec5af0dea202c02bc83b13da27dc612809d18da33cc7da8c15088e015c3a18b4a813b0fa44f789ed13f232d467d8c6d114a3b246938bef1156024c60a822f0cce23cc04e88ae81bf002402380f30dea1344044831b01be2c6419b8b0f160e2c24331869928ea49844b280c5083a107c0a640df8112037c89d82ec81bf022418d80df06fe0bc416683250d3249847d284a31a92107420f84ad0e461a3c45f40df8112051c88980890dea202c5ae8a3f107659343ea805680ef160c312814f1dd201241ca856721b6510c03781e90aed017e02f89ee8013011c079807701be2e8458c84d305da160c0448b6d0cc6162c7ee800915fd037e0aa84d90336011c0c5819b02aa016c02384dd1016037c0a2419b82aa136403b86030b363e4c07985d70336293c17894d7164e0be456c8c1f0196083c08f8d8e833701dc30181550d6a023426e80f30bae0fa46a18ed70cbe1dfc8e38d8f1cc65df4a3185fe82ab011c079808902aa062c587415581e602242c1807700b6011c0aa8337064a162c1bf860b03620024050832706a234c47ee82f913de27b43328c2312a63d4463d8c6d07ca1bbc8488c150381055607980890b0601dc02d804710160554583858b0cc628bc30586f5001202845728b011b02537c4f789ed18f632d463685b7109221146aa852b07d633520aac0f300ee016c023860b0112160c00480a102aa198c2c58fdd14560e84573415587d22bb451f8b1f0726106c390898081430c547c98125085e5cb4aa440098c161ad40f3811b00921b8400490db2a5a055203bc0771742134c1768b19008e03cc044913a80ef01dc05084d8822b1f9c10240a1808e03cc0508a4f05e2062c08a94d7030f20ec6128a88814301dc02d804709ba202c06f80a1028b20ec4f789f719e64f3402f82ba814303cc30181150e8628ec58e841b07d20e041c9865f0e42028208ac09f030d037e079880b0262037c08a848f0575))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc03f82f90b2220ec6a18ed713de27b43b286670cd21dfc65a8cfb12a62fe44688b6f1af240dc0fa8ba30de22b1205bc05b008e0e2408580ec815308c407b873322523ec4920405b8712008c51a8009013e01663a58b1d14760f12023c38900460fa401a859b0152016c0238059106e323c17b80b6808f03e40238389004628d419c40f98152016c023859b0712008c00483e9006a001c5d78b2b00b2323c17c80b7a83212447af8533190d02a602380350712008c51a8009000e37dc076874b0d822c745998071000a103c1a9804b1262352c96d40478712008c01a8a3500121bd438b804700b6027c3a58b1d14760be420d83931512307c0f789270c3e251c10d409f90b200241c4800714ae53640c3405b8712008c01a80070151011e42c8009071204ea004c035013e002402d8047062a44ec04ec431015e1fc40a2405b813e03f40048389008e00d4674805b0f8a593404e4047813e00241f48389008d002604f803507d20e240118007016e03e418a80091dae1dfc9e58dcd1bc6060c14191b12a02158c202851081f303e405b838901fa042e6418389004600d451a83e9196a001450094d3168e1dfc5b78b3e816f0e240118a3501fa027c1f480b70e962d2c51d812c816f03f404f8389006a1c5c0038a5716ee2d5441d8d4313de27b43348cb5016e06ca07ec389004600d4085838907d2027c07e8046821733a45e88e79245903f61c48023006a28d406680f90e9648b44498b5a81f303341c48023000e042c5d740cd800e2164059409f813e0c54066807f006a001c674824517a239e41bb8bbf1a860f4c32f8f811596165c3b9858481e70fa41c4800714ae2d9c5bb883b13c2350c76b89ef13da27e4612866d19f631b490f88a51512523407c409f81e6033403f8389006a001c27c80ed0e9633a43e2809f05b62fa4599409f813e03b41c481571076463c5f489e11a92309451b86a11539027e04f8a112abd03e654e841d01f903ce06683e9006a0e240118a3519d22f442b3916904e103b61c480ec819b168c1c48023006a28e49168361106d023e03f80b2806b03ec03f89bf006a14bc04782f506d20f1c12d833b05f2033414a86ff0cc625f41a38a05141657dc02986ef1b7a229406880d710ce23dc38e88870532575c6ad40cd829a023e04782f1000e0452047c137000e047c01a852f0046023c51a836a811f03ec4df83e9006a14bc011800716560be455d849724fa55846a140598b361acc4ce403581f626fc03f8007011e0bd4196825b019a0a942c8805901e60de41c38287023221ac17d803504aa1d0415780492d5a18940ad81410d6e03e20a0d619075a21c400a89e9062504662188315046a0dc40a081192c3103ce07d8059011e0334152825b000e0cb417a89bf00fe1d041578153052a1bfc33180f3140a21ac7248431062a34dc2298145050e58641ca811903ce3ab20a9c08f029b096c003832d028f1d041578a3504a5051662b814081e703ec03f808f05ea198c06682a5137e001c37f8a051c9234dc50588a513fe316c472859104b60cb41e38369069e0bec07982c304fa25f406886ed0dde219c536888b0d36234c7f9405981f601fc04780cd054a164412d89bf000e0d8c02c80af2bda0eaa069c6670cd222bc546947a819b023c17a80fb137e01fc0668001052a1bfc5028e49124e1acc03f82f50cc6162c27e896b050d033604780fb137e03341c38437050d0336047825b000e0cb417a83c701f626fc03f919f0d6621ac7ab8287028a1e0c1b18487075605ec37587c704de281c06680d3139209aa0a2c6b3193e04942cd83ad142d023e003811f011e04de07d89bf00fe051c00380fb00fe26fc39f8129a2262d9a047c007011e047e17881158e7e0c8a047c0fb137e0e240118009011e1cfc07d89bf0712008c085c0ed00130c54057843100fe378c6e6818320d23a64a6887f7080a0684288800881fb376c14f88bb1c5e34b207dc007016503de0c19364812b19d43d2809480af168c354881500ae1b6a054ca350f7e02a41f888371ebe0c72079c2fb213503b60038be91681038e21390ec81bf23843ff40c18f5a12f435a917e817744040dc40838c26020a054c5a3191e143c7af4029804e00a463b8a32811f2fa459e4077801e190400a406b8d46109c43040578b4617a2004c69300dd001e004852f000e1c5c2508057051629141c387c50fc61fa47e78397050e00e436f8973085e47d44354057801212842978007071202a405c898b06320c54122802d19d257642f58b0317a244a43e291f527621dfc386813c800f21f4004808f05160f44035808f054a096c36f828b05ea0024297834f078e02ec03b82af0956001c14a85891f4a015c1b180390dd62fbc50289ff11ca26ec1ec8c6d23be33ac17e82c91481015e14a82af00ae263436c81f92d51015e1b482f51016001424f81f910d5001e0608057000d03063ce8df11cc61c3c0c180e304524b2a05dc08f001201ac12d852f0002095405d8b42811f002405c808f00d62c3c004852f018201dc2ae40c1811e172205dc61b029e0aac34484c0811f0e24004406b801214bc03582f505161b7c1e3819d070e015c09f828680d700242978191071204da02fc79d0fce20aa004c87d0011011e641803f996a457c04f402b8f763b6c0374009808e00ac01f800905da) (ReplayFast.packedGroup 6 0x1ec5988f8d0ae22ea404087431b022d6c4d48afe81031bac18083db13de27b40408cb5127a41145fc9111075e16347908de903ee2a8203dc3db16da298c5d0834f00a62ea437580951f1e2df441d912113de27d44f68ed7060e32d44de88d1207a37a448189a504ea12b40628da703861a9c03d8be3046e1ca204ac13f15fe36044f78cb503263312029c571000100fe0028053012a2cf45b18b27013e2e6401f8b7307fa2f34a3a85f70fb21f6c02c82191c7100fe04a80530bae00fc649409580a63e3404a809f80a6016c27380010f3a25047c5883722c2224204ac05f192501ae0008d8113522ba202fcc6d17f2573c52087212ac6170c5944053800a014c5278b3d284a2d8c1ed809f16e620eca3a887913de27b44fc8059127a31b4452806b051d014e000874300be58a4932805280bf001402d800100be08ac1c7883f1aee592488383bb0e2a0f5407a8d410cbe0ee202fc0010b061e7404a90010c421c3c245806f044a0394448868d0bb60054938805e80a726bc1de400580b611f49ee80010b3a19cc8e0805b08fa001441d89ed17f231b4bb485711f1a35fcae78a412cba558c594805315ed027e2d18078813b5d9c000409ba47a0002041c1af147d0016000859b0bae180c35480050ce646948e38d8f18fa266426440799c4a000202dc05b005d01c6000859d0ce608242878507296a490a02dc05b00450196184888880b7016c5c6873f1076509c5258b3b13de27b44fc8059196a31b445293ed222229048eb852d19a9016e39d8a4f167a50941ed883b10f23b5c4f689f900b2035463688a514e2113202cc4150101014e41d8bfb2939011e000861719fd010671e8846807f2cf45938423060231b45fc836d0852330c89e88c4806b04fc01a82790cf23b4201ac5a30c163e4c09784790fce12e425a943502450016301859b0bae19cc0028d8e805f0bc439d819680530004113821d24822cb2011c9f31741001e2a9833e800b1aa47c993750cad000e1908001806a000c145800101f614bc1c380408003000c17a80cd0dbe01fc0038295078e0a2c011833b05f200144be82a522be28147248663000211746cd400180060a2c011833b05f20bd41e380cd0dbe01fc00382950cc6014c002897d03ea457c5028dbd054a455cafb80d101ae282c452834700021bd41b4888b111223d447d81e31ab6085a002c003000e0a54145802306760bd406686df00fe198cafb80d7050e001400080350d6653cc04140078006000401a8a35000a0a2c011833b05f20bd41e383590f7e1dfc3618a6b1ec2407a002c0010dea000c011833b006a033436f807f05160bd438b886b000a103c4988007052a198c01790630e4a4612003c0350002000c435828b05ea0014011833b126228d400382a51e6635d473480a9050d001e0008035146a000c06686df0d82008c64f86030cba01c48ea801506a6012c4d592088003000c145802306760be401a80cd0dbe01fc003832d05ea0f1c00082550f1e2fc45358a0513fe282c06589271b7a22946bc8211007e21ac02382a50b2206b447787f101d211c4373802910e21034a72844d1aae150c1748754808f000c01f886b000e000401180cd0dbe00d42cd8c9f11be180c359865d139a4b1c2fc811b0e560d4c814403f80060bd4011833b0516001c196825517e228144938d790f1e000417c80cd0dbe01fc01a9323095e1be446f81c70c6a23ba011c003019a1b7c03f82f5051600d4011804710d60bec78f82a5007e0a5421d8041aebe0a1a01fc0351e3e001c51a8f65048a33a4baf8041007e37443f882b307ce1c2c93380a2808f016c01a403f946a09148b58dd080531b3c4e840238006001c196828b05ea09545f889ff006a033436f807f00460a942c882dd0359008e00180cd0dbe3c7c01a4003806a001c0018b13004614bc05c82db13cd008e001898b1632001c5898337145e00d404d874b160a28d4583802316120cac41d89ef13da463c65a8c6d18a250dc24c4023800600d4003898b16261d2c5828b191cce31a430991fd0f8a2b94004d0ff10bd000e01a8717000e0e240118009064600fc1928047059a20ec4f68bf90e960b8c01482ed00fe000c05e835113f6455c032837a805300240038323007e0c941c48047059a20ec4f688d117f231b420b802906a201e4baa4029806a01640144079a2ae00d438b8139286e28348ae88be80b70c5404e400380fe27e445289ed11a20b3420b8007064600d46748bd12ebe01643f884a5064e043c1bd80790946178c1eb827d0de21bcc34b800280b30c54674824517a239e42528d8a808f00240038323006a1d2c06082e2807f001c00483230712008c51a874b05c500a601a810f101e3862004c389000e002402380590052016c3a5809f190601fc1f48035196a00fca6986ff16ca03a45a4409f87d22db45be8b3110762784baa82f91dae27bc1a38cfb0f4e35e202dc129213100a61c48c8300b2011c0798cb50712002467d8029207220ec4f68c2507f204aa02cc04700b6016404f874b16b62d24889807e80b3016c004838900b2027e060803480b7011c0048389000e2d9c595809f05f22ebc79e848f00fd011e00483e9006a0e240118a35016e011c3a587bf0d862c7438882f9041e321c32f8052808f016c0238389004600d451a800907d2001c52b8baf1656)) (q (ReplayFast.packedGroup 6 0x576497d804b05aa048a02dc59d00f100ee01082ed021e001402d808106a20c041c5803a80b700840cb845500420bb41c5810f000a016c02f83250b16498416691090c7a10243d686951e51017e02d802105da0e2c087800500aa0d441808ffb059a3594044840880b7008417681971016043c002871700b6112420b883b13da31b45fc805506a20c0403386e511d9016e04a80048043018c010807f00b620ec4f78cb501ee02f202dc05f00c6016c00280b901fa0184031405f90fa0086059802100be20ec4f78cb501fa02f605e884480bf018c02d8021000a03f441d8ed713da2fe402f407580024d5407c405f80020f540359769199a2f2c1158f8d0f764f6461a807500be3f3c327840b266a08c4a98925081fb03dc03140f9912201e205cc001199a2f2c0ca83e70a7a1244025806f1f160c7c15a8ac680c300045e5822b272212440788102804302cc000806300d638cc03780f1004234fc000884724820f5418881830ba60d2456340218002018c719806b00de03c40c280fd10161dfc3878df1044a3e2c0c195d31c4a3e3441d89ef13da27dc49e8c6d17f2234467992cb158e2e1c07c93cd01720f54030878d004232d426240fd81fa02ca081cf8b223d03f6000859d000a018c02d806b01a638cc03780f10cfe174c248883b13de32d407d822506221c3c1ea83a681f700047c581752be230b42c28dff2782075caa940f7a1ce0002079c0010b461aa453f93bb01e63e2c300850f066103ce00085a32776183c09740b981722d1a069c06b2126194a031c063027a016c557833280c7016c03184ae81a31004000406380c603cc06840658cd2199c457806501a503ce43e880b0ea2001401680431f1a324c002871718da2fe48bb80f7166d018e07d800510fa202c0688751005a010c7158f8d195a00540d8883b13de27b465a8c6d17f203cc661858b0cc6457c8e4806327da102c37d81ce81f700142cd81c481f323445fc8c6d000a1c5c0d980b901ef019c59040f3800a1c5c5b68b3500ce2c7a068c0d1011d03b634a882481a300143f1807f00b600b4021843d019220ec4f68c6d1c4e1a5436a40cd8fc61b52064c7e30b461cb499a8e2b114e4b8435d9209118e17ec0ed86d70cad021600087e30b3a021476887a101e219fc2e9912d2ae211947038524810b000406687e30eea1ddc4a090551f1603242928085048650f470340678602019a066c0010b461f8c54993350159016e002805b019a28d4068807f01c620ec4f78cb5294a198c5b28b3526fa2d9a071c00100fe1fc43108ed90e5e1cb470384bb096e17b2066c05b01a201fc076800101e6038c066813d000a034403f805b020a59dc30b89ef196a2714b038a692c02197c7368cff003e08fc10e88a71f1608343e2826907de30bc319862f122503ce06888df00090336068807f00b60334076c83b13de32d4b0386632f11033606880cd0009038e000805b0c76034206ec61306e5035e000838f01b9034602d80b2819b00043f8872d114e12dc05640b995d22c6c0348b3681470004448821d220d01ee0848bae80b721f402d406bac860002031c83b13de31ec65a85b72b19016e051807b000a02e43bf8063018a20ec76b89ef13da0f54736840b196a31b45fc884500b6000432f8f8d01822f2c9288b8700d6122c11888611f1649ec34a8ac71ca603d42c240c58002160c312862907360124b5c84ed0a7a0a02031c00101721dfc051807b1f1a202c00287170ea244240218ed12b8a317c41d8ed72b9e27b42058bf924a20b2c5488e7d00c62d7205cc0010146001466680b9027a027c41d8ed713de39b465a8d6b00b7016c05ec6632e7d016e00280a3107627b45fc807b0892016c5c3409f8002160c312839b00923ba499f8559096e027c07090048173160c00280b7932a0bcc3f190930eed028e00080050b06185ca178f8b146a01ec7c68c111ff6022404a8c5f1552028c3e280a92482089c179882b055249ac78580848153229c02340a3827a3e34ae7899f2ce22d1c5be8ba906021b942c8902b05d5027e7e792bd0029025600085830c2e50bc7c58c110b3a19cc0ff91a5008e1abc01481bd047e3f3c10682f3055217ba044c0010b06185ca178f8b0fc6229c02380852482599c935899480f70154002406b8cc62db459a954f16b9017e40a86af0aa9016e41d89ef18f6020c4f68cb5222231b459a8b37167639ec009841080ab135c000400580aa047c002807f00aa017c02d8bc50cc634fc00090e71089017e02a8abb146a016e02a825280b33334000405590fa001201fd1a90001001600282f1022a0014087805b05da00042b883b5077900160598001000a016c01f8ba1168e0f6c0408b31060215c45d486eb12fa2db404484d2807f001402d807b1f1a00fc59e8b2706020f6c5278053173220ec6a08ed7043230943338160807f01ec7c6800500b600fc02a83db00a6017c4ff894722be44446628a3f163e2d949fb91d70cd20c04508859927890156000805b000a01ec01f8b1b0ae22cfc375962900aa01aa01fc00500b600fc0298058807f001402d803f2c521e540814081aed2000202cc059107501ee000976900b5016620a89ef13da27e402c8cb518da22948888cc521222904071944f23ae14b4604403f800215c402d40058166000402d8005007e2e845318b4716da) (ReplayFast.packedGroup 6 0x84608a80591ca21eec107c0f102d5082e2c58520841310747b641ff881a054c22b41a180fe04ac0ff87f1268a127478d81a1086a006a103c12b2b6600ec32b42058256044c11f93fc823b00140958d0100164d14141824b157e08841be811d0ee1080e08781e11b9907ee893876083f3168c3548109001e54cc7e788a704a1039e63680e703662dd20e4c7bf0c0647540c881c9005208fc453882104c1073e0bf82430a1200520e2c17d24f6193ca6e84b702fd04de13c848c8243073c0e2806f04f61432081cb8d02062e5a082c3d5026d040e1038b8e81c74904031408f8d3e10ac430407b807a0012005c0050256002c03d80e301b101ee002812b01c6041403d8203011e002c30c8103024101ee002812b01c60414101808f03f61c5c0fc800b000a12bc1d981030ea203a441d807b2dfa1d144f68c6d040104160fd800b010204142b484ae8407001409581aa84032dc434c94ec83ff04ac3f888b1268907ee00581fb04a507e6002812b01c607e20fdc1cb157507e60fc800b0c2612ba0fcc00b04a5023e005808e83ef04ac2ce883683eb46c4070400b90fa002a000c39d000107be1d8800083d318ec00041e794e60002043c087000107966bb800083c70b5400041e18d5a00020edc31f0001075e563800083a7082c00041c983920002056c0ad0001073e61f8000839718a400041c599fe00020e1c485000107067108000832b065400041b9ad7e00020dbcde7000106d67e18000835f396400041ad9c7600020d5cc110001069e69c8000834b0d0400041a19d7600020cfc83f000106764ef800081cb039400040e181c200020cdcf8b0001064e6f78000832346940004117822e0002001c0031005063eb248000831b1fbc000418bad0600020c4d5c50001061eac18000830b567c0004181aa3a00020bdd4f1000105e69fa800082df4704000416ba7ca00020b0d29f0001056e99f800082af22340004155a66e00020a9d2e3000105368d68000829346bc000414580060c2a0a0ca93000104fe673800082772f2c00040f181e20002077c0ef000104e61868000826f0d14000412f80060852096c34b000104ae187800081b7000c06d412987ea0002091c3f70001047e1a18000823b0cf4000411b844a000208cc22700010456115800082270874000410f871e0002082c391000103e61cd800080170004002830f01c6002a008cc6d16e62d8c5cc858914ba0042071d41d0001020e58f92b916b9015e00086730b3a4702013cc6d16522c8490f8e7b180d002e005819708aa002c04181968017015c07c8001000a0c3c608880b0262038c233800b0b16198c41d8d2913de009c05540f980ae00042c18625009213b4239809f107e00141878c1104da198c8128c7b13de063202bc057032e1154041c09f034d015e082805716f20004002803d027a0c3c608800b2a3e043441d8ed713de27b41f683eb18f632d463688d10106095c233866b115e01dc3a494ed171e2c945b886a30b1236ac126407798da2c745a58b531cfa487c12640678b021b8201ec001061e560c08e8067102a224401e80770a0e391a02bc001020a00141878c110736012404f86250b06571477496b909da01bc2328815080e015c084814f1e0603e41289347043a05641a280cb07aa000409e80490c4a160c2768473013e00141878c1104da04442c485bb113e211a084c6a907fd015e000839b00925ae4ae2806f013e015c08e80f9029d0416000883f01c5019e000811d00cd038e000839b000a0c3ca8f8efb048a40ca05ec001043a0c5a033c28328d246b43cf89d2800b001403380bd0295019e0008067020a18a400280bd04921d2c1c18b1c817b0004bb4810480cf00040828195000a0de4115806700fe02f466680e3186e2f2c3bf953108e60f5408486631145042e6078a0482134e840024105800a04140848102820b0414ba5810990fa019a082c00100ce38ec43e825280cf019c05941038706187207ec001200e3f1423b814881f319d435584ff0b0903b62cd886880cf0004002837900ce03b48d48ccd17963e2c232881b0e5903b600280ed00ce052c005809f8002571404f8ed1018903deb2c800081db019c002837904060002075ca5b0001019e000800506f2019c0a58f8d28ba038c07680f901ee26a42b8822b199a2f2cb218c370be603ac1a6803f186a1dfc23481a107aa0f0c17b8e9f07720c6c34c93c516e503e6000814b032a0414a8f40ed80020014071814b06f2183c07b822b199a590c075834d186e1dfc1ea83c303d203b474f40f7800a0e0c0b540e387060d42033c001061a00141bc80e300ce1cec01f8b5e81c700040028379107e547c05ed405000102d6033873b16bd019e1c68af480c70004356861719fe469411e821d037a0bcc12f406180021ab418686031f264694014834505260bcc12f823d048212fa01dc6ab0d01008600089371b490016010800505c6018407b4005800200ec03f802100ce0b342c88063021e0dfc00280e3146a0dec192883b13de27b45fc88d101020d441808d73022602d43148326816b0c0460b8ded016a108479240678042019c17180bd01ef1d2c19140bd800a00ec00087e9266a3e2cbc095d280cf001401d8021097a10e4399883b046227b45fc838480c7008406c806190fa00ee01d80b280bf00041c78245111a))) (q (q (ReplayFast.packedGroup 6 0x2c5a740258166008e004800b000a04ac011806b022a01641088053186e1ebc091816b01ea0094bc090c2804b008c0048115000a0164108949f000a008c00480590efe002c040967713de27b45fc8c6d18f604543d7816b019604ac61b81790276014c108848b01ca53f4036946b005d008e43e8009004600940138055027a002c0a596771c5a3b5c4f789ed0cc619a41f58cb518da28fc5b6809316c9009e012800b0012008c4058043005a052c013910900d2119a013c80b001659dc4f68c6d029601a4041402580160024011800500f604f4012846701360e346c08e2d1dae27dc32f866b0cda0fac67981f9279a22bc0158b79013636044f68c6d13de32d4013807708361d2442f8b8f01322dc2015c005001207e4005812b02ae043c0a9824502e207549138a1c804b01ec09e800b0012008c405871709a201540a596771c5a3b5c4f789ed13ee197c1ea8199136632d46368bf919e64f34015806d0cd60fac02e88af004a26b44e0874d013a2ea45988f8f0dca35cc8b7800310721c2204ec00b279a2fe46368027083624b442f8cc3013a02ec35288291175027657b8aef013339ec540406d8016052c004871715da2db45b28b5d01322c7c1048e7b17fa4834661807d00b70c0c9e4402b8012015400285a3097a00440be96448047008c02d802b00da026c1c68e2c8137002c2308af280db00140958d0100d900ae02d8009001601540a5802b1c59016e011880b00121c5c00586690cce016c02581c900da04f404d814b2cee3b5c4f689f707d633cc9e688af01ce2de204dc055001101b6005880b00121c5c3a8811d008659dc4f68c6d03664a4c100405b8cbe0024002802b0c2e160c02380a9285e044c11f87eb0a32536c40d8895041e01ba015c0890011008e005807b00b6052c716800b000a002403d805b029604f42ce85af0cbe008c02596771dae27dc1ea819907d633cc00893cd02fa05dc49c851b00de0bcc0dc823f039d008e04a8008802304acad9813f19be195a004c00900220bc439f887d06450046004807f0022002c002812b022a008c03685e70b16198c04e809b140a02bc8af814b07aa00aa036cabb146a0042015cc630259008e43e80098022002c0028023064e0bc4176873f0e860c8c1718053035e0ed422b800880470044011802b0bce0454036858b0cc6026c04e8a051426457c42283d52796079410c409d8016392461291512cee032c0c7409b8016001477c81c318c605aa036c0230056004408a85e71576002c002806d0136197c33a8679029a05ac0f781e501960274b3b84731445026e0028115001604ac04d814d02d6079407a95b3027e00ec42785851ca61c4204dc495027501b600880050102062c0e0402f8016001401e812b019603d4017820703ce161c061402f823e00ba015c0230022002c002812b00da00ac04d858b0cc602d40a596771a5227bc0658cb5277e075a05ac0810021026e15d8b62805701b400881150016001409581af005e052c09680cb01363cac04d8011000a06bc005814b00da014c0118b6d2caa0264b2689b116ba1dfc731802a81370044002812b022a00bc09681af0016052c03680530046197c3318b6d2caa59345ae860b0056398c38d8e5709a900ae0088115005e1c442458583000a04ac096805301ca518c3dd802b1b4a0bcc7b98809249d01b600881150046002c002806d0e26026c33a816b1a1e1c4204dc11500160014095809b025a03d4103409b800a04540918c3680db00440118081000a014c08a800b0256160c017812d0e22032c07a95b3027e01b4427881510123cc2036c4730046002cb3b89ef13da31ec636821318920ee2017c0050252048c01540238022008c51a8aba80470874008401b81e21eec04d401184a621f4036802f003609b4442951f04a6002c011883b13de27b44fb8cb518da234467993cd00d204f412b91c91dae197c13c81110b12487c65d80110e762e3c1f58c06802300bc036883b13da31b4011801b04da094c4f78cb5110a01a412b865f2a3e002c09e91c904f204442c488d1197627dc67993cd002101a6005883b13ee33cc9e689ef196a31ec0028751007a198c055902522be4724105852b0e020a8466a40218042005200dc25310fa01b4a8f82530016001407b813d0036044405a85830c2e59dc76b89ef13da0f5465a8c6d11a2095c081865f0e762bd45d08b2729ce01a434a859d09d2081a05ad51f01c6094a036c00b0169006ea8f8253000a166c30280e30b06064436481bd005201b40b59073000a09dc094800b0256429416b8df9003611e2071c005021e061407140f7aa3e094c002812b030e03dc0d18de32482160c30b80470506074ca8b814d0246302c24987e5099e13920d1c2532a3e00140c3810f01c503de00281870b36194469986050b36001409585650442053403781a3150656cc09f84890886075407b42218c0a166c249857f0ba21b24839421f8f5a4cd408a8c3481170bb4002811b011604ac752842f0be907163e282311abd046e09580791122046c125966f1b0e30dc0e2872f024639e41e6421d8422001210dc8431122070210cd54329ae1cfca6c418b825622440c58283047608640a6951684331e944e94215829a04ac10a42178cf6140c32a4215827e0f2c0bb956e81db166c301819101d9084e5b6809927ed) (ReplayFast.packedGroup 6 0x14004803f00260a942c887dd0fbe00bc422884907da00c2017c009001619a433388e1005d00fe00282a50d3228144ff88e518da41c40238dad055d00be0028287054a16440174031800a00240058287054a0354017cacf126900a6002800904b61b7c12a8021005200b401e83630072005c15282950b1204ac371803f050e2b3c7d28031126a0ae420e802f007629044d894311122284432f84ef022632d42c2884701ea0f540964031800a002414a85891f4a00e41b182550dc625bc018804104ae28145038e49139207ec6cd40418012002c335866d11c100c6004800500720d8c12a86e300260fac50389ff02e6272463682910ec23a6c97b8030805f002415c841d007600ba01fc00504b600b4014803d0042095436f80170e7a0abc2c1812b01f2067c0a78ee9009218943fc80c5079206a404686ab0ace1194686882b14323c6412882e7114a0774089810508a100a60028009001616bc016825b04aa1b8c36f803d0ce60d8c01c801700520f240d489b12862284428f8cb500260102014c005021e018c5a14021800a00240058061007e00b412d82550dc61b7c010802906760f2402183630072005c52089b12862284c50886690c6623bc65a8d73060a004c3634043830e0192014c6030b360644014810f01420614866814903d6490472b806680430014004800b050e095437186df052a162c331804300420cec0a583c900d21a7c34e806d009e1f7c4d8885f0f321e5c5098ab11165013e004800b0cc601b42c588bf126a035402791c880db4a4400440698012198c2c5892d156e284c50887991c9223bc65a916f0606314441c90248043182c095810f0142433401040658c06166c92081910b963b44037853123620482030c009000a175c016812b04b6095437186df0d52168c01e803506c600e400b840d0792107c20e80731372284474d88c50a9e33ac118810f06dd013e5588a04807f00240058005026200b4095825b04aa1b8c36f880b0356067414a83c9006a010c01f80ab06c628445204043800a2d3201fc0f9025606ac30785831dd201240c484ed022e12d4768840703ea056201ac0050012096c35485a3007a0d8c01c8017005f29040398a10805b0014435825b04aa1b8c36f802d052a00bc1438035067600fc96282a4807f0014017886b004e096c12a802d007e2d0c002858300ca09e201ac0050012096c12a802d005e00fc14a886b004e043c0518035054a010c34a8061017e012c903810f0c82195432b850f1046013cb75801480c300142c1806100cb197c40a844b0f420bcc6ce4061821e028c09c86410caa195c2878823009e0b3c00a404f821e07441ba88c680870024002800b054a096c37186df1e0247748ed8a130f321e5c33688e507b222bc8058309060e031a01ac005021e00bc016825b04aa00fc051886b004e1b7c2eb80350096078c021804f0cbe205422587a102320bcc3e287dd0fbe09744a088c5048209fc0d88440809f00d4354810903da195c28781751da1010e002800904b60954016803f10d6009c01a86df23ba476c3bf822c807f002400282950dbe21ac1ed86e312fa198c2c5915f06120c1c22591db140a1f743ef869f1c92451c270402f800a0024005802d052a1b7c435841507b6096c12a86e3005e0a942c4803f07c614141b383d913fe1a8c350893f1426444462883af2b9e03541638934807f001412a819f168500be0028009005a0a5443583db04b60954371819d0c1e0f8c4be85a30d522d0c2c18ee9009213b423284071a1a1952016c00b0012001443580270ea21b7c20a83db04b60954371802d005e0a942c886991aca45dc8ee91db06ce0c1c5098a110f32197c08788e5127a018c0329023055d00be002802d10d6009c015875104b60954301859b03223b44017814b16860014005800907c60cec36f886b082a0f6c2c181bd051a0bcc41587c50896573c7768a11046624f47a88064805f043c030402d800a21ac013802b0dbe096c2ce8673005a0504023402d800a00b415285af04aa0abc017869500e100be004800b082a0f6c78091dd009e476a016c6730c0604da015c0ef034e06ac30d816f2596066c2e88d8d0369009e00280090dbe00e400b91f48047001400486df06c6005c8f3400b800a0da2004c2f5000b0014005802300120c8c06c874b05c6016408a813b005614f40b5848b029a009a004c87d0016008c193838d00120bb4017802d043a20ec4f68c6d11a2022c1a88457014a24b442f86950f8a087a016c00b001200bc01182ed064e0e34002812b14fe0b3401f835108ae08740838417005a20ea01fc009000a2a5c08d402f80460bb40058327071a0024002819703fe1d24171802f24c20b84166402f804600240cb874905c601541a881ff05da002c193809508920b3420b8d81020e00b64f68c6d17f2234442f81c51b3100963e28c728047002c002812b0046009408a8059027600ac41b853d08d205340b58027805a0f9c0f74025804a01fc01184af005e1864331803f004e38b201fc00901d20012017c023095e00940f48009000a01fc00581a1027a05a4b3b89ef196a29a442283d50cbe011c00f8113047e050463394db02c21464048806e805b001408a800900b204ec29e816b025600fc42181a48057001408a800900b204ec29e816b001628d402581da804f)) (q (ReplayFast.packedGroup 6 0xf2401381a9136250c44358a130cbe198c2778109006a20c41ec402180120014003801b052a016409d877f08e6122c011802100fd008e0018009000a001c00d8295001e096c36f83c90f9e26c48fa866310d6062c647401b800a000c000814704b5006600486630b1612a49594017800202ca007c081000f0004129400380020014196400190fa0024002801b052a000436f8007054a006401c809700460f22000c01b0006005c0358815000259bc4488025001e088a012c005001200b401c8363004a0f2400d8295000e0a942c486df10d60f8c1ed911123ea28144ff88ef18b61d7c1d7402d802e00b400140258036000403a8002800300240028003002e01ac40a801b052a001c15285892d1601bc011833b000201041438107003200e4012884722220f544358177006209940c0884f036d00660298002800f001400486df002e000c00d8295003259bcaa4802f0792001c2c586631c3e217c3e2872d266a0552003c0050676175c00b8003021a077c079814b10d600e4003402f8036000c00c966f2a9201e200cc0c1002d000e43e80050012002c011833b0006006c14a880b0dbe0f2400c82a525723134508810701550066004800500460f2436f801b052a000c3318017005e21144d88a050f8a31a47248018805f0024002800b002e008c1e486df0676006c14a80030cc6095438b880b0efe2b7c3c487990f2e1f8c884802f017e1a7434f902512fe39246368bf9129e281442f8cc510923144099886b07aa22bc15c88b102a222f43ba9549027e13bc42781d90f02052c763402f800a002414a892d0b6a2842010c6630216211200cc0bf2049000e004800504aa006c14a807f0dbe00841438019054a1624011833b0792052c083802f00760d8c01c84df007e372c335866d060a0c0c002801b052a162400b8025000500be002800b00320a94010828700460cec083814b00fe0f2436f801b002e0a542c48acf04aa010c025886b007a0d8c26f8dcb060a0c0c0128033005e2a044448a132862117c8374025800a0f2419d86df140a27fc6de88e518da0d742f180250351000e0028009052a004c0198003107224ec017404b801256dca4e4043800a160c00b877f15be00f405b40338012002c0098c51006622ba00cc00500120084021814b00fe0f2419d80170892012c2eb82870dbe01341b18039000e21ac0fc865f102a095c4d8811905e628144ff87db04c236f46368cc104620062003c005001201fc36f932324b647748fa81bf000d013603f8017007a10f4064404380fe001400b815702a603ac09281f307e50086002807f003604c401082a5008202fc01183c90076001400483c906760a542c486df04aa0d8c01c84df007e19ac3368043002628144ff8e4911de31b42dd8305005e232c06d4043800a002c19d82950b1222cc45788cd005e284c5088e4922de036c2dd403b800a002419d807f054a1b7c00b871710161d4401e886b07c60f6c01d877f264644448ee91f5037e27fc350813318b60b1c1d7403b802e1f8c06682970075010604f8016807f0014004800b09be0d8c14a858904aa095c4d88ab7140a1f6c3ec86a30c2100be00286df013206a2014c0050012137c43583e321ba275a010c10d002d006e43e8005004201ac07682a50036164436f869900520cec95c8a1311ca029c0ca82868037008400b806b248203b4719806f003628d42ce802f0ba6124479980fa805f005c010802d807a034a014c017004228d47b28078804321f40028021050e1b7c016802f06760f2401495a3054900be00280170dbe00b401482a502ae59a40a94029805204ac680402d83ee00a2008c0050792167436f802d02fe0042016c0090b3a0f540a68e9f0d2a085c1284029800a002443586df00420a1c00b8023082a0cec01482a51aea24c46de8cb51426275c8bb8089010900a600b80211ff6012c0e4402380aa005a010c0050012005c0d38057005606ac0b7803909be0bdc0cd865f0bfa071a00bc87d000a002436f8021005a00bc14a8017054a1a64029803e802f0014004802d005e0a543318029074a1b7c12d802306c600e400b86eb00a247244d889930d3e1a745028a07081a0f2420d841d1c9227240c988b50ec60a1c0fe8145019e454201fc039002e0142016c00500421b7c12d802d054a00a401782950b1200f41b18039002e020401ac0050012002c375829502560e9436f833b079206a44d893c5142219ac3368303196a2714423876307aa0fac13488af1672545a018c14d027e05dc07a817b00dd00be0148211004100b600286df04b600a401e83630dd62ad41e480348053001443580270047014c010c00900160014017825500420a9436f80290d320a54331802304b636bc1578583005a0e9437180311bae448c02883d507d60fb45098a110efe1e5c44c88e507b2254495f88e92106057c058813f02ce06c40ae819f088500c6002800904aa008415286df005200bc14a866304b6050c38f8ec0805f0014004800b00420a9436f80290d321644016825b04aa1b8c2d7802f06c600e400b80231d363cec3348667142628444da8cb5138a2c54009804d0ec61d8402e890103fa13d44ad8483025e1c22017c00504aa0014152812b0dbe061c0d59241050e00bc8918a131b7a1cf41578047017a044c1be833b02960f241189162805f) (q (ReplayFast.packedGroup 5 0x1fc12a801303420a542c586630042001c00880e900270024001800504aa004403f800f10d6004c14a858b0cc621145028dbd0042001c00280110fe233a419d8c690b561cbc152808d046227ec6ba8e69039a0a1c1bc80490c4a583a009c0030012001400382550022034419d802b050e582c5028dbd1aea0a943598d010c06021a008c007000a0024007801100b2045477c90d70026086c0b580cb01e251ac14a401380120014003801101020f2408a86df001e21ac009801b052a47d404b87c51e120a9200dc007002204ec51a84910f7e066c41b4013800a0024001801110d60f6c04083e307920cec36f800f108e47d499191dd140a27fc3e287d30fa206fc6de8c6d18b622d403e83af11d2242c13483a3024e066c00e4011800212bc0048005000e1b7c008800f00460a548e489ff18da006c009833b25720b841524023800a1b7c008801b00260cec0958d01054a00ac14383c92b45004e0038009000a003c0a982450406004c20682951de6025c152401b800a000c00580090022095436f800f0ea221ac00d82950b16198c8e48a0513fe31b462d802306760f8c2118045088a2fcc5519389011e330c3ff8639121e3a0c1db83e104e5008e0018009000a001c14a80d700433914157401b800a21ac00882550dbe003c00d833b07c60024001800b23ea4c8c8ee816302ca14dc815401b800e04e406b815702a6091408781d50826078477593770882017c9d880fd2451004e003800507e6054a008c001095e002400380050dbe003c06b833b01ba0a941e4801b040a22440088295002626c442f865f142607c4472869521be00841434013800e000c002800d001e035c36f83c900360814008829501ba0a9419d82550fa61f440098dbd11ca00840ae8287029601f40838bfd00b60d72010c007000a035c102889106761b7c02480f9004227fc636892d0d2a18940f88675102a0854131960d269100860048007040a224400788450cbe0a22009c0090016000c5028a1318a2004c2668e7d01bd004600380ff20e605fc008818d0201006e0018009000a001c00080d701ba0a9419d8255001e21ac1f1960b07b647d450289ff0f8a36f462d8bfd075e0a1c134804901f206243be812718161ddc0ad850701c206d4127400f80060024002877f0f1e016412a400d8e2e001e002800304b60b4c00080050012000c005801b052a001c37a800f0676096c26880210f060d8c37581cb050e052c011807f0b16198c4c98845060a0c0c5028a07141639244e488a50fae39ac27a84f11116003420c85bd2416269c5c540238002000c004800504b60d8c3e386eb0f06006c14a800f0dbe) (ReplayFast.packedGroup 4 0x44000801b0026000c0048007000a003c00580b90019003e002801b0026000c004800b146a003614a86630b16390c239813a801700042578001002e004400480050026002c001800f0036003426f825509a207a419d8015052a198c4c9825706020c0c5028a071c92276c4e48023185e38dc23d848109e600dc488897b02d90056000801b000a004400b801503d20a942c88029025600649208685023206ec0b54019802e001c00d8001002200140f48015054a1644014812b001a05a4023801f028208fc0898c67041a1ccca6d851904d227ac0b9826107aa433c0b0806e802b00042578005002e006c0088009000e004c001800d04aa12f4af7802111be53f43fd87fd052a1b1400a858b0cc6180412b8e432412281c23994f5139213bc71b400d8022000c0098001002e003c00480050036002c00684df04aa1f143e587cd003a0a542c5866304ae28144ff8e4911ca253c3a382af03d20cec01082a5038e0c0c182802308f61d5401b801909c1008e0048005003624cc14a402198d2001a00cc69b14ca006200ec0010022006c00b8005000e1f1425788a7035a37840c182a50b220704014401b80fe005a009c011000a0d8a008c00700221fc4009813b0d823b6439688a7026a11944f480e9015a126a009c0010012000c00280070022))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h84 h112 h113 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477628 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z302 71),(R u128 (R u112 Z3304 112) 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z3957,Z1045,Z1045⟩,Z1710,Z2363⟩,⟨⟨Z478,Z3495,Z478,Z478⟩,⟨(R u57 Z1229 57),Z4048,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,(R u52 Z2553 52)⟩,⟨⟨(R Z627 u69 69),Z3708,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1381 32),Z4134,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u112 Z2051 112),Z2754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z2894 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3898,Z876,Z876⟩,Z1545,Z2265⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3335,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3975,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2399⟩,⟨⟨Z513,Z3559,Z513,Z513⟩,⟨Z1269,Z4067,Z1269,Z1269⟩,(R u6 Z1915 6),(R u52 Z2601 52)⟩,⟨⟨(R u70 Z667 70),Z3746,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u84 Z1421 84),Z4157,(R u84 Z1421 84),(R u84 Z1421 84)⟩,(R u121 Z2100 121),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z929 84),Z3918,(R u84 Z929 84),(R u84 Z929 84)⟩,(R Z1584 u96 96),(R Z2299 u61 61)⟩,⟨⟨(R u65 Z408 65),Z3386,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z3995,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,Z2422⟩,⟨⟨(R Z552 u44 44),Z3596,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1309,Z4086,Z1309,Z1309⟩,Z1952,(R u52 Z2653 52)⟩,⟨⟨(R u7 Z703 7),Z3800,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,Z2145,Z2804⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R u84 Z1000 84) u116 116),Z3936,(R (R u84 Z1000 84) u116 116),(R (R u84 Z1000 84) u116 116)⟩,(R u1 Z1656 1),Z2334⟩,⟨⟨Z450,Z3439,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4013,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1834,(R u112 Z2483 112)⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,⟨Z1349,Z4116,Z1349,Z1349⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨(R u32 Z751 32),Z3835,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1490,(R (R Z2193 u44 44) u59 59),Z2829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3878,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1531 u96 96),Z2253⟩,⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),Z3961,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1721,(R u112 Z2368 112)⟩,⟨⟨Z490,Z3503,Z490,Z490⟩,⟨(R u57 Z1235 57),Z4053,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3715,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1388 32),Z4138,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u57 Z2067 57),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z2905 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z884 84),Z3902,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1552,Z2269⟩,⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z3979,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,(R u112 Z2409 112)⟩,⟨⟨Z522,Z3568,Z522,Z522⟩,⟨Z1274,Z4072,Z1274,Z1274⟩,(R u6 Z1923 6),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3754,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1433,Z4161,Z1433,Z1433⟩,(R u121 Z2107 121),Z2787⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z937,Z3922,Z937,Z937⟩,(R u32 Z1595 32),Z2307⟩,⟨⟨Z417,Z3408,Z417,Z417⟩,⟨(R u7 Z1127 7),Z4001,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1795,Z2434⟩,⟨⟨Z557,Z3615,Z557,Z557⟩,⟨(R Z1319 u122 122),Z4102,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1971 7),(R u52 Z2661 52)⟩,⟨⟨(R u71 Z714 71),Z3806,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,Z2161,Z2808⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3245 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,(R u65 Z1675 65),Z2339⟩,⟨⟨Z457,Z3446,Z457,Z457⟩,⟨(R u32 Z1172 32),Z4018,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1849 u116 116),(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3656,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z4120,Z1356,Z1356⟩,(R u71 Z2004 71),(R Z2725 u61 61)⟩,⟨⟨(R u112 Z778 112),Z3841,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1494 32),Z2198,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u52 Z2866 52),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3882,Z854,Z854⟩,(R u32 Z1536 32),Z2257⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3322,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z3967,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,Z2374⟩,⟨⟨Z500,Z3521,Z500,Z500⟩,⟨(R u121 Z1251 121),Z4058,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3721,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1404,Z4149,Z1404,Z1404⟩,(R u57 Z2076 57),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3908,Z898,Z898⟩,Z1573,Z2280⟩,⟨⟨(R u1 Z385 1),Z3373,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z3985,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,(R u112 Z2413 112)⟩,⟨⟨Z527,Z3574,Z527,Z527⟩,⟨(R Z1292 u58 58),Z4076,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1938 70),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z686,Z3775,Z686,Z686⟩,⟨(R Z1451 u61 61),Z4165,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2122,Z2792⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3198 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z979 84),Z3928,(R u84 Z979 84),(R u84 Z979 84)⟩,(R (R u32 Z1611 32) u64 64),Z2317⟩,⟨⟨Z431,Z3422,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4005,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z564,Z3623,Z564,Z564⟩,⟨Z1325,Z4107,Z1325,Z1325⟩,(R u7 Z1977 7),Z2700⟩,⟨⟨(R u71 Z726 71),Z3817,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R Z2167 u122 122),Z2814⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3263 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3947,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1687 u113 113),(R Z2353 u48 48)⟩,⟨⟨Z466,Z3467,Z466,Z466⟩,⟨(R u84 Z1196 84),Z4023,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨Z610,Z3665,Z610,Z610⟩,⟨(R Z1371 u123 123),Z4125,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R Z2035 u48 48),Z2736⟩,⟨⟨(R u1 Z798 1),Z3860,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,Z2207,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2883 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z3886,Z870,Z870⟩,(R u32 Z1540 32),(R u112 Z2261 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3327,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z3971,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1736,Z2394⟩,⟨⟨Z506,Z3545,Z506,Z506⟩,⟨(R u121 Z1258 121),Z4062,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1904 u69 69),(R u52 Z2595 52)⟩,⟨⟨(R u6 Z653 6),Z3737,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1411,Z4153,Z1411,Z1411⟩,(R u57 Z2083 57),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z921 u20 20),Z3912,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1579,Z2289⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z3991,Z1110,Z1110⟩,Z1777,(R u112 Z2418 112)⟩,⟨⟨Z533,Z3579,Z533,Z533⟩,⟨Z1297,Z4081,Z1297,Z1297⟩,(R u70 Z1947 70),(R u52 Z2648 52)⟩,⟨⟨(R u7 Z695 7),Z3786,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R (R Z2140 u44 44) u58 58),Z2800⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z989 84),Z3932,(R u84 Z989 84),(R u84 Z989 84)⟩,(R u1 Z1644 1),(R Z2326 u125 125)⟩,⟨⟨Z440,Z3432,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4009,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z577,Z3635,Z577,Z577⟩,⟨(R Z1345 u59 59),Z4111,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1991 71),Z2706⟩,⟨⟨(R u71 Z732 71),Z3827,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1483 32),Z2183,Z2820⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3295 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z3951,Z1037,Z1037⟩,Z1699,(R u112 Z2359 112)⟩,⟨⟨Z472,Z3472,Z472,Z472⟩,⟨(R u57 Z1220 57),Z4028,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1875 u5 5),(R u52 Z2545 52)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨Z1375,Z4129,Z1375,Z1375⟩,Z2043,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3864,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R Z2217 u123 123),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2855,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),(R u112 Z2250 112)⟩,⟨⟨(R u71 Z303 71),(R u128 (R u112 Z3307 112) 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z3958,Z1048,Z1048⟩,Z1715,Z2365⟩,⟨⟨Z480,Z3498,Z480,Z480⟩,⟨(R u57 Z1231 57),Z4049,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,(R u52 Z2554 52)⟩,⟨⟨(R Z628 u69 69),Z3710,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1382 32),Z4135,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u112 Z2054 112),Z2755⟩⟩,⟨⟨⟨Z35,Z2895,Z35,Z35⟩,⟨Z878,Z3899,Z878,Z878⟩,Z1547,(R u112 Z2266 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3337,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z3976,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1745,Z2401⟩,⟨⟨Z516,Z3563,Z516,Z516⟩,⟨Z1270,Z4068,Z1270,Z1270⟩,(R u6 Z1918 6),Z2606⟩,⟨⟨(R u70 Z668 70),Z3749,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1424 u96 96),Z4158,(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R u121 Z2102 121),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z931 84),Z3919,(R u84 Z931 84),(R u84 Z931 84)⟩,(R Z1585 u96 96),(R Z2301 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3388,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1122 7),Z3996,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1786,Z2424⟩,⟨⟨(R Z553 u44 44),Z3602,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1312,Z4087,Z1312,Z1312⟩,Z1958,(R u52 Z2655 52)⟩,⟨⟨(R u7 Z704 7),Z3801,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,Z2148,Z2805⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3235 u61 61) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R u84 Z1001 84) u116 116),Z3937,(R (R u84 Z1001 84) u116 116),(R (R u84 Z1001 84) u116 116)⟩,Z1661,Z2335⟩,⟨⟨Z451,Z3441,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4014,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1840,(R u57 Z2490 57)⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,⟨Z1351,Z4117,Z1351,Z1351⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R Z761 u48 48),Z3837,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1491,(R (R Z2194 u44 44) u59 59),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3879,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1533 u96 96),(R u112 Z2254 112)⟩,⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z3962,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1722,(R u112 Z2369 112)⟩,⟨⟨Z493,Z3505,Z493,Z493⟩,⟨Z1237,Z4054,Z1237,Z1237⟩,Z1890,Z2586⟩,⟨⟨(R u6 Z641 6),Z3716,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1391,Z4139,Z1391,Z1391⟩,(R u57 Z2070 57),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2908 u116 116),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z886 84),Z3903,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1553,Z2273⟩,⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z3980,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,(R u112 Z2410 112)⟩,⟨⟨Z524,Z3569,Z524,Z524⟩,⟨Z1275,Z4073,Z1275,Z1275⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨(R u70 Z677 70),Z3756,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1440,Z4162,Z1440,Z1440⟩,(R u121 Z2109 121),Z2788⟩⟩,⟨⟨⟨Z189,(R (R Z3182 u61 61) u64 64),Z189,Z189⟩,⟨Z939,Z3925,Z939,Z939⟩,(R u32 Z1601 32),Z2309⟩,⟨⟨Z421,Z3412,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4002,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1796,(R u112 Z2463 112)⟩,⟨⟨Z559,Z3616,Z559,Z559⟩,⟨(R Z1320 u122 122),Z4103,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),(R u52 Z2664 52)⟩,⟨⟨(R u71 Z717 71),Z3808,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),(R Z2164 u122 122),Z2809⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3246 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z3942,Z1013,Z1013⟩,(R u65 Z1679 65),Z2346⟩,⟨⟨Z459,Z3447,Z459,Z459⟩,⟨(R u32 Z1178 32),Z4020,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R Z1850 u116 116),(R u57 Z2499 57)⟩,⟨⟨(R Z605 u5 5),Z3660,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1359,Z4121,Z1359,Z1359⟩,Z2005,(R Z2726 u61 61)⟩,⟨⟨(R Z786 u96 96),Z3854,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1496 32),Z2200,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u52 Z2872 52),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3883,Z863,Z863⟩,(R u32 Z1537 32),Z2258⟩,⟨⟨Z315,Z3323,Z315,Z315⟩,⟨(R u6 Z1065 6),Z3968,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1730,Z2380⟩,⟨⟨Z501,Z3522,Z501,Z501⟩,⟨(R u121 Z1252 121),Z4059,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1901 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3722,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1405,Z4150,Z1405,Z1405⟩,(R u57 Z2078 57),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3909,Z913,Z913⟩,Z1575,Z2281⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3986,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,(R u112 Z2414 112)⟩,⟨⟨Z528,Z3575,Z528,Z528⟩,⟨(R Z1293 u58 58),Z4078,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1940 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3776,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1452 u61 61),Z4166,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2124,Z2793⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u128 Z3199 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z982 84),Z3929,(R u84 Z982 84),(R u84 Z982 84)⟩,(R (R u32 Z1612 32) u64 64),Z2320⟩,⟨⟨Z433,Z3424,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4006,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u52 Z1802 52),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z574,Z3625,Z574,Z574⟩,⟨Z1334,Z4108,Z1334,Z1334⟩,(R u7 Z1978 7),Z2701⟩,⟨⟨(R u71 Z727 71),Z3823,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R Z2168 u122 122),Z2815⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3291 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z3948,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,(R u112 Z2356 112)⟩,⟨⟨Z468,Z3469,Z468,Z468⟩,⟨(R u84 Z1202 84),Z4025,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,⟨(R Z1372 u123 123),Z4126,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2038,Z2742⟩,⟨⟨(R u1 Z800 1),Z3861,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1506,Z2209,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z2887 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z872 84),Z3895,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u32 Z1541 32),(R u112 Z2262 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3328,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z3972,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1741,Z2395⟩,⟨⟨Z507,Z3546,Z507,Z507⟩,⟨(R u121 Z1260 121),Z4063,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1905,(R u52 Z2597 52)⟩,⟨⟨Z656,Z3739,Z656,Z656⟩,⟨(R u84 Z1415 84),Z4154,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u121 Z2093 121),Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z925 84),Z3915,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1581 u96 96),Z2291⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z3992,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,Z2419⟩,⟨⟨Z548,Z3589,Z548,Z548⟩,⟨Z1298,Z4083,Z1298,Z1298⟩,(R u70 Z1949 70),(R u52 Z2649 52)⟩,⟨⟨(R u7 Z697 7),Z3787,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R (R Z2141 u44 44) u58 58),Z2801⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3231,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z991 84),Z3933,(R u84 Z991 84),(R u84 Z991 84)⟩,(R u1 Z1647 1),(R Z2327 u125 125)⟩,⟨⟨Z442,Z3433,Z442,Z442⟩,⟨(R u71 Z1150 71),Z4010,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,⟨(R Z1346 u59 59),Z4112,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1993 71),Z2707⟩,⟨⟨Z735,Z3829,Z735,Z735⟩,(R u32 Z1485 32),Z2188,Z2821⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 (R u112 Z3296 112) 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z3952,Z1039,Z1039⟩,Z1701,Z2360⟩,⟨⟨Z473,Z3488,Z473,Z473⟩,⟨(R u57 Z1223 57),Z4029,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),Z2547⟩,⟨⟨Z619,Z3691,Z619,Z619⟩,⟨(R u32 Z1376 32),Z4130,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u112 Z2045 112),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3866,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R Z2219 u123 123),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2856,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1529 u96 96),Z2251⟩,⟨⟨(R u71 Z308 71),(R u128 (R Z3312 u96 96) 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z3959,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,(R u112 Z2366 112)⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,⟨(R u57 Z1232 57),Z4051,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,(R u52 Z2557 52)⟩,⟨⟨Z633,Z3712,Z633,Z633⟩,⟨Z1385,Z4136,Z1385,Z1385⟩,Z2060,Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z2899 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3900,Z880,Z880⟩,Z1549,(R u112 Z2267 112)⟩,⟨⟨Z368,Z3339,Z368,Z368⟩,⟨(R u70 Z1089 70),Z3977,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,(R Z2404 u48 48)⟩,⟨⟨Z519,Z3564,Z519,Z519⟩,⟨Z1271,Z4070,Z1271,Z1271⟩,(R u6 Z1920 6),Z2607⟩,⟨⟨(R u70 Z670 70),Z3750,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1428,Z4159,Z1428,Z1428⟩,(R u121 Z2104 121),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z933 84),Z3920,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u32 Z1589 32),(R Z2302 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3390,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z3997,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1789,Z2425⟩,⟨⟨Z555,Z3613,Z555,Z555⟩,⟨(R Z1317 u122 122),Z4088,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),(R u52 Z2658 52)⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,Z2150,Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3236 u59 59) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R u84 Z1002 84) u116 116),Z3938,(R (R u84 Z1002 84) u116 116),(R (R u84 Z1002 84) u116 116)⟩,(R u65 Z1670 65),Z2336⟩,⟨⟨Z453,Z3443,Z453,Z453⟩,⟨Z1158,Z4016,Z1158,Z1158⟩,(R Z1846 u116 116),(R u57 Z2493 57)⟩,⟨⟨Z599,Z3652,Z599,Z599⟩,⟨Z1353,Z4118,Z1353,Z1353⟩,(R u71 Z2002 71),Z2723⟩,⟨⟨(R u112 Z769 112),Z3839,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1492 32),(R (R Z2195 u44 44) u59 59),Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u52 Z2860 52),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z840 u113 113),Z3880,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1534,(R u112 Z2255 112)⟩,⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z3965,Z1057,Z1057⟩,Z1724,(R u112 Z2371 112)⟩,⟨⟨Z495,Z3517,Z495,Z495⟩,⟨(R u121 Z1246 121),Z4056,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1892,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3718,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u32 Z1394 32),Z4147,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2072 57),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3904,Z889,Z889⟩,Z1571,Z2276⟩,⟨⟨(R u1 Z377 1),Z3353,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z3983,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,(R u112 Z2411 112)⟩,⟨⟨Z525,Z3570,Z525,Z525⟩,⟨Z1277,Z4074,Z1277,Z1277⟩,(R u6 Z1925 6),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3757,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1449,Z4163,Z1449,Z1449⟩,Z2112,Z2790⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3183 u58 58) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z3926,Z942,Z942⟩,(R (R u32 Z1609 32) u64 64),Z2313⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4003,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1797,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z562,Z3619,Z562,Z562⟩,⟨(R Z1321 u122 122),Z4104,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),(R u52 (R Z2670 u20 20) 52)⟩,⟨⟨(R u71 Z720 71),Z3811,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),Z2165,Z2810⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3247 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3943,Z1019,Z1019⟩,(R u65 Z1681 65),Z2348⟩,⟨⟨Z460,Z3456,Z460,Z460⟩,⟨(R Z1186 u20 20),Z4021,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R Z1851 u116 116),(R u57 Z2502 57)⟩,⟨⟨Z607,Z3661,Z607,Z607⟩,⟨Z1365,Z4122,Z1365,Z1365⟩,Z2011,Z2729⟩,⟨⟨Z792,Z3858,Z792,Z792⟩,(R u32 Z1497 32),Z2201,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z866 u20 20),Z3884,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u32 Z1538 32),Z2259⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3324,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z3969,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1731,Z2382⟩,⟨⟨Z503,Z3524,Z503,Z503⟩,⟨(R u121 Z1255 121),Z4060,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1902 u69 69),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3733,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u84 Z1409 84),Z4151,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u57 Z2080 57),Z2768⟩⟩,⟨⟨⟨Z88,(R u121 Z2944 121),Z88,Z88⟩,⟨Z916,Z3910,Z916,Z916⟩,Z1576,Z2283⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨(R u70 Z1103 70),Z3987,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,(R u112 Z2415 112)⟩,⟨⟨Z530,Z3577,Z530,Z530⟩,⟨(R Z1294 u58 58),Z4079,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1941 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3778,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1453 u61 61),Z4167,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2135,Z2796⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 Z3200 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z983 84),Z3930,(R u84 Z983 84),(R u84 Z983 84)⟩,(R (R u32 Z1613 32) u64 64),(R Z2323 u125 125)⟩,⟨⟨Z434,Z3425,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4007,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z575,Z3632,Z575,Z575⟩,⟨Z1339,Z4109,Z1339,Z1339⟩,Z1979,Z2703⟩,⟨⟨(R u71 Z729 71),Z3824,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R Z2169 u122 122),Z2817⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3292 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z3949,Z1032,Z1032⟩,Z1695,(R u112 Z2357 112)⟩,⟨⟨Z469,Z3470,Z469,Z469⟩,⟨(R Z1213 u96 96),Z4026,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1869,Z2541⟩,⟨⟨Z613,Z3682,Z613,Z613⟩,⟨(R Z1373 u123 123),Z4127,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u112 Z2039 112),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3862,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2211,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2889,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z873 84),Z3896,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u32 Z1543 32),Z2263⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3331,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z3973,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1742,Z2396⟩,⟨⟨Z510,Z3547,Z510,Z510⟩,⟨(R u121 Z1261 121),Z4065,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1912 6),(R u52 Z2598 52)⟩,⟨⟨(R u70 Z661 70),Z3742,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u84 Z1416 84),Z4155,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u121 Z2096 121),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3097 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z926 84),Z3916,(R u84 Z926 84),(R u84 Z926 84)⟩,(R Z1582 u96 96),Z2294⟩,⟨⟨(R u65 Z403 65),Z3384,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z3993,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,Z2420⟩,⟨⟨(R Z550 u44 44),Z3591,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1306,Z4084,Z1306,Z1306⟩,(R u70 Z1950 70),(R u52 Z2650 52)⟩,⟨⟨(R u7 Z700 7),Z3789,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,(R Z2142 u58 58),Z2802⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z998 84),Z3934,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u1 Z1650 1),(R Z2328 u125 125)⟩,⟨⟨Z443,Z3434,Z443,Z443⟩,⟨(R u71 Z1152 71),Z4011,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1829,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z579,Z3642,Z579,Z579⟩,⟨(R Z1347 u59 59),Z4113,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),Z2712⟩,⟨⟨Z739,Z3830,Z739,Z739⟩,Z1487,(R (R Z2191 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R u112 Z3298 112) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z3955,Z1041,Z1041⟩,Z1704,Z2361⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4030,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2548⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,⟨Z1378,Z4131,Z1378,Z1378⟩,(R u112 Z2048 112),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3868,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,(R Z2220 u123 123),Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2857,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3877,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u96 96),Z2252⟩,⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z3960,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,(R u112 Z2367 112)⟩,⟨⟨Z484,Z3501,Z484,Z484⟩,⟨(R u57 Z1234 57),Z4052,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2560⟩,⟨⟨(R u6 Z635 6),Z3713,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1387 32),Z4137,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2064,Z2757⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z2900 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z882 84),Z3901,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1550,(R u112 Z2268 112)⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z3978,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1748,(R Z2406 u48 48)⟩,⟨⟨Z521,Z3566,Z521,Z521⟩,⟨Z1272,Z4071,Z1272,Z1272⟩,(R u6 Z1921 6),Z2610⟩,⟨⟨(R u70 Z673 70),Z3752,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1431,Z4160,Z1431,Z1431⟩,(R u121 Z2106 121),Z2786⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z935,Z3921,Z935,Z935⟩,(R u32 Z1590 32),Z2304⟩,⟨⟨(R u65 Z412 65),Z3403,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1126 7),Z3998,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1794,Z2427⟩,⟨⟨Z556,Z3614,Z556,Z556⟩,⟨(R Z1318 u122 122),Z4089,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),(R u52 Z2659 52)⟩,⟨⟨Z709,Z3805,Z709,Z709⟩,Z1468,Z2158,Z2807⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3237 u59 59) u61 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R u84 Z1003 84) u116 116),Z3940,(R (R u84 Z1003 84) u116 116),(R (R u84 Z1003 84) u116 116)⟩,(R u65 Z1673 65),Z2337⟩,⟨⟨Z454,Z3445,Z454,Z454⟩,⟨Z1163,Z4017,Z1163,Z1163⟩,(R Z1848 u116 116),(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3654,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1354,Z4119,Z1354,Z1354⟩,(R u71 Z2003 71),(R Z2724 u61 61)⟩,⟨⟨(R u112 Z772 112),Z3840,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1493 32),(R Z2196 u59 59),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3881,Z845,Z845⟩,(R u32 Z1535 32),(R u112 Z2256 112)⟩,⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z3966,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1725,Z2372⟩,⟨⟨Z496,Z3519,Z496,Z496⟩,⟨(R u121 Z1249 121),Z4057,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1895,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3719,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u84 Z1403 84),Z4148,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u57 Z2074 57),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3907,Z896,Z896⟩,Z1572,Z2278⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z3984,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,(R u112 Z2412 112)⟩,⟨⟨Z526,Z3572,Z526,Z526⟩,⟨(R Z1291 u58 58),Z4075,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1935 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z682,Z3763,Z682,Z682⟩,⟨(R Z1450 u61 61),Z4164,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2117,Z2791⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3184 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z3927,Z950,Z950⟩,(R (R u32 Z1610 32) u64 64),Z2315⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨Z1132,Z4004,Z1132,Z1132⟩,Z1798,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z563,Z3620,Z563,Z563⟩,⟨Z1322,Z4106,Z1322,Z1322⟩,(R u7 Z1976 7),(R u52 (R Z2673 u20 20) 52)⟩,⟨⟨(R u71 Z723 71),Z3816,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R Z2166 u122 122),Z2811⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3257,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3944,Z1022,Z1022⟩,(R u65 Z1684 65),(R Z2351 u48 48)⟩,⟨⟨Z463,Z3462,Z463,Z463⟩,⟨Z1193,Z4022,Z1193,Z1193⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨Z609,Z3663,Z609,Z609⟩,⟨(R Z1370 u123 123),Z4123,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z2033 u48 48),Z2730⟩,⟨⟨(R u1 Z795 1),Z3859,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2203,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u52 Z2878 52),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z868 u20 20),Z3885,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u32 Z1539 32),(R u112 Z2260 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3325,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z3970,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1733,Z2393⟩,⟨⟨Z504,Z3540,Z504,Z504⟩,⟨(R u121 Z1257 121),Z4061,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1903 u69 69),Z2594⟩,⟨⟨(R u6 Z651 6),Z3735,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u84 Z1410 84),Z4152,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u57 Z2081 57),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u20 20),Z3911,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1578,Z2287⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z3988,Z1105,Z1105⟩,Z1775,(R u112 Z2416 112)⟩,⟨⟨Z532,Z3578,Z532,Z532⟩,⟨(R Z1295 u58 58),Z4080,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3780,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),(R (R Z2138 u44 44) u58 58),Z2797⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3209 u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z985 84),Z3931,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1640,(R Z2325 u125 125)⟩,⟨⟨Z437,Z3427,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4008,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1821 u44 44),(R u112 Z2474 112)⟩,⟨⟨Z576,Z3633,Z576,Z576⟩,⟨(R Z1344 u59 59),Z4110,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1988 71),Z2704⟩,⟨⟨(R u71 Z730 71),Z3825,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1482 32),Z2170,Z2818⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 (R u112 Z3293 112) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3950,Z1035,Z1035⟩,Z1698,(R u112 Z2358 112)⟩,⟨⟨Z471,Z3471,Z471,Z471⟩,⟨Z1216,Z4027,Z1216,Z1216⟩,(R Z1874 u5 5),(R u52 Z2544 52)⟩,⟨⟨Z616,Z3684,Z616,Z616⟩,⟨(R Z1374 u123 123),Z4128,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u112 Z2042 112),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3863,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2214,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z2893 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z875 84),Z3897,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u32 Z1544 32),Z2264⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3333,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3974,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1743,Z2398⟩,⟨⟨Z512,Z3550,Z512,Z512⟩,⟨Z1263,Z4066,Z1263,Z1263⟩,(R u6 Z1914 6),(R u52 Z2600 52)⟩,⟨⟨(R u70 Z664 70),Z3743,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1417,Z4156,Z1417,Z1417⟩,(R u121 Z2098 121),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z928 84),Z3917,(R u84 Z928 84),(R u84 Z928 84)⟩,(R Z1583 u96 96),(R Z2297 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z3994,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2421⟩,⟨⟨(R Z551 u44 44),Z3593,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1307,Z4085,Z1307,Z1307⟩,(R u70 Z1951 70),(R u52 Z2652 52)⟩,⟨⟨(R u7 Z701 7),Z3795,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R (R Z2143 u44 44) u58 58),Z2803⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R u84 Z999 84) u116 116),Z3935,(R (R u84 Z999 84) u116 116),(R (R u84 Z999 84) u116 116)⟩,(R u1 Z1653 1),Z2329⟩,⟨⟨Z448,Z3437,Z448,Z448⟩,⟨(R u71 Z1153 71),Z4012,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1832,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,⟨(R Z1348 u59 59),Z4114,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1997 71),Z2713⟩,⟨⟨(R u32 Z745 32),Z3833,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1488,(R Z2192 u44 44),Z2824⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 (R u112 Z3302 112) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z3956,Z1043,Z1043⟩,Z1707,Z2362⟩,⟨⟨Z477,Z3491,Z477,Z477⟩,⟨(R u57 Z1226 57),Z4031,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2551⟩,⟨⟨Z625,Z3707,Z625,Z625⟩,⟨Z1379,Z4133,Z1379,Z1379⟩,Z2049,Z2753⟩,⟨⟨(R u1 Z811 1),Z3873,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R Z2221 u123 123),Z2853⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477628 ok2477628)
