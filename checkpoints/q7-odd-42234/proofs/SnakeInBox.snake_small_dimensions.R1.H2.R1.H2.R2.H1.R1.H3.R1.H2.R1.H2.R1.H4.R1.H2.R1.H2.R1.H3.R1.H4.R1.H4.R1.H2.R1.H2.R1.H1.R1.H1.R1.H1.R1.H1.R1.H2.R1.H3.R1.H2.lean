import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2022970 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224653533) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 15033475168) (lf 1351843) (lf 1351843)) (lf 4362592303) (lf 8265118743802991411352)) (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 14227767313) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 7822230220957683957892) (lf 3178813) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 136351522422836) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 1925351)) (node (node (lf 6241394717) (lf 3457381) (lf 6241394717) (lf 6241394717)) (node (lf 34638710399003) (lf 138553095848026) (lf 34638710399003) (lf 34638710399003)) (lf 6107603027) (lf 139104127590573))) (node (node (node (lf 1597587) (lf 141304358887647) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 1105937) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 120960977551514)) (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 16643981329) (lf 15906218155) (lf 15906218155)) (lf 8412634141899923931268) (lf 140202833862871)) (node (node (lf 963857191877664902) (lf 3227975) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (lf 14027432139) (lf 7449927751)) (node (node (lf 2214846487) (lf 3375481) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 15435956326) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545656852) (lf 140203773485287))) (node (node (node (lf 581639) (lf 141304224751809) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 14362001415) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421881) (lf 68725718556749)) (node (node (lf 3422724115) (lf 3227941) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 126454038577176) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 9371950412022486253726)) (node (node (lf 101715094446217) (lf 3342673) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 125357748158536) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 6912811049)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 1540278906820018198) (lf 7584194641))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 792726454291169416) (lf 16912449543) (lf 792726454291169416) (lf 792726454291169416)) (lf 9445602263833815416992) (lf 123709890928797)) (node (node (lf 46732801155093) (lf 3260721) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 15704850472) (lf 62126769446959) (lf 62126769446959)) (lf 119310502109321) (lf 141302345490641)) (node (node (lf 120407194837147) (lf 3539291) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279119897) (lf 139652204838996) (lf 66524279119897) (lf 66524279119897)) (lf 8781650092566125297862) (lf 16040943787)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 136904298930391) (lf 140754200232120)))) (node (node (node (node (lf 548871) (lf 140754468831452) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 51133398278171)) (node (node (lf 385031) (lf 3260687) (lf 385031) (lf 385031)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 69825498701855)) (node (node (lf 2080579607) (lf 3375425) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 109963645616186) (lf 417811) (lf 417811)) (lf 1053955576194228418) (lf 1925283)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (node (lf 94902964506261946789871642) (lf 15705309280) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 5839151171) (lf 1135037413930401964))) (node (node (node (lf 73733) (lf 140754603065566) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 11274616839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287689374) (lf 53332555817037)) (node (node (lf 1187857) (lf 3490073) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 17046683665) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 31338296188951) (lf 3408201) (lf 31338296188951) (lf 31338296188951)) (node (lf 101167217803412) (lf 123158187999296) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 16040911047)) (node (node (lf 4228112411) (lf 3473785) (lf 4228112411) (lf 4228112411)) (node (lf 35738222026805) (lf 1917040) (lf 35738222026805) (lf 35738222026805)) (lf 121510330671253) (lf 140203773452463))) (node (node (node (lf 1630343) (lf 9482770506747171569856) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 15033171975) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 105181121517887267174711324)) (node (node (lf 5570256915) (lf 3227943) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 138548666662936) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 53332689952801)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 136352864600136) (lf 8120639541) (lf 8120639541)) (lf 7449731143) (lf 8121000009)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 122610110881943) (lf 1007699))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (node (lf 32438747504683) (lf 10200743953) (lf 32438747504683) (lf 32438747504683)) (lf 5033746499) (lf 139103053717661)) (node (node (lf 83418980840616371454885892) (lf 3473717) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91880723694654925561987088) (lf 139649252048936) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 936859236700815496) (lf 141302345474209)) (node (node (lf 102815008776339) (lf 3277151) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288703145) (lf 126458199326806) (lf 106115288703145) (lf 106115288703145)) (lf 53331750395977) (lf 1941613)) (node (node (lf 8265006124671624773776) (lf 12483338298) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971885) (lf 136903762043033) (lf 8523833435)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 1089648) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 104576584816600607743361050)) (node (node (lf 647215) (lf 3178773) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 15301640209) (lf 4094042157) (lf 4094042157)) (lf 117111478853827) (lf 69825364418639)) (node (node (lf 5838725143) (lf 3522881) (lf 5838725143) (lf 5838725143)) (node (lf 33538661834773) (lf 123157785346106) (lf 33538661834773) (lf 33538661834773)) (lf 7315497035) (lf 7315693605)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (node (lf 94905178115550791936065562) (lf 139653010145376) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1744981) (lf 62129856897103))) (node (node (node (lf 1122437) (lf 140203706269886) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 35738356260897) (lf 51133398294557)) (node (node (lf 663569) (lf 3244315) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 10330428900450345598984) (lf 3162443) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4228276247) (lf 12885819456) (lf 4228276247) (lf 4228276247)) (lf 15906480325) (lf 8121016421)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (node (lf 33539064504365) (lf 16643981424) (lf 33539064504365) (lf 33539064504365)) (lf 120960574849172) (lf 1144045712696787118))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670245) (lf 15435874311) (lf 3288670245) (lf 3288670245)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3457321) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 105564391079976) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 1585320401457250336)) (node (node (lf 7969822190145161576584) (lf 3424599) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825541145) (lf 119860995244116) (lf 3825541145) (lf 3825541145)) (lf 14966989007) (lf 8121098281)) (node (node (lf 35736342732825) (lf 1106053) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 118761685827734) (lf 2039929))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 12080021521) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 117108525670547) (lf 3408183) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783081) (lf 116560312827956) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 837756402579759250) (lf 3408225) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614280857) (lf 138552827412566) (lf 136901614280857) (lf 136901614280857)) (lf 101553901350691461298487312) (lf 68727060930605)) (node (node (lf 2617548835) (lf 13422862408) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697948) (lf 136903762026697) (lf 68727731888189)))) (node (node (node (node (lf 1204359) (lf 1720444884831944766) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 1695889) (lf 3326229) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 1916945) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3227973) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608782356) (lf 12483166266) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755205) (lf 15369543845)) (node (node (lf 14832345237) (lf 3473779) (lf 14832345237) (lf 14832345237)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293) (lf 69826438291535))) (node (node (node (lf 1105927) (lf 141304358969569) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 13422362631) (lf 3154436131) (lf 3154436131)) (lf 11806208975238779568176) (lf 68725987057749)) (node (node (lf 1712273) (lf 3277089) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 117657945423896) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 101715631349911) (lf 3342667) (lf 101715631349911) (lf 101715631349911)) (node (lf 1396149973103820822) (lf 116561655005256) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 5436465227) (lf 7584145481)) (node (node (lf 14966595743) (lf 3441021) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860061) (lf 139654620758136) (lf 68723570860061) (lf 68723570860061)) (lf 47834326425623) (lf 62129856946225))) (node (node (node (lf 7379382255801213173892) (lf 3260675) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 917511) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595545776) (lf 139103053766861)) (node (node (lf 46730922074131) (lf 3260715) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 119858042454056) (lf 16040583343) (lf 16040583343)) (lf 12101424440460528091144) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3359067) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953542169) (lf 15705210964) (lf 35737953542169) (lf 35737953542169)) (lf 16040714443) (lf 131407546245291)) (node (node (lf 87045020344130017658339344) (lf 1187973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021045) (lf 119311441764553) (lf 17181909176))) (node (node (node (lf 1679493) (lf 3195149) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 12885426193) (lf 102816082649251) (lf 102816082649251)) (lf 1663171) (lf 53332690034775)) (node (node (lf 117110136316053) (lf 3359035) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544912) (lf 125356405981236) (lf 864788446912544912) (lf 864788446912544912)) (lf 120410416455883) (lf 1892581)) (node (node (lf 4093878299) (lf 3539297) (lf 4093878299) (lf 4093878299)) (node (lf 136901614182553) (lf 126458467762266) (lf 136901614182553) (lf 136901614182553)) (lf 941365585509941392) (lf 139104127639781)) (node (node (lf 3422904355) (lf 14362386518) (lf 3422904355) (lf 3422904355)) (lf 4362592315) (lf 123709622395033) (lf 1711436586065559612))))) (node (node (node (node (node (lf 548869) (lf 141304224653501) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 15301640197) (lf 11476983971) (lf 11476983971)) (lf 4362592287) (lf 9150593986187843141784)) (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 14228267092) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042021443) (lf 69825498701911)) (node (node (lf 7822230220957885309060) (lf 3277117) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187603) (lf 138550545711156) (lf 3557187603) (lf 3557187603)) (lf 129207314800843) (lf 1892547)) (node (node (lf 4093878293) (lf 3424615) (lf 4093878293) (lf 4093878293)) (node (lf 67624059232283) (lf 139652607492186) (lf 67624059232283) (lf 67624059232283)) (lf 5704933443) (lf 1135037413930598604))) (node (node (node (lf 1597603) (lf 141304358887615) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 1187975) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 122060489179290)) (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 8412670170696942895236) (lf 123710025162911)) (node (node (lf 963857191810515078) (lf 3260743) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 6912794663)) (node (node (lf 4228128799) (lf 3408249) (lf 4228128799) (lf 4228128799)) (node (lf 103366643761306) (lf 136354877866086) (lf 103366643761306) (lf 103366643761306)) (lf 121510599237829) (lf 140203773485263))) (node (node (node (lf 1122439) (lf 141304224555201) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744829) (lf 68725718556701)) (node (node (lf 5570207763) (lf 3309861) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 15704719384) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 1843297)) (node (node (lf 119307280490633) (lf 3375445) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543157) (lf 126457259802696) (lf 4362543157) (lf 4362543157)) (lf 6375989323) (lf 8121098341)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 1540282755446259734) (lf 7584194609))) (node (node (node (lf 237573) (lf 3416479) (lf 237573) (lf 237573)) (node (lf 828755251310133384) (lf 16912539772) (lf 828755251310133384) (lf 828755251310133384)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 11275206696) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013001) (lf 141302345490593)) (node (node (lf 102814874558611) (lf 3277149) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953443865) (lf 119861129461846) (lf 35737953443865) (lf 35737953443865)) (lf 1712209) (lf 131407411765419)) (node (node (lf 123708011454617) (lf 12080021509) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 123709622509721) (lf 8523849851)))) (node (node (node (node (lf 286739) (lf 140754468831420) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 1916933) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 104576584825608357357961290)) (node (node (lf 647175) (lf 3293455) (lf 647175) (lf 647175)) (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 97926090784102505085681668) (lf 69825364451415)) (node (node (lf 47830836387863) (lf 3408193) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 116560715481146) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 1053968771944300706)) (node (node (lf 10537361557) (lf 3309935) (lf 10537361557) (lf 10537361557)) (node (lf 94905178124558541550665770) (lf 15033303136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151123) (lf 1135037413527748780))) (node (node (node (lf 172037) (lf 140754603065534) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 11275395112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019871287591070) (lf 68725987057755)) (node (node (lf 139273) (lf 3522841) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 17046839422) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 10330320810210796666888) (lf 3424585) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103366241058964) (lf 125357211287616) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 15503777959)) (node (node (lf 6375596059) (lf 3506553) (lf 6375596059) (lf 6375596059)) (node (lf 35738222026797) (lf 16644915320) (lf 35738222026797) (lf 35738222026797)) (lf 120960776315076) (lf 1144045712696983758))) (node (node (node (lf 1122313) (lf 1157564759124213952) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 15033491552) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171361) (lf 123709890978005)) (node (node (lf 82814444134824463330082835) (lf 3309863) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 139648178307096) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 1585320401457348688)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543145) (lf 138551887888456) (lf 4362543145) (lf 4362543145)) (lf 7449862223) (lf 8120999977)) (node (node (lf 35736342749209) (lf 57349) (lf 35736342749209) (lf 35736342749209)) (lf 95509714816837451367415836) (lf 122609976533143) (lf 1007667))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 32438613270563) (lf 10201735192) (lf 32438613270563) (lf 32438613270563)) (lf 5570617411) (lf 9298167940976811344076)) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 102266661453876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 972888033719779464) (lf 141302345375905)) (node (node (lf 120407194820755) (lf 3318163) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184565) (lf 15705227350) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 8265006124671624741008) (lf 12885426181) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971869) (lf 123709622493385) (lf 8523833403)))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 16643981317) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 122610379350219)) (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 15302008932) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 125356808634426) (lf 31339638464533) (lf 31339638464533)) (lf 5436448837) (lf 1603340847750348836)) (node (node (lf 12684894365) (lf 3359091) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124557991190806554) (lf 126459138850916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 51132995625029) (lf 62129856897071))) (node (node (node (lf 1220741) (lf 141304359002361) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 12483354682) (lf 2751782947) (lf 2751782947)) (lf 35738356228129) (lf 68725718605901)) (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 105563317338136) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 10330428900450345582600) (lf 3195211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3422871575) (lf 136352327729216) (lf 3422871575) (lf 3422871575)) (lf 15906611405) (lf 6913040457)) (node (node (lf 10805829787) (lf 3375485) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504349) (lf 16912449648) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573102740) (lf 1144045712428351662))) (node (node (node (lf 79791760605864921497911300) (lf 3195139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89462576903014139050622984) (lf 15436144742) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728417) (lf 121510733455565)) (node (node (lf 84672462880915) (lf 3162411) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452267) (lf 109962437656616) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 1585320401323032608)) (node (node (lf 7969822190145161560200) (lf 3473751) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8120639529) (lf 123159530176596) (lf 8120639529) (lf 8120639529)) (lf 16040730831) (lf 7583899689)) (node (node (lf 53328528777241) (lf 139269) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472891) (lf 999917878962077846) (lf 25233924152))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 12080783412) (lf 129204361732267) (lf 129204361732267)) (lf 1614019) (lf 9298154428528259072156)) (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 117659824472116) (lf 106114751766697) (lf 106114751766697)) (lf 43435877294147) (lf 9445746397716005126304)) (node (node (lf 981871590655615122) (lf 3440993) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288604825) (lf 139652339056726) (lf 106115288604825) (lf 106115288604825)) (lf 123709085573321) (lf 68726792429645)) (node (node (lf 2885984291) (lf 14227767301) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 119311307448473) (lf 68726792364093)))) (node (node (node (node (lf 1335431) (lf 14093884496544365527102) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 122060556427466)) (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 1917073) (lf 11879686315) (lf 11879686315)) (lf 125908377215173) (lf 140202833862875)) (node (node (lf 118208171532435) (lf 3260741) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363446580124630417428) (lf 136351925076026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497029) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3506547) (lf 14832607389) (lf 14832607389)) (node (lf 105015911211163) (lf 138553766936676) (lf 105015911211163) (lf 105015911211163)) (lf 1531274456545771588) (lf 69826438291503))) (node (node (node (lf 73735) (lf 141304358969537) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 13422878792) (lf 6912532515) (lf 6912532515)) (lf 11806208975238779568160) (lf 53332555767837)) (node (node (lf 1204243) (lf 3457315) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 119856968712216) (lf 3154468903) (lf 3154468903)) (lf 118210990497987) (lf 9371954918371161194654)) (node (node (lf 101715094462601) (lf 3391821) (lf 101715094462601) (lf 101715094462601)) (node (lf 1396146674166186006) (lf 117661166649416) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 5436465223) (lf 7584145449)) (node (node (lf 10671579287) (lf 3506557) (lf 10671579287) (lf 10671579287)) (node (lf 35738221977645) (lf 139654889193596) (lf 35738221977645) (lf 35738221977645)) (lf 52232641372183) (lf 7584211025))) (node (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 1106032) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545760) (lf 139103053766813)) (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 123156577386536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 123710025179345)) (node (node (lf 10404224882845128286226) (lf 3391835) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524816023605) (lf 14227996756) (lf 66524816023605) (lf 66524816023605)) (lf 14966972615) (lf 15906726059)) (node (node (lf 87046200935750735069642768) (lf 10200743941) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021037) (lf 136903762043093) (lf 140754200232120))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 12886089792) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 53332690034767)) (node (node (lf 117110136348821) (lf 3391803) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446912512144) (lf 126455917625396) (lf 864788446912512144) (lf 864788446912512144)) (lf 129206509478091) (lf 1925349)) (node (node (lf 6241361947) (lf 3375461) (lf 6241361947) (lf 6241361947)) (node (lf 864792845361676440) (lf 15705260122) (lf 864792845361676440) (lf 864792845361676440)) (lf 1008921229322190992) (lf 139104127639757)) (node (node (lf 10699336765825203077155) (lf 14630469637) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 35738356244527) (lf 136904298930329) (lf 14020088513050138345532))))) (node (node (node (node (node (lf 155655) (lf 141304224522429) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 15301910628) (lf 1368227) (lf 1368227)) (lf 8523358271) (lf 1794139)) (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 14362001425) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 53332690001951)) (node (node (lf 1237015) (lf 3309885) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 139650057355316) (lf 483379) (lf 483379)) (lf 129207314768067) (lf 1892515)) (node (node (lf 6241361941) (lf 3457383) (lf 6241361941) (lf 6241361941)) (node (lf 34638576115739) (lf 125359358771296) (lf 34638576115739) (lf 34638576115739)) (lf 5704933395) (lf 1135037413930598572))) (node (node (node (lf 873787397950718084) (lf 141304358756543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 10200743943) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299262110) (lf 1810525)) (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 140202833862863)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 103366442524836) (lf 117660629778496) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 61029808136231)) (node (node (lf 6375612447) (lf 3424633) (lf 6375612447) (lf 6375612447)) (node (lf 104466155389082) (lf 138553901154406) (lf 104466155389082) (lf 104466155389082)) (lf 121510599237781) (lf 140203773485231))) (node (node (node (lf 1237127) (lf 141303956119745) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 14630469639) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691389089) (lf 105180088500219139439820828)) (node (node (lf 1812127763) (lf 3162407) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 10201464856) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 53332690051153)) (node (node (lf 119309428007061) (lf 3391829) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639465) (lf 15705112648) (lf 3825639465) (lf 3825639465)) (lf 7449731147) (lf 7584129097)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 12617996332616565440534) (lf 7583965233))) (node (node (node (lf 368645) (lf 3449251) (lf 368645) (lf 368645)) (node (lf 828759099802173576) (lf 17046683655) (lf 828759099802173576) (lf 828759099802173576)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 83417800140907063963435012) (lf 3391797) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 136350717116456) (lf 62126769446957) (lf 62126769446957)) (lf 972891882211819716) (lf 141302345474265)) (node (node (lf 120407060603027) (lf 3342685) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023593) (lf 123159664394326) (lf 66524816023593) (lf 66524816023593)) (lf 53331750412361) (lf 15772246187)) (node (node (lf 7084274890716363292816) (lf 12080685108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 136903762043081) (lf 8389615707)))) (node (node (node (node (lf 548883) (lf 140754468700348) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 1917061) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 104575551798932480008470554)) (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 15033171985) (lf 7315234859) (lf 7315234859)) (lf 97926681079912863791333380) (lf 69825364451407)) (node (node (lf 5838675991) (lf 3440961) (lf 5838675991) (lf 5838675991)) (node (lf 3959840787) (lf 117660227125306) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 1876069)) (node (node (lf 12684861595) (lf 3342703) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 136354475212896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107586627) (lf 1957999))) (node (node (node (lf 303109) (lf 140754602934462) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 12080021511) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 53332555816989)) (node (node (lf 270353) (lf 3162395) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 92369177608216) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 10330428900450345598996) (lf 3457353) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228325399) (lf 126456722931776) (lf 4228325399) (lf 4228325399)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 4228112407) (lf 3539321) (lf 4228112407) (lf 4228112407)) (node (lf 35738222026781) (lf 16913350780) (lf 35738222026781) (lf 35738222026781)) (lf 120960776315028) (lf 1144045712696983726))) (node (node (node (lf 40134926082057) (lf 1157563659344150720) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782949) (lf 15301640199) (lf 2751782949) (lf 2751782949)) (lf 141300197728441) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3375401) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 98967321215016) (lf 16040468655) (lf 16040468655)) (lf 8486466154191170060422) (lf 1585320401457348640)) (node (node (lf 7969822190145161576596) (lf 3359063) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362543129) (lf 139651399532616) (lf 4362543129) (lf 4362543129)) (lf 14027448523) (lf 6778593321)) (node (node (lf 53328528793625) (lf 1105925) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187765) (lf 122060287959238) (lf 679987))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1342097980676988962) (lf 11274616849) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 11880072519325024026691) (lf 8265136760400524181660)) (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494649641645491191824) (lf 105565196386356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 972891882211819656) (lf 9445746397716005191888)) (node (node (lf 120409073901723) (lf 3342687) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973658265) (lf 14362214486) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 8265006124671490523280) (lf 12885991488) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7084401006900703232156) (lf 136904298930389) (lf 8255135803)))) (node (node (node (node (lf 1335429) (lf 1720444884832075870) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341855) (lf 122610379350171)) (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 15435874321) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 105784551419033653416149022)) (node (node (lf 87421443301523) (lf 3359043) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538661720085) (lf 126456320278586) (lf 33538661720085) (lf 33538661720085)) (lf 6241787981) (lf 15906676933)) (node (node (lf 14832378013) (lf 3391859) (lf 14832378013) (lf 14832378013)) (node (lf 105016045559979) (lf 15705342052) (lf 105016045559979) (lf 105016045559979)) (lf 51132995624981) (lf 69826572574799))) (node (node (node (lf 1351813) (lf 141304359002337) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 12885426183) (lf 3154452519) (lf 3154452519)) (lf 35738356162593) (lf 68725718605853)) (node (node (lf 1319057) (lf 3178785) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 109961363914776) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3244363) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228177943) (lf 138551351017536) (lf 4228177943) (lf 4228177943)) (lf 8707854109071898132676) (lf 6913040425)) (node (node (lf 10805829783) (lf 3391869) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860085) (lf 17046683760) (lf 68723570860085) (lf 68723570860085)) (lf 1761367) (lf 7584211053))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 1916935) (lf 92919941079177) (lf 92919941079177)) (lf 141300197630113) (lf 139103053766869)) (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 116559507521576) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 123710025212121)) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 125358553464916) (lf 8120639513) (lf 8120639513)) (lf 13893198023) (lf 8120770601)) (node (node (lf 53330676293661) (lf 1187845) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 122060220711062) (lf 141303956054201))) (node (node (node (lf 1286277) (lf 3260681) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 9298167940976408625308)) (node (node (lf 99516339658901) (lf 3506487) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084346957107568115856) (lf 119858847760436) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50032947060803) (lf 9445746397715736690848)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (node (lf 136902151184553) (lf 123159932829786) (lf 136902151184553) (lf 136902151184553)) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 2886000675) (lf 14228168788) (lf 2886000675) (lf 2886000675)) (lf 9298023808193998979228) (lf 136903762026649) (lf 1711436586065690716)))) (node (node (node (node (lf 1597575) (lf 1720444884026638398) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 17046741118) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 122060556427418)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 917521) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 711652314142883974) (lf 3342661) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11363464594523139899412) (lf 138550948364346) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 129757741613220)) (node (node (lf 1302559) (lf 3539315) (lf 1302559) (lf 1302559)) (node (lf 104466222637226) (lf 139653278580836) (lf 104466222637226) (lf 104466222637226)) (lf 1531274456545771540) (lf 13503521126143398363182))) (node (node (node (lf 188423) (lf 141304358772929) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 14227767303) (lf 6912598055) (lf 6912598055)) (lf 11806208975238511067168) (lf 68725987057741)) (node (node (lf 1543675923) (lf 3522851) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 123155503644696) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 9371954918371161129118)) (node (node (lf 119309428007063) (lf 3211601) (lf 119309428007063) (lf 119309428007063)) (node (lf 1396149973103722518) (lf 119860189937736) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6376005711) (lf 8121016393)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 1540282755446358086) (lf 7584210993))) (node (node (node (lf 237585) (lf 3293443) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 16643981319) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 123709890928845)) (node (node (lf 29139004497941) (lf 3178801) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 125355600674856) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 141302345490649)) (node (node (lf 10404368998033204142098) (lf 3440987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638497305) (lf 136353669906516) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 130307900137643)) (node (node (lf 87046201075363972919820304) (lf 10201636888) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100906021021) (lf 119311441764505) (lf 16711876792))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 13422362641) (lf 129205167022243) (lf 129205167022243)) (lf 46734143692867) (lf 69825498701915)) (node (node (lf 6641530511650192507012) (lf 3440955) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434227) (lf 15704948788) (lf 434227) (lf 434227)) (lf 120410282221763) (lf 1876163)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (node (lf 1116998273120764072) (lf 14630649946) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1008921229322158224) (lf 139104127639725)) (node (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 35738356244511) (lf 136903761928345) (lf 14020088513050138345532))))) (node (node (node (node (node (lf 286727) (lf 139104127525053) (lf 286727) (lf 286727)) (node (lf 1400995) (lf 15435874309) (lf 1400995) (lf 1400995)) (lf 69823350956079) (lf 52233044189211)) (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 14362484822) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 69825498701903)) (node (node (lf 1677910035) (lf 3350935) (lf 1677910035) (lf 1677910035)) (node (lf 417827) (lf 105565599039546) (lf 417827) (lf 417827)) (lf 981897982156300482) (lf 1925315)) (node (node (lf 6241624093) (lf 3309933) (lf 6241624093) (lf 6241624093)) (node (lf 67624193450011) (lf 126458870415456) (lf 67624193450011) (lf 67624193450011)) (lf 6107619411) (lf 1067481769849749676))) (node (node (node (lf 1089541) (lf 140203773386943) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 10201653272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287689390) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3473689) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 16912621692) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 140202833862815)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366442524820) (lf 119859653066816) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 1612349146650951718)) (node (node (lf 2080595991) (lf 3449251) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (lf 119311307415701) (lf 140203773452495))) (node (node (node (lf 1368199) (lf 1157564759124410592) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 14630838362) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744825) (lf 105181121531399715726917660)) (node (node (lf 5570224147) (lf 3211559) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 136349643374616) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 53332690051105)) (node (node (lf 119309428072601) (lf 3424597) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825639449) (lf 13422690376) (lf 3825639449) (lf 3825639449)) (lf 6375989319) (lf 7584129065)) (node (node (lf 8191210140627843104918) (lf 3506559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 122610110881991) (lf 13577312605488510795824))) (node (node (node (lf 630789) (lf 3482023) (lf 630789) (lf 630789)) (node (lf 828759099802157192) (lf 17046757502) (lf 828759099802157192) (lf 828759099802157192)) (lf 5570601027) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 138549740404776) (lf 62126769446953) (lf 62126769446953)) (lf 7969930299079227113608) (lf 141302345474257)) (node (node (lf 120409073885339) (lf 3162463) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023577) (lf 125358687682646) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 8264866511433774596240) (lf 12482723845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 119311441666201) (lf 8389615675)))) (node (node (node (node (lf 548899) (lf 139104060407996) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 917509) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 104576584825608357357961242)) (node (node (lf 647199) (lf 3522835) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 15033573472) (lf 3288703013) (lf 3288703013)) (lf 97926681115943859833552900) (lf 69825364451359)) (node (node (lf 5838659603) (lf 3506497) (lf 5838659603) (lf 5838659603)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 7315693637)) (node (node (lf 14832345243) (lf 3457393) (lf 14832345243) (lf 14832345243)) (node (lf 94905178124558541550600218) (lf 138553498501216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107586579) (lf 69826572574823))) (node (node (node (lf 565253) (lf 1153061708313116862) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 12080701492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1581121) (lf 68725718605909)) (node (node (lf 401425) (lf 3195163) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 98966247473176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834057990211) (lf 140202699612367)) (node (node (lf 10330428896601853558792) (lf 3539273) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825524759) (lf 15705047104) (lf 3825524759) (lf 3825524759)) (lf 14832738501) (lf 7584145509)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311931) (lf 17047568510) (lf 68723839311931) (lf 68723839311931)) (lf 118761551593620) (lf 1076488969238724782))) (node (node (node (lf 79790579942186610048679940) (lf 3162371) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 15301927012) (lf 3288670247) (lf 3288670247)) (lf 106115557105825) (lf 139103322218715)) (node (node (lf 10403094675) (lf 3408169) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 12986944728738600452128)) (node (node (lf 7969822186296669536392) (lf 3408215) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120705081) (lf 117661971955796) (lf 8120705081) (lf 8120705081)) (lf 14027448519) (lf 8121098313)) (node (node (lf 53330676293663) (lf 1089543) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 122060287959190) (lf 203417839091762))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 1342104577880981547) (lf 11275477032) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 13356277955) (lf 9298167940976811344028)) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 109963242962996) (lf 106114751783085) (lf 106114751783085)) (lf 972891882211803272) (lf 8302034753247350751392)) (node (node (lf 120409073868947) (lf 3375457) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 136353804124246) (lf 136901614280873) (lf 136901614280873)) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 9298023808194401697964) (lf 123709622493337) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 1720444884832075838) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 121510733373595)) (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 15436226662) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 118207768879251) (lf 3178821) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608782372) (lf 15704997946) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315529805) (lf 15906676901)) (node (node (lf 12684861589) (lf 3424627) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559963) (lf 15301738596) (lf 105016045559963) (lf 105016045559963)) (lf 46734814781461) (lf 69826572574767))) (node (node (node (lf 1613957) (lf 141304359002305) (lf 1613957) (lf 1613957)) (node (lf 6912548903) (lf 12886007872) (lf 6912548903) (lf 6912548903)) (lf 35738221944865) (lf 53332555767885)) (node (node (lf 1450129) (lf 3211553) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 116558433779736) (lf 4228259887) (lf 4228259887)) (lf 98531217821735768159698950) (lf 9371954918371161194702)) (node (node (lf 101715094462613) (lf 3260747) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396149973103820838) (lf 139650862661696) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1695823) (lf 8121098343)) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860077) (lf 138555109113976) (lf 68723570860077) (lf 68723570860077)) (lf 52232641470487) (lf 62129856946257))) (node (node (node (lf 6198790635083801870468) (lf 3227907) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 1917063) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 3244331) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 117659019165736) (lf 16040452263) (lf 16040452263)) (lf 4899528713) (lf 141302345490653)) (node (node (lf 50031738724379) (lf 3539287) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953542185) (lf 126458065109076) (lf 35737953542185) (lf 35737953542185)) (lf 14966972619) (lf 131407546245323)) (node (node (lf 53330676293657) (lf 1089553) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 123709622509781) (lf 17181909208))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 1630403) (lf 1826911)) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 797232803100295312) (lf 123157382692916) (lf 797232803100295312) (lf 797232803100295312)) (lf 1486230763086635074) (lf 9445746396616225063072)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184537) (lf 125358956118106) (lf 136902151184537) (lf 136902151184537)) (lf 8265082710607389065360) (lf 13429734148748914294828)) (node (node (lf 3422871587) (lf 14362001413) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 136904298930377) (lf 1711436586065690684)))) (node (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 999920078253801626)) (node (node (lf 1695879) (lf 3277079) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 1187952) (lf 12684992683) (lf 12684992683)) (lf 7822338331541218279556) (lf 123710025162959)) (node (node (lf 963853893275631750) (lf 3162439) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363464596172608667668) (lf 139650460008506) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100344827939109294114947140) (lf 1892455)) (node (node (lf 2214846491) (lf 3252619) (lf 2214846491) (lf 2214846491)) (node (lf 104466222637210) (lf 15705358438) (lf 104466222637210) (lf 104466222637210)) (lf 1531270608053633044) (lf 13503584177088541343790))) (node (node (node (lf 319495) (lf 141304224751841) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 14228185172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208974138999439392) (lf 68725987057693)) (node (node (lf 1812111379) (lf 3178789) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 125354526933016) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 9371954918370892693662)) (node (node (lf 88520954912905) (lf 3260753) (lf 88520954912905) (lf 88520954912905)) (node (lf 1396149972701069334) (lf 123158724870216) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449747535) (lf 8121016361)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 1540282755446358038) (lf 62129856716849))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 828759099802173604) (lf 16644104312) (lf 828759099802173604) (lf 828759099802173604)) (lf 9445602264933327044768) (lf 139103322218709)) (node (node (lf 46731190542357) (lf 3244337) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 126455112319016) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125705) (lf 123710025179297)) (node (node (lf 10404369013426501156891) (lf 3490139) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 66524279119913) (lf 138552693194836) (lf 66524279119913) (lf 66524279119913)) (lf 16040845519) (lf 16040943819)) (node (node (lf 123705863954585) (lf 11274616837) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138605) (lf 123709622509769) (lf 140754200232120))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 13422960712) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 53332690034719)) (node (node (lf 7822122132367603810436) (lf 3522875) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 12080513076) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 1876131)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (lf 5839167571) (lf 139104127590605)) (node (node (lf 11476967587) (lf 15033171973) (lf 11476967587) (lf 11476967587)) (lf 69823350956091) (lf 9150593986187843240136) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2022970 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32f633b85ce9977175c35085ce996332c4623cc4713bd31f64e989cb0fa6268443689bf1032205c2a58c7c996300bc0158cbb0f9a0bf418289e313ce33045038cbd13d60da41e68cb1139a009c19283270446085c0798a03004a13143a48cc3987e27ba660ccbd13d60da41e68cbf8e6231cc5014cbd83ae27fc3e98c93805e00ac4d089a310da218c4df89450b3e27cc2eb85cf0cee1a846494cbb866e32e665a88ee996f1acc35a80a698cb04346324cb590da32b64d087d29913192c30e4c7d8f36024a476c86b11d931964fb8c6513be04a40828333066a32b45098c8918fa281c61c89ef0df2280c3a28a0e98fb31f44f583750fba1794507873913dd32ce355882c996327cc2cf8caf99362512656cca31957281c654c7011415329e43689bf102d32964f7874f141d328e39b8a0e9943278c64fc31b193b239464dc8631933268c3e94c9787ca020264acc770fa5324e40c8a1a9923167c647c8691291323642087da991332244ff81d713d60dd4645c7d918cf20ec4208c6699131f24017802d0056178463d8c7f13e6278c2cf8c87863632164a48c8392ee23aa640c9b7128931fe1b787dc98fb075c4ff85e10fba1f5c1b7883f1072278c50b8a0f14360efc3c78c2d102d31ee2eb85cf0d421a5c50d87e913f531e64ea89cd0d42306c1d281c710620b4c0534c77934231d64e089be98e7088c1924c718d561752637c8d902b931b631587f898d72144469826c98cb04346324c69907220fc633ca1b0fc6285a464c99f119131964fb8c471426041411b8a071872318e4f78753141d318662887d8988f1cfc6238a0698bf056c3f6815c98bb0e2c47cc86d11f1316e41b880898b30bfc62bc02d00560c6a62ac4c3187d314e24d84ee98a30dac18d89e2989f1de44054c4d8be21f5a625c9eb03ae27fa624c951134e2712623c74b188b1be45014921933e2482621c093110a215446a826c988316042cf4c3f8bb2174260ccc1911c930f61f1846091b322cc42d88d904d930ee1738a0e9873130c2f285d0986f262446c4c3585fe0ed418b4c33907217ec3ed4c3187be020260fc525183d30be2ed85ce985b0bf44df89c510da2194471890911e60c6421d8127067130a62ae8c2898571564614c2d9014d309e3828024984b149c150808088db11b45c44c238a4e1882610c5bf021a2af260fc5271011307613883a09837108c21080a6983326dc4d14c178222043c5ea49859322261260ac0d50b3911fe21186b5106111b6236876508fd304e0cd839e98230e7c607c1c50c3930360b7861c9817219c4c04c09821a0ce2603c4870b35300611b833697f32af448ac10d01c216fc2ce84f197fa253223fca4b140213c448a8b910fd211fa5fbc55f0c3524562788a4b140224545c787e508ff11fc5ba4915922a2fdc407880d0e021de45fc4bf789e22a3c500818f17ca24545fb4bfb895a2cfa278cbfb08da2454278862316ea1fa45c887e5171e300460388011051301e48a84f10c462dd43f48b910fca2e3c5fbc80b0e0220cc5c38bf717152fee236891509e2188c5ba87e917221f945c787590f422e2c5c38bfb101530063ad880e89e32454236827b04ee13c45ba87e90fca2e446008b8e980b1d64410880a98031d6c4058825073d13c65478a4b140218846028b910fc62e3c278865b01012456236827b151e292c1cc8915172230045c787e516ea188c602c6b10d5e029a600c915172211b41ca8c009807218c472831898032e2c3808b8717ee20cc3b0882a97ff036c2ce4bfd90da250a5fdc83317ef1cdc5c64be98022084c5f4491588da0e6413b8a8f14021f8c3f48b8f16ea0f745fb44f18cb21882236ca8f140211b41d184f1122a2e443f187e9171e2dd41ee83db17ef18845fac65901012456278846d07460e945478a4b1402108c2108bf3014e1d9c5f78b8f0fca2dd4357862289e311b41d183a5151e292c50084f11722108c21080a709f6140c48a4bef87ba2f9248acb750fca2e3c1ee83db010113c63f18b8f07ba2fda236ca4b140211b423fc16f17d911b6236818d151e28045ba8bfb0fca2fba236c1550f961f245478a4b14022a3452489ff17fe02ec0b780d102c6033c0b48b75073a1fa43f283f717222e3c210841b17ca029c5948bf50a6e13ec2aa855709e21bec38085d5101e202c5c28b8716ca18943368833171a0d3c5e389a110da23bc48a8959066e0ce4306823b047a044408685bb01262af4442885510a60044236847f08f62ff459f4bff949628045f64bfd8be616ba5fdcb750fca2e3c5fa8a8f140206341ed80810a4a2dd43f28b8f0fd22e4437d870110122fe64198bc097ef2a3c50087e30fd22e3c5ba83db09fe02025faca8f149628043b387070e1200940b7816916ea1fa45c88bf38f4a1e8c0534bf1910a21e6036885510f12fbe5f28b8e909f213c0084bed8e0e1c240124beb80222fa6036884f135e21da5f3c9c111dd2f963be877b01012f8e357861a97c30f341cf4bdf881a205a5eec76b17b70efc3fb4bd9898617325ebc487167d2f5611d823d17a700440498853136222125e8c855179f22140494bcd90ca26e25e5c21706512f2607c85ae978f0d3c3e94bc596ae1cdc5ad4bc386920d3c5764bc1977e2e645d1872f17612efe5df8b930e6e2e5a5dfc7310e862e825dec033019e062c0b880950101) (ReplayFast.packedGroup 6 0x4cc45088a910da21a44df89ab1a4e27fc6948a1b10763422694c06313a600044e58819102e1a1c33e82c31a21349e4228d089a4b30fc2618a07046e348e4ef8d2186ea1f7268bc8cd020a00ac0148d17143620ec68fca1306aa34763e981331a3726ac68cc9771151345e017802b19fe0d441a3835513be278c5098845108227fc50b8a0f1a2e27cc31c85a1128625144a3886d10c621944df89711372205c36987b70fe9345e2ed8c7e99ff00bc01580290266228445188a910da218c43488ef137e25144d58cfe8a6f14dc4fb4c6398c6206450386770986174a686c8ef13822422676c8651349306e4d788ac8f7b26944d3890c8a6f0d344668125020a00bc01580290266228445188a910da218c43488ef137e25144d587bd07ee14dc3e98a131836286c40c83370cee1f346764c1b87ee0cdc4ea89cd005e00ac3e683050b3e279c4f98c1b0d6630ba29bc3f7114a219448688a110da26fc0d38d0d142e0fdc4ea89cd00c6274c00089cb087610f41d782b513ce056c4578855110a024c29b8c1b1436345640c854b102d3436454886913562294432890d1146218c4a288a110da26fc017802b1a1a1f4c50987d70bb627cc2d0843b1a271894685c3a710191ef64548869135622944328973121a228c431894511ca228443689bf11de0554082802f0056344c3de8a171a2e342c65bc8a510ca24344ea89cd1a2a10ec1fc89e7105620b41d282d3196d345e082802f00562fcc685ca1b080a33fe40c83370fa619dc3e68a1319db167c61789f297e710bc0d38155020a275403189d3005a00ac00089cb1a2a10ec18f840107f2278c4f3815b115e0e7c42a83d7110a024c3e98a131072283c4ff81ed0ace33b4368867b13f51ef60aa87bd17e6286c202833705fa0c1467f89e28f7b342c50d84050f7a10f2689c1a7066a344c50b88a510ca24340aa843b1a2b0e9c1d7839f13cd344e454886913562294432890d114221b44df806313a600044e58d0d17e6286c3e98a130fae17844ff843d1032205c15a854b0cfa3446049815d110a343e4d888ae97e727544e6882b105a1ad45f94d0d887a1ef450d8d0b906634263e98a12919b04344664c5f80c6000462f4d078be21f72682c8e31a0721b44df88189a03094c4ef4cff93ce33f61ec839e99f300b401583bf063e238c4728cf911cd33ee017802b19e533e6436886310ca26fc48589b9102e10e43dc87f699eb12740404cf38afe167a650c59f13e531961d787f8980b219c4684bf397e6282a5e8c7cf11c627044c948cd8392055408289f7119a31941fb838713ce2f444f58c0514361f8c50b83d3073d2f466328bd113ed319646689f718ca04a40e48155020a27544e68ca113fe075c4f58cf319ea286c3f587e913ce27ec5058419082e029c67bc6a90a06188a67ac9d5139a106c20e841f13ce029c3f386b3142e282c41b8bf3105133ce6028a1b0fd6279c5f08cd113c5301667689fb0fda1f944f38a1714160f4c41b83a1105a30144154ca18f961f244fb8155020a00bc0158ca1143632ec4f9859f128621b4477833699431f8c3f48a1713f6193c34b861c989727540138837101a202c3338669188f1e0404048cd919a27dc6238ca113d60fdc6328129034e0554082806313a600b4015800113960cc46258a1b081a104c4f3815b17c222b445789e310a2215418d88b5110a238c0ee809310da1a1c4df8cd899e318e42d04cd9902a1e545074c4b839200b4015883b19da27ec67789df19b2278c18d88eb10d2252466d8c4a99b320ec66c836b0fb6233c2ed886313e6251466d4cef9076339e1ba87d8994327dc0eb89ff080a332450d4c79915e26c444d4c47919a27dc0948bd11426069c0828331188e284c016802b1942284c4f583f7039205541b48c7919de0fdc0aa8ced13f633c41b48ce908b60f8c6734bd1834e04145e84cef943610346774cf1870233be5f089e699db27544e686ab0c3a188c2ea81c7106211d4292855517e61422675c9b7136933a641b8ce78fa6285c4d1862b10c626d43fc4c7993d60fdc0e4815513aa273403189d30002272c4ff81dd116a214444188ad02b610342058a1b01261a8441e8537038e117c17880a697a307240eb89ff02aa018c4e98001139610141fc84011436279c0ad8c79115e14dc5e84ce58bc2338e42287d6996331d447148cd93ee32c45098c650252055408288cc99c3176c3ee4cdd8bb61f6a66dc02f00563102631c8170f1e283a625c9f31877176c3eb48cd99a2278c62589df19b6286c66e83370f9a23344f5836b0fba179463148cd805e00b401580291876094c46688cf10da218c4df89450b3e27cc6178cdf8cee206266ec02d005223bc479886d10ca23344e282530f7b205c3de8a0e99b733444f189d5139a00bc0158cd9119a233c436886311de251419b87cd060a167c4f389f3185e32ec35989ff1836075c5f089ea99b300b40148253187627ac66bc83b19ab0dac3ec4cd38bca1f5a625ccd113c600bc015836f18fe312c3ec85e10bb6286c4ff89f303ae27ac4208a0f142e18e42d08943128e21b443289bf1372205c3da87f499a300b401582fd06360cdc667cbe711c5312e1b78c7f0fb2178441d8c4a999b106c5f04ccb98fe278a664c5e1198f20e43eb4cb193ee319409481051961331633e88189983075c4ff88190bae)) (q (ReplayFast.packedGroup 6 0x274c4e5888498c7204400087ef0d86211a630c02f005600a433b86c90d8e16844f985cf0baa17642538d32988b00040828a1306aa27dc01580290fa626ac43488a90266075c4ff8c450bbe329262fc9d31396101440b8819066e152c34a82c3111b25b4430c09310c22232622c0290056284c1aa87d3135621a4454813303ae27fc4d18863128a268443689bf13ee314450d84051889314665d8d2913e531160eb89ff1a5233044f94001821a00021c1c3b507190cc62b686d0825316844f94001820a27dc000838302520cc44ff89818bc21f5a198c1290f9200bc01580290662176c4f9859f128a218c451813303ae26044f543318fae04a63e587c918ce27ac0948c6913fd04a64e6802f005a00ac014802703ae04cc45188a510c62194472894512e60c6c2cf89e313e6176c61785d10cee1b3431285ab0b5a11bc07980250e0a1bfc5038a0318fe1cd44ef400193ee0004094833112030d043ec4331866217842ed85e513fe27cc4f78901069a27aa480c02f0056210450b8a0f0c723472453ccd90b410f2e4a289b712e10cc61a087dc800327dc000802f005600a419888a70bc2176c4ff89f307960fdc4c089eb03ae101409989011435260662289d5005e00b401580270b42189431c8a17101a20241d383e307ce0f943b489e301020c7c3bf88e91406219c4c0871297e723944a2831b0f9a167a1e5c5db13e617844ff83cb13d600bc0158bf30b4231164a4886911d61f64630836b05fa278a5f9c02d0056189431c8a17101a0e9c1f183d313c6279c18f82ff124f239c1c6886511f924064518863128a16843138cb313f5229e19887d6879700bc015802903ae04cc45188a510c621944a2890d0b4210ec3128639074e203450b438788de132a198c9f7020a00bc0158029070e0cc42f085db0bca27fc4f989ef079627ac4208a171202283a1e5c02f005600a40eb81331146218c4a285a10c72285c419840514350cc61c389f7020a00bc01588a713d6211442089ff142e0f2c4f986390b42252443488eb0fba00b4015836b13c60cc418d43cb941e21144ff89cd005e00a461785d10cee129c2ad83cb13de15b426c892b10ca25cc36586250b5611bc65484ca8797174426183cb140d229e4fb8105005e00ac01488a7143620e441989ff142e075c09988a3114a218c432894512e6249c6178cf113e5249e33b86ab0d9a18ac4fd48a7880a0e1e4fb8105005e00ac01488a713d62114420883b13fe285c50d8a0f070e176c2f289f313de240631c856d0b422514431892912e213645f986ca870f00bc0158029070e27bc2b6890113e618e42d0894510c624a44b884d90d96129c33b85d2920315b40178029185e174433b84a709b2340c4934387805e00b4015838713e618e42d0894910d223ac3ee836b13c60bf418d4387985e30fc33b84c3140e1e3c40c89c510ca260c1c348a793ee0414017802b005224042f085e513fe27bc0eb8133114a229c432886712e624b4507856d0da213645f9c677094e1752480c02b0052240450d8839106627fc50b8a0f03ae04cc4528865121a10f421d82e7077e332c4ef490193ee041448089f3188a27bc62889ff1a522fcc4a14c51805600a40eb8133114a21944b98a0f0b9e15b433b86d0988b31144ff8d29128621b44df8c62988b00ac01481d7026622845f9c86d137e337c2e7490193ee04144e6802b005230bc2e886770ab624044f78bf30266075c4ff86d7141e16ac23784cb0e8a31125f9cd031141240633b802f005a00ac0148819137e21b4450897b0266075c4ff883f0dae285c50785ab0936280c3b58712919b0f6440748ad82de0e923f8c3e310190cce1998a0e87971cec6914387987e129c692872680cb0c7c5e687f880030434466802b0052347c0d3800118be27dc456885112021f2c4668155024a0414016802b00520e0c09980651146229445483f7070e218c432886913ce2394486897313560c6c4f18be113d60e7c20283d91436285c5f98cb687070d041a68c8b13d501963e587c9005e00ac01481331146218c47289450b3e27cc2ed8c2f18f619dc4ff806513d6319c62840658f9600b401588a310c6239418d88a510ca25cc486806500c610ec36683830fe20f2a69fc687103900060868000979b2f3447345378c7214dc67d4d3d979a251a69dccfb13e534e634188189a6f1acc69ac7a7105134ce26c89ee9a632054697cc7512dd34b642a88a29a570b540534d1d8b4215b466cc9470da62ff64328972910b1e543cb80928a6f25243fc886913750cbe5fe89be865b2154485400193ee23340d3802b005214dc4f5832f065a0cc40008cd91109345e454886913561f4a684c6870da233fe29f881499b327ac01580290266228c43188e518c122be1b587da800300ac0148001110b34745094855936e2392199cc3f09861cdc503400180c6274c01580290002272c422883b13fe286c209840d02b622bc42a888501261a1c66c89bf10da2284099432f919a00ac0148d1719fe0cbc1998133114622a4431886911ca26ac6308d0898970f8c6254c61805a00ac6304d2999b627ec693c6970b9d3146016802b18a21f6a67fcd17119a05540828cff06820d543ec8a1292fb26dc4be4cff805600a409988a110da23bc19b82fd060a278c4f38cff199a286a68bc8cd034e00ac0148d17065e) (ReplayFast.packedGroup 6 0x327e5fa808119270f9c4064c7d9012202c1f28bf498f70d74026813298d32dcc2ed8b6098cf2d1c3a68ae298c331845a1874d15bd3186399873515a5317e33e8b7e97eb196c5fa4c4b8f4e029a496c3f9087524a61ad87d291cb1fa462248d190c6268c5e348cf90c625c436648a9932224b2434c40d1a7114f615c843c865f101440b4065942601941a0832f0fb114de406880b0cb62f92197c06506820cba032c065142600044ed85370a79216e1b887da8a7b1f2c3e4802f005a00ac2b889e3063623ac43487d7129214f22b8c3710fb114de29b832e8a7b17d4650432f942601943e4800113b600bc01587dd0bea17f42fd85e913e627bc4ff89f70b3e250c436894d0a7a286c3418a0b0b7a12b4197453d80ca1f24017802b0002276c50985f513e6167c4a28863125217a44fb85fb13fe17f44f780291066285c50788a90ada16ec26c45379426019463389eb0f9600044ed802d00560dc41bc89e313be0c6c4728863119e242c2b88a1b080a282c6688237065f1c045034065942601944808065142614f41a0800113b60cbc4f58845108220ec4ff8a171436283c29b88d113ed14de1a0885a88672fcc3fa432f868200044ed885b13ee1f742fa85fd0bf6312c4f989ef13fe251443189710a6e285c4198a0f143615b4197868308661b4229bc3bf0a6d2fce63a89b290b7000400189da8a7b278c0328341142600044ed87dd0bf617a44ff89f710b627ac420883b142e286c50786831151019650980650a7a278c00089db17e627dc016802b05fa0c6c475886912921f5c625c5f51a752fce00089db127f17a43eb4065942614f44f18c4b00ca27fc422883f107227ac50b8a0f1436101467c406598be00044ed806513d6210441d893e80cb14f44f1800113b600b40158c610bea17f44f989ef19f62fcc032894910c6285c4348971106623ac5078a1b063e15b4197868308621b42631c86d137e34e2630c7dd18bf14f44f1800113b600b4015837706f227ac4ef82fd0636238c472886d10c6264c4df88cf121615c450d8c450b6e1f3a2b8c02d0052283c1738253066a20cc2b8843898a31a0c6224c4b942600044ed89f70bd2312c3ee4bf3805e00b40158bf280cb0efc31c802d00560192625c00113b617a429e89e3020a00b4015837706f227ac4ef82fd0636238c47288e710da218c43289bf121626e462589ff107e20e450b8a0f14360efc17384050871312e2e78677188a286c41986ab142e27ec1df8c6c988b101440c49d58d0634e44e9cc490b79272e4d389508a7b00044ed83710a7a1f624b3c4f10b79219e4e0894c8a7b219c4f5853d0002276c1b88845108220ec4ff893f942e286c50788d18d061f74454c5f50bfa27cc4f78cfb0c7222162b6894717fa1b2a433c00113b60dc43ec853d10b700044ed8371005e00a442d8a1b186620cc4ff8a17141e1f742fa85fd13e627bc67d86390ada2514431892912e213642dd86ca90b700044ed8371080a1f74197c5f50bf627cc4ff8cfb065e34e229ec9f70002276c031c371000717a43ee4001821a00045098355000604140008a130fa627dc29e89eb0f961f24017802d0056268c43188e5128a0c6c2cf89e313e6216c50d80630e7e1cc44ef8a0306d2088c64589e70fce312c50b485b939a009c3f587e913ce27ec5058bed01e605bc069453d8fa61f24017802b0052268c4d5886310d22514454859f026627cc0eb8c7b13fd000e29e80028ae30efc50b453d8002284c1b08333805a00ac17e8c9e82530ebc1c640678a7a33fa001c1050002284c4f1810913aa31144f583550006286c0338a1707c620343128333005e00ac3e989a310c62514031812886670f8c631406786aa27dc01580291a2e04cc0e4806713fe1f4c65d89f30d4200bc0158029134626a44318867128a24b462f8c5080cf0d543e989a310c6251465289f31946018e4fb8a07141e1d3c6548cc28007278c4ea802900560004509835513ee04140848c4513d6345c09981c900ce018c4e9802f0006272c3e989a1134626a4436886310ce26fc4a288d1125a31a440b88190a9631840ee88b51172214442d8883123e259c49f888518fa12dc34a857119b613644f9833313dd31a6016802907ee0cd420689e7079a117422d82dd06d23402631c73f18d2277a622c35513ee00bc01580290fa6268c4d489ab10c6219c4348945125a22a409981c903ae27fc6228a1b0d4232ec62889f318bf177c2d089ef0c4a175437984a70ac61362622c02900560d543e989ab10d222a409981d713fe268c4318945134221b44df88ef13ee10146498cc10f9a27cc66d8c5e93ab000450989f7020a31144f589d5142e20dc4218a1b13fe283c1aa87d3005600a44d089a3135226ac436886310ce21a44df8945125a22a40998c61102a1e3c65549d593d60004509835513c604144ea89cd005600a43e989a31356218c4348945115204cc0e48c63143620f44ff8a0f194a27cc3a789ef0bb230fc25f85cf0986209435586b5140e27ec053873f19d2277c1d3836905e2115a654c4c30e9e27ba652c02f005633c2645c3cd064931a61b48cbe98c700a4015800114260d543e989ab10d222a409989a910ce24b44d0886d137e0424082806313a600bc4e58c6313fe077445a8a0f10a2220c4428817102a104c0498cbd0a8e14f42ef8d32910b))) (q (q (ReplayFast.packedGroup 6 0xe7a701c5871b0937f62fa85ed14d636445474d658d8236dc551883b153e314c5538bbf150e251433b86251bfa0fdc20d8a770fce0c146b28e010ff229cc1d3836b1c0535964d989b510da218c47789711aca1f6c2f885ed14fe372c5474d6586820ddc6b283389bfb2efc54386c11b6e2a8c41d80b7016a117c22e834106d60dd41bb83a714e629bc53582fd021a37f44d989b910da219447788e70676093418b4dfd874e2a7c6298aa70c4a37f43ff4e03816e02d422b882508c136de6db8a9e9c031f9c1da87f891a323444da4dff8fea37f63b58da9152537ee08280d298cb1f9c6324df790ce25ba64dcc9b1369314e5df89450132025432a865f0d711b065df89450132025435f864b0d812efe5df894518762a8c54f8c530bb21d3c53f4c53953e1d0c6298a929bdf1e3c40a4c53817202cc54f874f18a629fa6efc095144604dc066811c977f2efc6ef89450cee189404c80950dae1af430a8def1546176c5558aa70fc637dc54f87dd06d6111c2268a731bf226fc43689b30ff20ed46f94df99b7220526fbcaab0fc6025c04a8a7b085631144df886d136637d63fc83a7075e37ca6f8ca971ba629fa6f7cbbf0132025436b86bd0c2a377c5538aab128a19dc3e888491bde37c4223844d0fa61f8c4d0886d137e20642068df3873e29da6f8c9451bde2efc6ef8aa7155619dc31287d30fc602dc05a89a1134621b443189bf136a20643fc83f7074e115a6f7c0b501660d041a4835514e629ac2ee8ded81f2054a6f5cbf30ff137a63fa8de797e620526f2c3bf1bc71b343fc8de199d625c26efc9450132025432a865f0d792efe4a286a1153e01bc03986ab0ce23774551874f14fe1a844a2806f00e61aac3388ddd154602e405985d909de13b424d84c3177d37764198c3a9bb70bf418b4dd987ee20aa6cfc0f306552516039806f1b3e251435086ab0cd925164a28a9e9baf1d841d24daf8bd2216a6c5c7c90b3932b6202881c928b32b46cf8a8f1b5e18945558a830cee362c3e48a9b1b6e2a8c6eb8a7f1b9625c443189450b36121c37d8a929baf2a6c6e98a971bab1bec3978a929b6f2a6c3808737152d362e6c58db69ba702e40598dd1898617942764d8b8f1e20544df886d12de372c53f8d8b0e6e2a8c6e7c5e50fb9362e3c78815137e21b44b78dcb14fe373c5398d8b0e6e2a8a6c5c37106d6362c5354dcf86821e3c40a89bf10da238c05b80b305fa1cdc55185e50fae210453d8dc7046208dc537837904c229ac1048dcd81c20c6a6e5c56d0d9532b636a86d7195a37263eb8aa2932721b44c982fd0f9d371e2028c451b8b0cdc6e1c9c51b83269c4794983934e260a65ac9c7191e166a656caab195a29cc1a482fd1b3e1a5c5458cb5150536fe1a487d29b7b0384657ccaf0b3932d62c08cb50fd236ee4c987ce9b731e3c6dbcda3152d32b66cf869715161b5c6d78aab0fd236d433b80b7016a32b443689bf188a206453d83f707c611726dac0b7016a0d041a78c3d14f536ce1b387d29b6333f453b4daf9b3e01cc03786750d2e19ca6d6c4ad0ada16f44a6886d12de1b2a6d5c95512ee23d26cfcda31b3e36a637d8a9a9b3f2a5c5418a870cee18946cf4da7803e00843854da5929e26dc4ca4da38e022a6a467c8cf1289367e5498da11b3e29fa6d0c57f095a121c2de84f10b35367e05c80b31b3e11dc23984e89b3f02e40598099144601cc4ec84cf094a13a26cec72f153d366e5f68a9a984f288c4ec8703184d36666c28a6a97fb2ff44d24d97874e1fe26cac6d70fad259e4b38d709b2720cc3eb4d91821a075c2df8d8f929a21b44b786cc9b1b15fc48a4d8b94f636260eb86cc9b0f15fc6c2c10d0b7d360e17e83189b03250c086886d129a16fa6bccd79063135fe1ec84249afb15fc2cd4d7b999e0ce26bcc86711c535de25384e89aeb0e9c4074d7386de1f626b8c57f0b3935be0e686d09adb193c406433183ae0cc26b5c5090c4533161ff8cc490d721ac4884d698d0620526b3c57f0c72167469e87fc9acb04345354d63860a0ce26b0c3f7081a11741e98a769abf0cdc12584389abb16244274d5b821a35661fc83389aaf160c2c28bea9aab23bc4e088a089ab170426a812e9aa7074406e812c9aa3004446388539362214a6a7c1d7087d35360e9812c97e32fc40494d4b821a170214ac295051e10fa6a4c10d0675351e17e83389a8b0dbc1334d4381ba0c62679c0e119e535061d4843a9a770d6c17f83a9062d34ce33b861c90ef21dc0364d298cee1bca692c57f10a303842ce484f90a2213a691c4ad0b79347e3a18a9e9a3b26ec647859c9a2f0efc3fc4d0181c20c6267fc0930f3a222c4b5898a90370ffc40d4cf9935e24c21f8c4710a4612921f7c3f100f60fba678c7e30ff226cc43689bf17bd325e1f38c9699bf337c674c6630efe202266fcc4719bd07860f086650de1337e404880b0cca325a66cc829105a107c6144cd18a5e127a665cb850bc22d9a661ccc3167e178459d4cc38bca17dc5b24cc18a5e1292633cc6719822b4c3a38b4099831d4c3a28adc997f02d405c8a87151e178437a4cb796ce1cbc5b44c4b989628ac5718ad3014e1ce43d38ade989732dc3a9874114b6312c5d04cb794762d1c053873b0f4e2d0a633cc67172d327e63e877f0f02327a659c9f119571d04654c74d19472824650c6f91409) (ReplayFast.packedGroup 6 0x1cc2ed85e10ce92a9e41d87da8ec7101470c40718c4a180c6db8aa3154e1b0454385cf0ec627645118071022e366a038ca7305fa173c08280b70166025c04a807113b2288c04c807314d604741a380d11bda2aac3f18d61067223c44db89b51c021fe453b83a71aca23426b0c09900e635826f6c5cf01a2007c6e986230df61c043af822d048e20a4130883b1b730dec3ee47638c0637fc3258a8f1b6e2a8c3608a870b9e025c04a8a23013201cc6f68a6b023a03446dc8aab1ba6188c3af8831105220ec3b14db98b9e034404c80731b7235861fb840d1ac229da70ec43b1a1a0ce26b0cd6111a1386e3b286229b732a9c3f18a9f1b72205c4df89c112121f741a0836b06de29ec53781d705ce10f26ffc6c11b6e2a8c55380b9016a01bc03986250cea1bd441c8845153e2aac53d87e3080a36e440b89c3136e26d46ff4db99b722a7a70cc2fd1a2e0d0c7084e1786b2345c4dc89a7128e239c18c87cd0b3924ae4d3892a9c2b17645ec4e1382fe1b32708c9b91bf3370419c4df181e60c9a6efc91311ed374e01080d11ad51d8e3b184249b531c046cec6fb17813596311876507452fb64ec8a231b72205c3f58a7715362fb40b78d618c461d941d24d1f890e1682641c095144604744a6c0d1073d218e2b6867383ae1b4a301c6c1017202d403780730c0636a454988630cda19cc4a68c8290c736a454988631907347c551486390c6180c3eb4c53816e02d46b049119222244c4bc86cc90c736a454986030d8227640398a9f10c62a1c61787dd0b9a1cbc54b8dd3098a12846ef85ae90c7218c32f8a8f151620cc555867d108229ec54f86030c4a161c6b28d9d138a269c4a88dcb14fe314c6414d9d95161fa46284d658fd225d44bb89c718a1320e05c80b309d9218e36080b90c0602d403780730ce21bd46d48a8b0c4a218c5498c83153e2a1c3a2872f1be1320e55387e5152620e454f8aab0ed61a2c3fa89b3138226fc6fc4c53894e16f24c7c991131d253641f86f48f7737dc2de46038d82180c36186e50f762a1c65f85df18a525264a48c83063124561ff88168f77180c3728a8b0d8218942c387bb154617b42fd85f7150629ac53f89151526121c2cd8943138225346b28aab0d1636126b2c8291aca367454b4e0f8ef22a6a704c78f095a36c64e98814987b04341a68d85080a36ac19c49158f762a8c039806f0c0617b433985fb14d62a0c54585870dca025c04a86251c122aac3f4868b122a29cc61e8a7b085604341a68d85080a253c4aa89b712ee256c47a860f067205541828db09c13180c3dd8aa30bf629ac039806f0bda19cc54186e50d82189441683f71c1230f453983471c1d30f605b80b506d630f2704c6030dca01cc03787bb154617b433986c1105a0fdc41485fb14d62a0c04b80990c4a29ec7048a77069a383c53983d910161de437c87ae9c1f043407082fd1ae20ce4706cbe712853826360882d012e02541bf84248f77180c37286c10f762a2c3458aab1c121cdc54f4db58672305c19b4887910e024a6ccc4ad1a951eee301806f00e61eec6cc86730bde0d545354d998dca0d246da8a728f77180c54585870fa636642fc87ba9b3326844e0894d1b3124c64d7893109ed382654b8d651051180e545806f00e619b43388e090c05314e53f8c53154538262fa8aa30be61eea301ca8f0c4a29ac3018aa30be2176c53f8a870cf2161c54f856d0d96381e4b989a712a23612301c603155629ac2d18a8f016e02d43128a9f1c121eec2ec8a870b0e19e47038df5134e29cc4b986cd03ae29ec41b83e308c21d441b48a6e9c1338347048a869c1b26844e0894d1c17161c33c8d848c07168c31286031c1317643ddcc5314fd180e547867d0fa22a1c30185871c0e269c4b989c50f75381e05c80b312a235dc2de47bb8fd219f436588150f762a7a6fecd2f0d9937d61b087d29be720646e183389acb1e8454d4c538e9e2a7a5dfccb9067125164bb89748ec701cc0378763128a19c23b1c763128b20e4431cdb715451d8e3b1841b07ee01bc0398675151e2a9c53d86c10c4a288c03889d9153e213454d8bed0df605bc54986230ed61d941d183a707ea1ffc6f689b514d6218c1a681d711df242c21d48d1804205bc6b547638d821d8c4188a9b0ec20e72432c86501aa239c18c486d820a0ce23b1c8050d820264039807100de1d8c1fa883d10d91d8e40283a7079a29ec47788390d820264039806f106223443b1867291a32a9c55186250c962a2c3f288d10ff123be40286c1013201cc037886d8ce220c43b1c86d004205bc31183a50ec61422436c099012e288c4ec8c2717da1eba360cd65128a36dc5518a9f18a61b045df8a870cee189404c809511de1b5c4128a8f0d72185453d8aa71be637f44b7897110da218c4a689b51bda29ac6c287c91be937b605a80b306e217d46f64dfd816a02cc36586cd0ada075c53f8a6b0be20dc46f64df394f62a9c05c80b5016601c40378a7307ea0efc17e83431be626cc4da89b910da218c432894d12e2239c36586cd063215b40eb80d514fe29ac2f884ed0296129c08285c29be731946f948ef977e2a1c6b28a7b1b6e2a8c4a28c53154e19dc3128099012a1f5c3ec85f50bda37f41a08a6b151e1ae43e487cd021a075c30a86cd12de25c4436886311de26d419c8c650ff20fdc53b8e05874e)) (q (ReplayFast.packedGroup 6 0x220645e81fa8197223c06540939116024a43ec889012501b6440806c90f721ec036485f90fa01b2008c85f0021217642e801090b32164008485790ae0042616c3471859305e01e8c1697ab00fc5ea4eb58fa62e3266cc04919b1354e1ac8d5290371fac40d48698fd621a2759c3790fbd39961bc8e6483c3210c0f0433386920cca089c03d02250bb605782ec85d702bc17541d9815a07620eec0ad03b9076e05681da81cf00ac07340e9805603a2758c7eb17bd0ba605782e8842b00b410a423f807e08fa25bc041096d12d602084b4891b00bc246448b805e122a247c02f091d01460148050809f00a4027456f816215ba029c02900a5039601580e49d5f1f8c5ed4ea98fc6205a736c29d1cd939c64208e7099170dac64540b7816e3aa2726c3691c990e1e024838699a300dc6684cc1806e33022bec0b90af9133e02484ce8993012426444cd80921332265c0490995128e01b84a280b7010c02d4577817215da2bdc0b90af515e605c857881fb00cc07e40ff806603fa080c03302010bde05b82f685eb02dc17a42fb816e0bea0f2c0b503c907ae05a81ea80af010c02b41ed816a07b202cc04300b1079e05a81e698530124614411d808a0472090c0450241047e022811e848b011c1224123808a048a24fc037093d040e019810285f302dc17c422f806a08ba0f4c0b503d1091e0238246894b00dc25244a1806e1282116c035045908a601a8228845700d41154227806a089a725c0b51c9537262918dc887e300dc1f84ead842e087c1404ea985360be274bc6790b0e372c6c28b390bfa2ada728c1d706b210ea615c19b0cea2fde03f83f4978b1df45ac49b58a06186a479cb5b11e62d7474b88f3178914de29b8b5891e723cc67349518e5e2d52479cea90df22d6c4798b5d0e862d52479cea90df221145a98e5108362d845ad844710822d7c7548a3f1506105c20c80a716aa1dac4798745167123ce3f183f71b9e2d3c3418d39138a270c4d389b711e625444da87f50c4a18ac5a887dd09820fdc51f8a830bfa2adc0868d850f9a0cfc118872d18562fda754cbc516ae3944223841b16c20fdc4208b5b16be1e3c3f18817138a269c479872f16aa39343ee8af11d523aae39c8b389d530bf46e785fd169e2adc753c34718113a9669786d09d47130c2ef84e49cb339643e94e6f9cde2d72750c05502a53a664d687d29cd308841334e678e722d6a728ce991cd239442288e669cd339442288b5b05e60bc45ab872f1cd22d523aec75d0c413a7e18b88e7934e239a4d2c9a7134a1f4a737ce9716b539467378e51178b2f145ae4e5196b6394459c87390e8a397674a8b569ca321045af8375108a2a0c74e8e571ca20e9c1e68af11cba373c5a74e9d8df62d6274ccb5b19ce3a6274dc4990e39396672c89a29d332d745e28e978e863a5637c8b549d2706fc1cf4e9197ca202a747c2770739220e44180929d1b0a841404e8b8c7e0f1c3fc4e89858a0b0c19b4e87882a3a16344881881bb03741e383189d07061418c487f80da25ac43f4e818c562d4273fc2fd021a0d1c19d8dab0b8539f619a812c9cf717a43ed4e6785e20bcc38087051ccd39e63f187f690a7214c0084919933e246273bc78f1cde2d5a15bc2b7056a0cda73ac0d5063139ce3e68d849ce30f4c4054e6f8e022d623efc5fd0fbd39b60ff822c9cd7080c1ce4e698df61bfc733c2810739399602a85fd02a1398e3f2862b0fe9398631286cc9cbf043455b4e5d85fa2d5441d8e5716c22d6c55b87e30ed604341a387f71372269c47388f3062e0cec104823104bd396e6248d849cb326dc4da87f69caf17f43ee4e558f4220c2729c78d106139461cf8e4b08ad393e25d85d09c9b088c6454e4b836606240f347858b0e2d423c1c78300fe1e12724c0931106237248fc9af123d391e182840d0719391603e807b0f0d390e32a880d1c83187430d82ad031a307c0404429838207146174427885202842134e13937225cc31f8e130ff138fe34988189c7b2b6c5c58b9116220b9c1ff84389c770b4c1404e398cd2199c0404e378cc61994040425984b213ba71ac6810da214ec2de4e3380fa01fc1f64e3186520c940cb80fe9c5f2c5c1d78b2e9aff0f8c6bf4e2d869638ae18283f9066d26564ca87ce9c531f641b78afc9a57011c6954e27884220aa712c033006e16ba711cb0b16122c3c710c581180d387e2ed85ac9bff297c0534ded838217526eac18d0c41220e4d788829b9311c42844db796fe17c459e4da58f9e36942de4da3806600dc2d84d9b906220a420d884c9ad30bfc18b4a9b86ee1f6254bcda3152e2a7c6ea8a9a9acb1a0c6564c838f1e32b2613c83310512fb64dc87fc94ff1b344bac97512ee271c6224a778fc635a2511c7e30fe926fe4e089bf18a125fe41d8424928f1dac24387f51a7a166a47bc9a7128d180e3d08828812f269c4bf407195361b043018a871b6e2a8c04b85d511ee2a5c03885e514fe1bec3998a9291ef02640398c270e02374a04bca871b6e2a8c03885e51446026423b8da3099501c60388db71546364c04b48a5934e229204bcaab0d82180c5438db7154601c42e78097012a358453d842b080a359440287dd153e2aac082834114ee0ce447b891313922fb253bc2fd060a29cc53b8371190535966db8dc89ac321043eb407180e236dc5518a8700de) (ReplayFast.packedGroup 6 0x16fc3058489090602f479f4f258fa23c9440c8b911e662ba2792c2ff163715fc78d4385963620b477f838516222c2c58f89e7146229d45898aeb161e2c343138f010b02249464089550b3635c4307860b0906038c06d8e231176219c4e3896f1032205436681a30a8a0b14788815a9c4716fc0d3895902b60c0442b88b0924b2c2c5888b0f0b023c043138a751462253c4b889c30b7a16fc36586cd1032205429d81a1058a218443e8925128222cc793860f12ba23dc711859b1e4a1344244878f0add3c9e0d080c502ea056a792cb0b161e160458886271c46166c268848309690e1679e8eff1e4e2c145788af715f2278c5168af515e6189c2c08f25190225542cd860f0c16122424181591e7e16f445d89c710320e144ac4f3f8a82256449ac30b12693cf63f587ed17053c9e17f8eff1e4e2d845a78f2d16a13cee404880d07ce2f92793c2ff1dfe3c9c5ce8b6716ee3cb62c38f2c9e7331d47624f2b913a221a793c2ff1dfe3cac2c08f2715d23cb678d8ec49e4f160477f87d11e5a3ccc7938b909e3f0bfc18d8d6901c6036c1d383b110ae203443d86251e3d3cce2c086271e66253c4b885bf0d961b3403281a1068a02c4108858105fe222c44787cf12ba323c476860f0c1635c451b8d6902ae143407083b11e6f076479ac85f11713cce2c08f229e63076427b893711713cbe0208541096a00444924f2d8b023c9c5b94f2b9dfe2e0c5b18f298afe3c9e7918f2593863b12791c2ff12b13c8631b8f1f8912166a49ac4f710ae24d258dc82d16353c7657b8f0b95ea19e45794edd96a62d4433c8b4e96373bfc78c8f011e162d745bf8b1b1602160417f8edd1e37222c4e24f0b9e162b3c3a58b129e173c647808eff1e153c667708bb89e2f22d40ec4f158b02189c36586cd00ce21f445c81d902ea05f4307859d11ee2572789c3ff1a0a28da788cd0f179d3c3e3a18ae29e1b0d7c3a58af892672f3c49984f69a131b34684863717e10d96786836506b62b32786cad106be2bb2785cec5138a3c266768f078fa63c161a9834915993c0e7808ec6946f0ea451b4f018fd61fa45874eff9dfe3c045ba868b16c93c0633e868316c53bfe5c88b730cf22e0a77ec305066d09ce13987669df72e343158b7e9df315442ad84ec9def0fe41d784389deb2b443a38b309de7284c5c68a5d15422ec456386cd0d96074c0e68ef18ad6159c5f84eef8b7e3bb60868ac29dd703ec1f083269dd304342e14ee786aa0d4c5564ee5837e05ca771cb910c562e0a770cb9d0e962ba276fc1b903cd3b7658d8ec517713b6e3f38b169db3012402285d09daf070c0904ed59d8a2ac2769c1d70d9d3b462ad84ce9d9f1f945bd4ecd971218ac5bd4ec79d8a3b1a765c1bf02e13b2604c80950d7d3b1e6228b069b7736ec5d44ec5881a2062761c0a10d7d1aee01a803306511ade35d80a30d6d3b0604f809b0d7d3afe3f387e3163d3af66d5833a9d7712442734eb98386048a75bc7470ea22e62059c2010649016e059805a9cdb0d2c1a68aac9b771dac5ca4cdf95ca2c6c5808a4b1731299e5c2862b16ed298e5b1862b16c9296e38387090049286652b8a1914b61fd252fc5af033216aa52dc7f7076a2bdc3158af494af1f943f38b0e94a7257c31589a69487007c5214a4f8fce38043fa876b15f1292e1da87e70ed6291c5e687f68b7316e419d492d86820dc456281d71259291e1088c34948703cc51fc329064e0aa41144a3b8a0a13fc30984a10b55286650c8b0f0fca1fd251bc2ff06ae28ce1088316945f0fe41a584389457075c1b1843e944f0c141fc834b046e0cdc510cd0d08712866588862b161d27464218cde804b284401249c193f227024dbc9f5136d26c64f689b0935f28644d749a79402269a4cfca15133d267650e899c933728344cd499993e226624cbc9e5132d26564ee8994932328244c84989940a26224bbc9e112ed25ae4f4896a92bf27f44af40a793b2029a4adc9d712b5010e01880428073273c01c4907804e241a4e6c0351cd902de16380b680b700c402d40578062015a02cc03100b101460558050809f02ac02740538156014a028c03b00a1013e01d804e80a700ec02940a793a2029a00ec01d014d006e00d80a680330064053402594b600924e0ca43004926de51f8024936328dc01249af94c600924d3ca4b0049267e52f8024933b299c012499b94ae00924ccca3b0049265e5178024932b289c012499194a600924c4ca4f004925de515802492d728cc012495f948e00924adca210049027604e80248137026c012404980920092023c0470049010e0218024807300e40124907939a009204fc09f00490116022802480db241c0364011920e004244cc9071131024e4b5809290bb25ac42e487d931221f242fc98910bd21664c48858926f262449b49239312248a48dc989123523864c488e090eb262443a4857933e215a460c99f118122764cf889c912b267c44a4873933e21ca499c9b1126523564d888d4912726c444948d3935e234a462c9af1189222e4d3888a92b326dc4ca451f936e147a4aac9b712b523ee4db88fa927727046dd491393822562440c9131101032e48980ca91ff244c47f48ab922622aa45ec97712bd22ee4bb895483f726440fd47cf933a1f3a447c99b0f9d222e4cb87ce911326643e7451f9276147a0fdc8bb03f5)))) (q (q (q (ReplayFast.packedGroup 6 0x34ec128c25108713e467bf89c519da3c1c7aa4f8f95ca3d8c5d84f8d85ce10e27c5c3b11f13083c18b4f8798760e127c2c6fb17113e0e3658f2d975215b45a243859e5a0e127c0c5871e353dfe79e8ec49efb0f2c2cd4f7b928a1b2a7bcc6fb15f93dde37d8b7a9e5b3d9c7968f4f8df62daa698c78f1a62372a796c6fb15fa1bec7968b7a9e070d0417f837f06ee2c9c781840d075227144e488e71b8221ac7a74f75833619b2796ceff1e7a3cb27b9cdf71b953dc662488149edf0384313859c9edb34e47288f6b90d627227b4cec5081a0d1411b8f649ecf1bec5d74f659b863bf27b1c2e706ae10e27b0c9c51386272447388fb10d63d7e18c838d1ca210ec0ba80bf033e3d760ae80e7112a22c27adc40d06713d5e4e188149e971bec5a24c6b85be15260738c6b11210e1677f86b71e7a0dfc1c2854917362b7457c8b9d05fe3d0c4e289c911ce37044358f4b16560ffc1ab83a91e9f357c6b44f4b940a22f654988bc9e872814549881907fe2cac45ec9251729152635b837f070a164477f8f3d117a3d0c5c08b8f16062edc50b8b7115ce2eec2c38f5304223c4c2a44f439dfe3cf47a189f91e9e2dca7a1cf431dfe3cf47ab8f4b17053d66208840f17e13d5e17f8587127626847968bb91ea62ba2796c2ff1e593d567a88b329ea70d7c3e94f4b93fa2b645458f4a98c7318c4d04549934626844d5885512aa219c63a89450b7a16fc2a488189ea328545518925175522f677f8f3d117a27e45b98b711e9f2b5c5438af31e262c944928b6a9e9b049c36648bd9e7a22f45c189fd15b22a2c57a8b811e973c4c593892516f524de0738859112d22f679e8937117a3ccc5664f49938a3d1e182888a9e671d1c57f48bd8b0e3cf417f88bd15d22b9c53789e112b2270c792c81907fe2b444928ae09e3b0d0418c48bd85fe161c79e88bd1e3a2eec78d8d389e3b0bfc2c3893b12b2238c4e18a3710323c7278fc2e717693c662fa8f40917b0bfc2c385911e7a24ec447896f11c622ec45e897b0b7e3c6410885870c1e0e041a28d689e331f44032821105fe161c3168629068a36140878d690636039c1d8889510f515260d6897b0082103c40a854910fa220c44b88b91e3e183c36681571e313c7e17f862d0c5221dc1d8831d1ad202f41ae80e69e3b28745558baf124a2cda78cc38103b20d746b44e2387f22cda4bdc0b1015a1b4249bcb91171e28045478adb15ee3c4c5948b89124b3cec334866709a72f9464b880a870b0e141fb892509a62b3c5898747163124c617e89588b3322cc49b84f689a7134c76e89350b3224c43f68f2515b124c678e893116c615fc79949318b023c7c33c8b6f1e322b5a2cccf1d0b321fb456c8b8112622dea49acb8516ce19e45bb45999e3a0bfc2cc8b6316ca160449a459985fe0fdc2bf897b0cf227ec5228a8915b216645c0497b85fe0fdc5248b8f13fe2a3456d85999e460844478893b12f6250c47185990b36120c71144d389a61fb45bb8ad915ea2e045bd89311e4b1d2c5bf4931984e0b643d087a316fa2de4513841f12622c9a513ca8b003a006400d895e89a7134c7928b5517322b7457c8b6706be0bfc2bf8a269e4b3c9456a8b51169e2bc45ae85871e313d161af8a269e4b3c945b78ad716c62bcc74bc35f0b023a5a792c57f1e3e3c947a1cacd1e7f1d2c5804f258afe3c94799cad91e322dfa792c2ff0afe3c94572893b134236fa792c74b1e653c7e56d8b8d15ee3c661af8e9785fe289e3e98959134524c61d4888985ce289a269c88916aa2e1457c8b6716ee0bfc2bf895909a5004624680111239134e2bf82ff0c4e253c4b885bd0d9614ec49d888f128622f42cd860b08c6134c2898917891a24c448b488991122b545a98b51169e2bc45af82110b0e0bfc49d888f12de238c45d8a3716460d146c28d69156e0e9c1bb880d0fb6189474b8b5a911322245b18af316ca160417f89358c4e24d475ac93b128524d62ce859b01c2121c55c8c0b167522261fb857f111227ec5228a8915b22bd45c0821105fe24ec3e7897b1286238c2cc859b09060d1478f82331bbe0cda444c57f11123ad449a8f0d860a256249aca2d13c6189c2bf894f12e216f42df86cb0d9a14ec7868943191e244c307860b02b211a42868935111d3c362ce859b024e121c5578c0b15dd3ad6313857f0fa20bfc799888f191e15fc2ce859b01c2121c5568ad3181717f43eb48898afe0fdc5248b8f13fe2a3456d8af704220bfc79188f1129e16f444788890f9e323c45e8c0b11da166430584691c470d1419b82331e3d16663128809101a1da41d387130b320c72492ceff124a3cf47928f19103227144e188f7139633b47118f0d1e86161c2de85bf1e7e2b5475a8b5c9e7f255466d86270b3a182c2cd80bd08d2143c79f4f4396de3ad456b4f3f80823cfa786cad916fe3ad678687d29c472b6c5c68f0d1d69249677f8b1116162c7c4f38a3116262bac5878b0d0c4e3c0440c89250b0227146408955139635f46b8860f0906038c06d8e229e4b3bfc79e8f2516c22d445a78af11032161c7a14f259e7a3bfc7928b7316c62bcc40c85811e853d061bb87da9e4b3cf42bf8f2517063d0457a4f439e46270a792c57f1e4a2be45ce8f4185fe3c9e78d88189e4b15fc7928b0515ee278c51688190c4e27144e188f7139625542cd8d710b7a) (ReplayFast.packedGroup 6 0x1a1c3e98e41134626b45fa885511f621ac04c8b2307ca2f14405409985fe0ffc1d48f5c80e73c4c039835f06ae3d52039cf130caa203440482ad1b460dfc79288bd0cee390c30e861b00e602645518bbd0e9616c454987791b9122f678986551012368c1bf881907fe3cf47a8874b117a383c64f48bd8caa368c45e4f3d8caa203440482ad1b4629ec1f68e41031a065c31085b10aae37243bc8ef59dea2caa792c655101a0e9c6d18605138a14dc47389a5166635a45518c9f04222e62789c655101a20246d1837f14de2b947208f13138a26941b28dd587ce325c60f85310c4237542d84f138caa368c5378e410cee3c92037c0090c0a01bc5af8bbb1e261a0c61d8b709e272b9c1a28ec516be0bfc4e28dc118762dc429b8b35081a0ce478c810d159114de4e4886b138623ec4e288e705fe0ffc1d48f5e80df0dfc0378aab1a0a2d82037c2ff0c0a01bc54189f515aa2a0451e84d30cee1a243438683169e390432c8bf51e2614dc5aa8c9f0f022c8c1ff83a91ec23cf440b890d1216239c47d8319071a0e2c05f81771f870afc6884f6187520bfc4e289c31392239c47d886b1ebb0c641c684391ca210ec05f817505be039c44a88869e270d041ae87db0bd22ada29bca8313ea134c33b8e410cb6196429b890d1e263cf64fa8a8310160e9c64b8b2307fe10e41738b5a9c83203472088088a6f08444fa8a8311ce35a41d385369e272f945ac44d393ea2a0c17f860509a62d5464f8b2307fe0ea41ab8f6110313b2e05f8f5c89a727d45418f1316462d64128cf3b0cb2196c269406f85fe0dfc32a880d10120ab4682807300de387c1288bbd1a65341632a880d10120ab46d18e431a0a1de43bf80811d9306340cb86210b62314e2ab8dc880df19544068809055a0e9c1bf806f150e3b241f6861d18a6055469c8e979f9a0e32682c655101a20241568da31c8634140cb8081183e18846eac0cf1d95341615686551b4616b42d885f10a62128404084711ba9094615683a71b46176c70f85ab0fb603540cb853106820fb4040831918a63412004cf3d04a2002474b8b049e8b1d2c7a24e9795e22bdc74b8af49e8b3de457c4e97860a19f476283858b023c6a004c25100120e145c68f3d16ea2d4c74b8ada870b09440048b5316ea160456d8b8f070a0dfc7e18fc7170a24fc55e80e11e8a23ac42a8c8f121616743128fc917113d1617f8f449f9b23fc4e44fc795b63f0c1bf8fc711d62154647890b17123f2431288511f9724fc55e4fc9951e280479d880d16520e9c71e4fc784223f0c17f831b146e03845948fb515793f0e1a0835d0fb617a455e4f7f970e1e3c5c54f4586320e9c6278b8880130bfc12883851e7a00245748b61170616047bf8f4517713dfe5b0893f15963cfe313858105fe3efa004c251070a3cf479f8f7f001219f47984fbb8c7618dc43c4fa986be3e2e17f8f8a80133cfc1af8fa90fa6268c4d089ab18ea25140048f318e963eea004c81907fe103c208897b12aa32042c0862707023c54305859b0b3a1b34004808b0a1e038c7984fa99e7e3e8674e874b16a93dfe79e8fa91efe19f45a88b7f1f423eea7dfceb510a1355e105820f1aad3e8633e82ff04223e847df8fbd157617a43ed8377164e3f065e88a369f7f3e8433e86c71f7e2aec2f487db06820ddc7918b27081a242c6a04fbf81c23c8c4518fc09f4319f433b82ff1f863efc55d85e90fb6173c1a083771f413f166678a369f7f08441ae80e1063623ac64785a1090e3efa7e1c6c70b2a3f0c49f8aba9f8708441ae831b11d634647e0cc7b1f7f334c59e43818c4e160417f835d01c221444a1894b122623b4307838106313ef61ae8c8781c2321c4284fa9938a0bfc7d48b5d16fe3ece2c0888a9f533ea47d98fbb9eee2dda7dcc5830b0a213a7dbc6371f293ed62f48f409f671f5c2f2874d16793ea64e288f71f523eb42c0862710a21f5c2f48fb195863ebe37d8abe9f5b3a745aa4fab9b962b127d4c9c305fe25642c0874d0fae179459c4fa59b962ce279fcf3f15ca3c3e7878f9d95ba3e1e37d8ae09e7f2b6456a86270b020bfc79f8ad11d6a3e743ed83771f0d3e762f48f878b3a3d0e0708aac9e7f19f417f83ff1e4d09461c28f8704a22e3c56d8b8515ee3cfc3a58b8c9e7f2b6c5478a0106fe176c3ed8341171224945948a37075221544858e3c8e6319dc0828c2e84a33e1c1c28251159a2be461d8f3e8b1f163c42b42519f3a3e1c1c28f3d05fe1cc47a1835f0e962e6c5498a0516ee2e5433e892516560ffc1d48819138a2724473886b04a20c5a7a1cf3d1f4a2e6c5498a0516ee2e645ca867d0bb63d0c3ed8925138a27241a08b2b11ce370443583ff07523e9e21c8d6904963bf27d2c74718762ec27d0c105164e0ffc6bd8a368e630bfc7ce8f870b220e1479e8ae715ba29bc4f08ad915c219f44928ad107fe0ea440c89c5138627244738dc111f621ac1c6838b1ca2055c0ac8aad0bba3e8457287311f471c0456f4fa187520bfc3ed8341087235a418c828f056e08342a44c7798ee3b127cfca9514a22fc27cecf87070a3b8461d8bb89f0f3e147c38f670cfa3dda7cdc1d90da53e1e7c38f669f230ea418c4f879f0e3e445738f99976e1d445d94f919f223de27cbc6291f2b15a43654f919e7a3e441ff8819138a2724676886b12523e3e1d48f8e9f27)) (q (ReplayFast.packedGroup 6 0x1a0c34386891abe35a447689ad1e71357e30284f30eda2a4c34486870d060ffc44e881705fe0ea47e48d5f1e731f4c685c2ff14ba2a8468588e317ce23e419c8f2b018a0e32685c2ff1e4a0c6406d8d0a9abf26844d68be710d6357a685ca5d15423cac68588f09e570ce47448f2b0225342e47d838d1f860e2a549c605113a0bfc40c8411081e0ffc5998a7b14f228d44f587d3134626ac42a89451e4a3e2c6848e0f03b2038454983191fa2342a707c8b5116e220c7dd8c7780ce1b2a549c9eb146a29e4070831b0416383a44ec9c519da22743e98b32913b27144738f8b1e4a0bfc4e4886b138623ec1ff83a911c210e41c6838b1ad20c6416f8c768edb0bfc3028a6d14522b9456883ff07521db43e988171032268c344868710aa23ec7928319071a0e2c06d8fc289e713cc1a284f31fb222747b08f390d121a1c34188131fae2a4c386874718ce334c5b64fd785fe202c4048fe3074e0f943128a9711c62fd45f388f9004e273c4eb838d07160afc43e8887113e0ce419b80c5022608cc42b85831f793ce679c8a9309e63f5c7624f3990160e9c6b48f3911c53d862798fd9113a0bfc54b8fdf0cee1a0c4098ff51fda23f44868f61101a0e9c7fbc38d02aa18727b0c37f0cb2196c7e783a908720b9c5088f6117e93fd61bf880b10120e9c719865b1ad20fb442a890b1ec23fce598878f1fe32cbc7f7c70116593f7e54b84f3113a3f7c7f689c51d893fb64738d69074e0ea47e8880c9fbf0dfc40583a71ad2238c7eecc751d8d22761048211113a2a4c405880907ca2a5c5fa80370e3a281244ec89d04223b1433b8a970d123f747edcfdb1fbe1e045fa8e409fbf3f6c720865b1fbd3f76108837f10162024719865b07da3f745958b310df23fae3c78b2c9fbb202c404865b074e204c341867706fe3f7442a890b1ec3394421c82e71ec13f7640588090cb60e9c107820b05fe18141bf8f250632036c0708f6105ce1e5c21c890b11f60e34637838a9ec301dc5628f6116d9383e4058809074e1894070831911d6323c4a288510b421b343658fb903a6144c43b489d84220bfc707889d08223f72707cfeb15273f6c7f68e0f15253fb66498c9f1fbd3fae4e288e716363f8a44ec6051fd619dc343868311393fae4e4886b138623ec4e28f5f04222cac7b48fe78df22cb27ecc4f31fb21a0c7f58fe71d613fa60708d1e9fcf27144738d69074e0ea4406880b152e3f447eb8fe91fcd3f5e4e288e705fe3f5c18d4feb9d6213cc1088fd90d061a1c3448677113a3fa454b8fe69927196c6494fe993f2334c6594fe7993e2d9c7f2ccd318cd3f8e4058809074e0f9454b831917ea03847f0c9f91f6a277244ec9c511ce3c944e188fb041e082c17f8605113a103c1ff89ed14f629e451a8bcf1c823f4440583a715060c6244ec9c511ce3c94302889d1fc227b453d8fd11c813f864e4886b075210ec21c80ad05ce2964039489d938a239c79289c311f6370417f860510160e9c18c838d01b603840ae88b1113a044c19c4fd989e60bfc40a89c51392239c4358fd9082223847f08d6906360e9c070880d10162a5c7e88fd716363f8c64f89f9127e27727f1cabf1f6a2d9a7ebc0e11fad3f862088fd510293f7e5f28b949fbb08444e4886b11c22cac7ee8779165d3f764e188fb138a370417f880b074e0e340d383389fb310347ec4fdb940a1de45064fd989e620544e288e71fb20e9c7ea8d689fb318142798815138a270c47d89c910d63d7c47382ff101a202c54b8fd11faa0c6c0708fd71fb2281437c8f6914113f6664f8c67157e0ddc3ef4fd78e1a1d1c6338c0b15893f564e28dc1049a3bf27e9c5e509dd3f4632d8fcf93da2f945974f5f91ce3c9417f83ff075210e46b48319071a0e2c16f82e30416036c63744f39ebe1a0c56b84f306821f6c2f48aad06b23cf456844f394de27847af86770d062b5c720865b0cb20bfc1bf84f310263cf456883a91ec22ab47e4c0e11ca23f1e19683189ec317a42e785cd0232045c0b886230aaa11d428487091db113ce4f08a6f0c0a29b44ef8a291ebe1a2433b8e4117ea0a142798ad10cb2325c405877d15c113ce1ff84f3102d3d7e79e8ad107fe20641a1876d939221ac4e188fb138a239c1d483ff1452277c53686051ad223843b684f29e7b27845378f3c9ebb0ffc27988189eab15fc2df48e18752073c21d476d8762278453782ff04260a2456e838b193e0ffc568451f821a2ab2279c9c511ce3c944e4886b138623ec17f83ff075201cc21c838d071635a418c8091017e07cc0ae88b11166230442b88e110be085424182eb0c6e13cc3b6856b0a3d3d462bf888a9e7b09445704f2585fe0ecc788c0e3063131de06d81f318dd01ce4e4886b138623ec4e288e705fe0ffc1d4838d07160c6421c80bf02ba0acc788406f80120dfc03787eb15562ba45dd8b61175e1954682880917721de43a58b9c80df0024037807318ee2eea789c1b908b93b2600e8019008d31de5db8ae716be31dc33b868309a7134c5b84e43863205dc1c64c7795ce2edc5e2c35f18ee1f4a541cd0f11aa09b41c880bf02b9134e39f8755174a38545a54099934626b442a88fb10d60262039c37f00e628745558ae916c22ee432a880d10123904156874b173a327c3bc8ec907d901ce0398b5d15aa0d7c51e8a8113ea2a0c26986770d12) (ReplayFast.packedGroup 6 0x1a0c57987d70bca2bbc3a08e0f8df22bea555c7eb16062b34555874b1c1d3c7e05e83389c1f29cc4f28acd15f2327c57683650fa626844d68c7510d6206433b8fdb10160e9c21c82e715fd2aae581854b87fe152c576496d91062f3c7dd896d1eca32ba4b6c0df01b222f643b848110a5152e53989e504a22bf2054c6831ea901be004837f00de2e445c78a01151e2b6c3f580a916a619546828e41171a19dc1af8c95117902a65c88adb151a27fc524860501522ca41718a3705db3e145c242e386ae0ea41ff87eb05fe238c475885511f231d4647890b071a0e2c40b8819087610e40d582bf0a9605d41718883179e218445a88771a1e25b40ed815d0d2a03842c58d710a32167a054ca8f140209445c4406f801201bc0548ae717760bb45648e0f176e03841ae87eb142e2a9453082ff0c0a2aac18c88e311d623e463a8c8f1e3e082c1078ec50d121a1c7e88bcf081e0e2c15f88169fa33eec4288f658b0616144294f1f81c20bfc1ae86051c1e2edc555831911d634644718c7511f21fac5528a61081a0e341c58d391032205c0d582bf16e219dc3438bcf1a1e3c7c63d812d169604147afc5e50b9d3c7e0d581d30d8e05742c28fbc955703841ae87eb07663c7c2068aab16e21a0c2bf8e5b1a712aae1088b9b0fd6285c5528a6105fe1f5c2f28b4b15563d7c78d88169ebf1be45d2878f17652aae17f85830b0a355c5558637090a250c2d04f3d846e3d9440b4f1f86ba038417f831b11d6323c4718c7517ce0ec41d987eb142e2a94530840d1032205c344868706720cdc74481070466220c5e7888710ae21dc7dd84809c1f03841ae87eb154a298417f86051bea268c42a831b081a3f62176cae7068a1fac573860505da2edc7078b3507fe24fc5b88d39138a270c4e488fb10d623847af4ee191c6215463a8d3916e2388e2f48c049c1f181457382ed15362eda602c8f113860ce440c810519792aae3f58be711f231d419b8819102e3a1c11986871fa10bb63f58aa514c21f4c4d1885505da2cd41ff8a939fb234ea176ca17154a1fac2178a61024a0bb4279c7d3134621547c58f25135625144d08c750fd6082c7ec8a930822103c4098252815301bc17f800901521f243f58a1d15562ba45d784f315960d740708c0511d62154647890b10a21894128880d166e0e9c78f8a2a980b0c6418d83a70422313c5ce44f38fd62ebc57484f31772302c5a6874d143d13ce3f58baf15d20d7c3e989a310aa13cc59b8a37143f1bec5ce44f38fd62aac50e8c9f1dc102a60548ae909e60d5c50f8b3689e70bfc60284f31596287c59b8d5f87523f22279cc0515d213cc5dc8aa914ca286c17f8605143e2cdc1d4893f16e615fc7078f251f1635a418c820b01b60ea417f888b127623f44868943071a23846af4e0f87520bfc47188eb10aa2f9c47c8c8f12160ce419b838d11c210ec21c810f046605d41718d5f8eda05726a6c57f16e534264a48d70980b388c50fcaab143a324c63e8be5175d13ce5558aa914ca286c50e82ff0c0a0d7c3e989a3135a320442a88fb0e9621ac7928f8b173a327c59b83a91a760c6410580db0eda13cc470815d07191db645888b310ae217c31b848089e72aac50e874b173a327c71140a989e602a43b68ae51e7a0d923b6c0a909e60d7c1ab876d166523762f384c30ba11db65518a150b2f324c63e8be5175507ee243859e815313cc302876d085e3cf47f181fb0e9602a450f82ed881a0142038cc4f141a327c038880c84a7383c0ec8d0880a30bfc3e989a310aa0c6c07080db1f163c9462b89ab128a268463a89a9180a23ec40b88190d121a1c2cb889d11062f3c43788b511ba21dc6878fbb03b2057436983930ad215ac0fa805105da094a2cbc2b9057e0b0c129839302ba1d54458887300a107ee2068fe31fda206440b8d390cee1a1c3448aa3142a0bfc7fc859711c623e40fd828507622fd47fb41fb9fae165c47488eb191e1d345a48d1911c623e45f38b6f1542297450982ff0c0a1cd45d184c31ffa17342ea859d0bce04142c18585158e35346af82bf058607ec7e84ffd9542297406d80e11e55165e5508a5d05fe0c6c06d80e10b2e23c479545979fae2a8c50a897d0b2e3c8a7fccaa114ba284c17f86250c7618dc30e81551ff2238c47c838d07260ec47fdc2bf17e13fe65508a5d14263e2c7facfbb179e1e5c5d84fed9fae2a8c50a82ff138a270c04b88e71e46165c18d4fe385fe181401682110416083c7eb87d3134626844d5885518ea251479280a9143e2a4c7ec88130822103c44e80671fc61b2a44ec7d31346320444e4a1f939e287c64f8a4c9fb31f4c4d08c7510321a1c34488171346215479288fb041600b417f8fd9005a0bfc7f1c6371fbf355c4ac40a993ae02a464f8a909fb33ce47e8858312b13f4642c88571166221c0ae8fd09faf28545518c9f1731165e2cb87130ed231f27e8c2bf07253d862d08fb9091221da6afc883179e21dc7dd84890b412a4e3e989a310aa3c944d08c751902205440b86890d0e103c44ec883110e2f3c43b8fbb09023ce442b476d89e618143b6889d152619dc34486871abe2ccc53d8a79146a2f7c409874b1fb61f4c4d188551e4a23ec17f880b10120e9c312838d07163f0c79cc58501b632ba240c5830902166a6afc2ff07fe0ea47e4860509e61db444e88171526))) (q (q (ReplayFast.packedGroup 6 0x31a42f88b4d009a06b42059047179e12ac82485bd0e1e119c24741ad835a068c09850498aca12ac26c504783621a045e750458bea0fe47a08b36925718945548a6514360bfc6b48f8b0632082c43f80d511b6387c2d685b116e617d42f8847b15962d3406b804d201e16242548d11207a0e44362c8fd1256272c26c86c50b7940f60d48fa8a013326c7008625193a0ed45b0874b173a0bfc18c80d50b62126c3aa8b4c9a230af4136471198ee18141bf80091d7e1c4456d840d068a2a344ff8a4905fe0ed481d89b91366239c47c8c7506320e3440b88191a2a05dc05f90090356344281dc2ff076a38043fb851d18ba19140bd8185071a258e18c88e711f91916322885f12c540ce64e83188e2331dc30282ff00120ed41bf8ebf081a40cc56a8a6d13be40ec1a0903d103227144e188e719d623ec7008e8b0fee0e341c5863d051a21ec44a88c10e222b948209043868e2ab2820c5f50fb51c461b08710a07f006c4bb4711851a40fc073831d03e61c4281fc00b017e0c74388c711042940f61a0868315ae3c1466e8ae4a077277c53682ff076a390c81d8819138a270c4738ceb11f635a418c8e01071a0e2c14481f3017e18f443f885f11b622cc81b815ca077390c5148a6d05fe0ed43448687207626e44d988e711f231d418c838d0716205c05f8fc2a0771a0c56b86870d12390c51489df14da0ed470087f70c7a3fec3e98c3b15c93fee17f89a31342215447d8c751ad20e2c40b82971ff540ce1bf8ebf068a40ca81cc01b133d40ce819860505fe0ed47218333207640d672182ff076a38043fb863d18ba001440c89c51386271c47388fb128a315c6b4838d0716082c4bd901790fe40d2002ce010c4a1f4417f83b50d0635ec0028a850bb6387c60280d5180535ee0328d7b18ad001634483b50fee3174700863d1c860bfc816885f000a00f4459833902ba23c447d838c9c870bfc1da8e428667181417f83b52076181417f83b51c021fdc312863d18ba405c1999038a06b3ea446d9036866740d41998a12a07726e44d988e711f231d46b48f8b06320e341c588171032082c05f82bf0d1231ba81cc819138a270c47388fb18ae35a41c6838b10ee082c7d488d3206f02341365035a05240b43e98a5ca06740ac711c34505fe0ed47118e439d1626e44d988e711f2390a711ca8113e6181417f83b51c4620644e289c311ce370467588fb067238041c681a70c7a3ea2711ca3d150227cc30282ff0d0640b48178b4f19d6388c55b50319d162f3406e502f8d0e1a2417f83b5205a26e44d988e711f231d418c838d0716205c06b8fc2a05b1a1c34482ff076a38043fb863d18ba21e443f8bcf130e40b440b89c51386239c47d8fa9071940b617f83b5057e1e5c1c5877711fa239c5234c5d85fe3172815ca8113e618145ae835f0fa640a617f83b513462684675885511f631d47008e8b071a206431e86891f51409e4dd89450d993e5631e8f94a04b07cc144826ca04702f42c585bea0431594368501f81aa387a80ec5db0bea2ae2000c02b00520004097501b89361c7280cca83179d405e17f83b515422a043a58a910fa6268c42a831901aa16c424d90158eaa29f2809c8eb1a3204ba801c8fd1c0218f4745840f08220bfc1da8d691f163ea4105887f20060e42033c3ff081e10440335011893616aa807cd691f1640361058beaa017162c06285be80cf1f4c4d188551f1621e45e7868700cd400624a85aa9f530bfc7c5831910be02fc459815c80cf27144b988b700ce2f3a793cc9d1f51019e03381d90da131de0048c7717222ba46eac3450c7238044dc8ced11ce0bfc1da837f1d7e1f4c18c8bb901c22b2c49f8f5116e531de17f800906fe3afc2068dd515b63f5c63b900106ae0d745948abd1f6a2d942bf86931e4d400617f83b5200220644e289c311ce272c67588fb063238041c680e10b2a069c55e85bf127e2d92800c2ff076a06ac349838d16ca23f4473831901c23f2a63bcadb0c0a40041a28a8d13fe0bfc1da900918ee205a804c79b200f2e24802c701170d400656d86052001400e46d826ca00329244ff8a8d068a3fe27ffc2ff1ffb222c4dc4ff985fe0ed47fb8d1518ef27144e188e719d623ec7928f8b1c020e343208c77183621da7fbc2ff076a21f444188b31fda38043fb86410c8621dc62ecf8b051a31744714fed85fe26e44d988e711f231dc1c64fd795b63cce5c6874b05d9375631c8e01136631d440c86870d12205c1da82ff11f20e2c15f838d1372239c47b8605194a2ffc6ea8a6d145221f45e788b302ba038c18e859d03e63d926eac3451ba93c1e071831c9bab20643448817057e239c3028d691f16236663b820b11b122f634386890c7238044dc8ced117a3c1c57248bd8c0a22f263bc2ff1e4a0c6406d815c917b18e470089b911ce23dc17f83b5194a22f41af8a5d15422f3c6878bff02ba038c18e859d04163d925ffc58517fd22f631c8e01137223dc65289bb128a26cc63a8ced11ce0bfc1da87d31ad23c947c5831914ba2a8410580db00de152e3438c7680df220c45e8bce80130024037854b16092aae32a8809101a3754720454b96062b345558b010a963f5c7998af89fc72bfc3c78afa9faf2bdc4f28a731fb60e9c64f8aed0fd63f5c40c89c513923704435834b0872093c77e4fdb901a202c3c08bf49faf) (ReplayFast.packedGroup 6 0x25b401e803b025d094e3f5881907fe103c208835f09ea1c3c7a989a3135621544a28c5904a61b3436581d9116e29642b5887897fb02c40568aa110271b4c5fe8f5289e7001c136405186be1fac27980508e1f0d7c3e98c191e4913d61af8f26835b3bc47cd412990263ac2004c37f00123afc0d68b05159a2bdc27a8af102522bd43158b010e1e27144e18dc11e8904a60d6800906fe3afc58284f515e229c44f18af7159a18146348f33138a270c6e08ceb11f63d1431e863f060a10347c088771836234c094835106723bf40d38233046a3f2e136839282530c142068f81155e17d40944f81876e1fdc146838a82532abc206863f0c7a29c44f1887718361f84182834106ee0ce457681a702513d6e208840f179d3d166758c651e8a30ec579840d060a0d446044f4595da3c645574f33835a00241bf8ebf160a13d45788c6915ee3b143418c3b15e53c5e1828f5a9e070ffc62f4c69835a2c066348b008a2f206420784110ff21fd4365854b076e145c5f84e8187160e3c186815c98d33d14566498b867204142e7479d9c1e2be2387caf515ee19f476244f5959a13d41a8870f160213d457b863914e2278c5668aaf06962bb43ce89c51386271c47b89cb19d625143fc87f5076e0ee47da8af30d0615fc4c5479d89ea2b3457b870f06962bb42068aaf160234e47da8af28e1f3c1427acaf70c7229c451689e3159a1c3c580840d09ea26e44d98ceb11ee370463a8d39102e206468a8af30d121e74557830506723bf46028e89020e08cc2f28bcf110e3d9442b8aef08fa166a62fc3af14e7075c21d479d8bd20c1460244f595ee2b343878b01081a18e45388a2d13c61fe43fa83b707721e7427a8819138a271c47b8dc1128a1b34365851710ee0c1419c8efd024e08cc7dc859c927f29cc00c801d0036265a27acaf7159a1c3c580879d0c721fe41dc83b70fea10345388a2d13c61a24343830509ea205c4e288f71b820ce477e8107046608d403744f595ee1a1c3448a71145a278c49f84f48f3b2abc31c87f907720edc63287f5081a29c44f1879d15e61a0c2bf8d39138a271c47b89cb128a262e6be85bf0d9a146c42f88b9034207623cecc651f6a2bb2387caf70c7229c451689e30fa6268c4d089ab19d631d44a287f90fea152c1db83b90e1e205c40c86890f3a24fe3cb8afe8f3b2f3c049887913161dbc39f879c8e1f29c451689e30822103c27acbcf10f21dbc57f41ad801206b43878ae9068a2ba41da8ee31c0226cc47c837f1d7e0bfc7408b83071a055c0ac8c5f16c226ec4a28913137233b46e088e7172235a47c5831904161f4c5dc8c6909ea3d3419c44f59552299450d8acb01ce24fc448889716e6213c42f858709ea182a740cae9068a2ba462f8b611dc638044dc8ced13962e0c3e98bb918d241145658c3b1c062dca6eacb4d1b962ed262fcdd517211c3e0d6837f00123afc62f83450e1d32766758e0098ef18e4740470f835a00241bf8ebf0e1e317e56d8ad9134b1034362470f835a0bfc00483b506fe3afc3878b75081a269447188ed11f231d44de838d1032181c70049a5881a3ccc4d28b5305fe0ed41bf8ebf0632035462f89b318ea2064634cc3b1dfd317e5ba82ff06fe3afc70086251c3e3bfc5b28f81103126965ba82ff076a0dfc75f862f1c0226e44d988e718ea0c6440c80e11f963bfa495c9a3134223ec63a838d0c0e2062387c1ad06fe002475f840d1c861b144fd8a45151240a43e98b7f0e1e238c4768c75137a40b440c470f8d8a2a2452289fb1c861c3c17f83b506fe35a47c5820b12562aec8178819138633ac47d8a191c020e341c5851d202d24ae362892b136631d469c893f16c524ae2fa86c5151229144fd8e43205a3c0c3ed48e992f6152c366888302fa3c5a286d03101ae19f42a586cb179e21e4429850d0b1a182a388cb7f19362a244fd8c9d134a400a387c2ff076a103436289fb148a2a245a886391c0226cc47c8c750716205c40c8d15057e1a247fb46c58c5619f4700840b97e62062126c6391c0226e44d98ced18ea1f4c62f8818835b1c44574834518ee1c445748aa914362e4430282ff00120ed41bf8ebf035a390c12688e311da2f9c47c89bd071a0e2c70087f7051a18f442f88b30672069e0d380c502b909365b0840b17720dfc75f8e431552286c17f83b51ad23e2c18c820b0d8a26e44d989bb1b8223e44a2838d07161c3c12690168e1f02fc073889118360ce40d3815c8d8b0ed417f831901aa0dfc75f8e431552299450d8e010c4a18f470f85ad0b622dcc2fa85f108f62b2c5a680d7009a403c2c484a90d8a3e2c43f88db1ad2082c17f838d071640dc7d4440b993a102c233cc9b1c01102e1da82ff063203547c58b610e962e741bf8ebf1c862aa450d86250c7a26942d8887b11fa126c44a838d0fa62d347d480bf1356069c0cf80e71a32013409841ad98ee1c445b08ae91722181417f8009076a0dfc75f9009177206b44dc89b31376239c6e088f9128a35a418c904515960934818840a849b18f4126440b85fe239c5748d6904163e2c5548a1b207a21fc1c888db1a2109365b087d70be22d342b486d3024e093419d41ad96c22ba48048bb90c0a0ed41bf8ebf1c023a2c3fb863d125623a447188eb1152219c68c81ad0ee22ed20d6cb611552299450d887910f624648228acb0fae)) (q (ReplayFast.packedGroup 6 0x23ec5f38ef2977b19dc5c68bbd1dfe2ff462cc73f170d2ff65c68a879c2a2a1a5dec125171a195430e80990b621d2c5c2849b150f1d5459f40958fd60254762498b837e034a4b6c0990c4123560df8620908f0764409c87d1171134e36885150d9902660c580cf01f9025602887eb05fe0dfc33b867d0d0602645728bb716fe28545518b6f0caa186c30e8155081a205c04a826b16662ec43c78bab174613fc2828e15192e203c7de8be50942062c2d8426b85fe0ea4728838d03df23ec48540958cfa2dfc3418b6f0cee2b1c1a285dd012a215460240998d0619dc028809909a62b9a04cc09906c21f4c4d188550d0619f433b805105fe0dfc0f78ad915ae02542ec8ad30e9e2b8a0f7c09906c21f4c4d1867d00a21fac27a840d102e3cc41b0885511f61a0c33b87eb05fe0dfc32a80950c3a05541c9838d074e203c0f78a850bb240520f7c2bf0cee195430d861d1b461a0c343868904d629045438bcf11aa2dac136850517ca07bc0b289c084d717643a882538eaa2d1a063c67706be1cfc3a8840d018e3bfc59e8e1516f1031e17f837f012a238c5f38252812b19546d185ab0b5a187430d80d50316033c0b884710a460c640518095074e14245f2880e81330144004884701321a0c34386890cfa1fac17f826b148a2a24063426b8c4a1a0c33b87eb05fe0dfc30e861b02aa204c1af8f5304d6268c5348a8510aa23ec2ee85ab0b5a391c29180d5177a0e9c18d880f04221e0454848138cee18740aa861b1b461a0c3f5837f14de3c1456b8aad0fa617744d185ab0b5a23ec72384710a4603dc07683a702e2203c0518be50a1109ae17f835f1ea626845f3826b06be3d4c4d188550c5223ec27a86770c4a18740aa86870d1216443f582ff081a205c1c982bf179e224c46a826d0016082c073831a8c530bfc74140998d061a1c344867d0fd60bfc3148099148a031e0638ad881331a0c33b82ff01322b9c5648b7106be3d4c2ee89a117ce10344c540998c5219dc32a861d02aa0262314c0b1015a204c53640998d0e1a243f582ff0132277c5148f050fa6268c4d089ab11f62f9c4a28eb11d12391c43e83a907660ec445c81ad15c5026617f835f1ea626845f3809904d700f401f833a81330d7c7a989a310aa31644d5894513422f9c47d84f50d061a1c34486770b221fac17f8099081a205c1c6839307660afc5e7887d10f222e40ec81ad0da615a4129cb6d168e3bf470a8129846e2e82028c0511fad019e17f8319071a0e2c06d81ab1f8501463f582ff0252014440c8411081e0ffc0338a6d14522b645728ad50b02189c38783611b79019e3f58819081e104440a806706ba094c4f98a81147a2d745a88df509ea268c4d58b5b10aa25143ca8d431eb621e477886290d95094e3f58819070209ac5bf863b0c6e25b2033cd1b0fd6206412986270c7618dc4fd8a4515122dfc1af8f5319da019a129c7eb10320ffc207841105fe094c5bf8a5d15421c3e2c08f15111625ca129cf5304a626ac4a2897a80a319f4344868713f629145448ad916a22dfc79984f51ea61c3c02889ab081e0ffc7ad894510fa3eec45c81d916fa3bc4369412997fa04a47844fbd8ef2203a4b6c0e106ba1fac40c840f08220bfc6fa89a3135621544a28c59063625ec4b6808b1fbd3a0e1d98e829f43076477886d09e131fac76241298c4a0bfc33b812915ca2b5430e81551452277c53686870d121fac206881705163c2447e428b87260e3414582bf1a173eec5e741299a1604a468dcfa116b9249e28e887882530d7436380e1025202ac55081331a363d4a094c35d0d0e1a2433b86250c0a1fac17f8f331426297430e81550252205c5d88797179e3eec1d889271f15342e34386890cee18943f582ff1a162a0451e8b5d06be13d47a989a31342187447d8be702aa3bce2068eb11dfa3a241c982331885342e3028d0b15421d4454e4d0b8d061a1c34487eb1de6284c52e840d068a3ac468583b11fe92ff63f58ec505fe1a24343868317fa29b44ef8a2915ca2b5478287d3081a3ac479c89a31342320442a8be71e563bf474480e110a22f3c18d81f11ec92ff634386890c0a1fac17f8bfd06ba3ef45408a3d16ba37d427a840d1d62268c4d0885511f62f9c6a183391dfa3a240838233179e343c46a815d1f953ef61ae860501c23c9c799840d1fb23ac2799c6870d1225b42078f3297fb1a0c34386890fd60bfc5fe8a81147a2d74063c35f081a3ac43e989a313422f9c7958339018e25625fecbfd0d061a1c34486050fd60bfc7798a1314ba10341a28eb11a160ea41d983b117621e5c4418ef1116a0764369897311ee37045ff8f2a9de70bfc7a989a117ce10340288a93807a00fc19f405186be3d4c4d1885518b21fac549805084d70d743f58819081e104440a82ff01c23c9c8018a1314ba2ec43ca8f5b1a1e3bcc1d8820f1f163ef447185851eca23e4135839100d20572779ca5d14260d740708f27024a3bcc4b988f711ce3f44105831aa0070d740708f270fd637d44b689ab128a152a6a1c2ff0766350a7eccfd91761357e17f8d5e9fb318141ae80e11e4e3ccc3c78f9b97463d163808baa9e6703841ae86870d121fac17f8df512da268c04488551fb20c6a793c0b1015a02ac369813318d322944b9496d81c20d7417f8df509ea268c4d58c8110aa346462c831b0416) (q (ReplayFast.packedGroup 6 0x3d720abc05100e62b9c1bf81570cee19f43418ad915ae19542ed8c2f0c3a16b40dd80d1013203dc0b841578b2201cc004805115ce210456883ff0fd620644e289c31392239c4358c59035a2b6417f87eb07520ffc47d838d02b2055c1c583431b8e35a418c82bb03ea0a242a441ad8fd6164430283430a6d01ce02887eb05fe002413581ad14c22a945af8381166a0ffc1d483571abe2b2446c867d0d121a1c3418b711dc217a479280731d62301447d806691b30d5c1ff83a90fd60e1640c89c51392239c6e0886b1f4d0e065d98a17154a29841c089c5070a0d147874385870a2b24424871186ee395a387c1051ea9164e2bf85bc870b271c4a289c511ce23dc50b8aa514c21fac17f835d01c2350c18d8d1b0b26222a1c0cbb30fd6103440b878f175a1c045d241ad8fd60bfc42081ad070a0e041ff83a906ae0b9c21c890d1216242447388fb18ea0c646b48f8b071a206440b8d1502ee082c0d5867d0f2e2914544901887031fac17f8b23164e160478d867d146a29e43f582ff1032104420783810e1d0e163f582ff16b62df41c28cc4835b181438881ad138a270c4e488fb10d6236479889c51b820bfc5918ab317be19dc3418b250bd2173c206810518d70d1419c4bdf881a0d145de89c51b821fac17f8f6906722cb40828c3916362c9253dcf6512b1236647387eb05fe2d6c59883ff07520d5c47084391ad20e341c58f8b05be23620d6c6050fd60bfc53d8f090cee1a243438683035a0ffc1d4835705ce205c21c8797121a242c47388fb1f160c646b4838d071602fc0bb820b18dd06b63f582ff164627ac53c8a3515662c942f4840d17be173c3cb8345020a220c5e78c05067222d442a88f51f163c944a28fbb035929ee30287eb05fe2d6c52c8a9d16622b141ff83a906ae206469c88171a2a2db42f48c0510aa23ec79280668e230bfc1ae871118d627144e389c911ce25144358d4318b22c8c69986770d062ef439d8a7a9a6703841ae88e718ae28d453c88f70636346c1088b2b06320e9c2c988510c4a3ef45974c6b86ba1fac6358d33102e1e3c73b88e7177a357c51b8e5c9cef243462c8bbc9a670ffc5de4c6b86ba1fac20688191a72205c33b878f14f6357c73b4a7b964a2cb4436c5e517b11c465ad8b3107fe357a135c7eb05fe1644388826b170219f44368b3507fe0ea41ab8819138a270c4e488e711f621ac6b483191f160e2c1c68c590872082c0ab815918d521b6388826b1702014453d8bb30cfa21b44e288491b820d743f582ff081a0ce47b48105021a2e9462a8b7090db19f4784426b8b220144004884104d621b44e289c31392239c4358d331d063cc61ff8f1587523d8a741c5911082270c4e288e7139221ac6998dc10fd60bfc593867d081a0d1419c8f69020a2cb47418bbc9df71c045974e83938a1fac62a8b251aeb161c4454d3391f61fac17f8b3107fe0ea41ab843b08720c646b4838d07163e2c0ea82df017e3a0a436c00900a221043f582ff198a34cc1ff83a906ae0b9c40c84390cee3bfc4868c2f1b8221b2699c00900a221043f5837f164e19f47634cc58fd62df46628b30971b0ffc40c426b801201444208b8d04d52ef63a98b20971b27244358c5916621cec3a38b2d11ab1be459548bd8a9e15ea135c35d108210343f582ff1032205c68a867d0d1229145448b2716fa0ea462c826b0f2e243443e88e71166350c18c80d702b91c4602885910c0a103438888bd138a2ef46e08b3511aa29ee56488e98bea0ddc3ee48d597660bfc1ae8339066e0414086823716e22e9462a8848917b1fac69c8b71103219dc40b8bb30f1e2e9470a88498ea62d2a388c40d0caa002402888410c0a16443f582ff06fe1c4442489c5177a239c53d8ab30bea0d142d680d501ee0c647e78d74909319546d188191a7219dc80e861b0c3a16b42d58471013203dc07681710146026c3848dc88e2319540048051108221243888b309093195430285910fd62ef4135881902aa34ca388c7530e8e2c84595850d8be24042199ce1f01321872126c8d50c35014600480510fde21243888ae5068a2e341da87eb05fe0ccc2068b5d049a18e470089b311f231d41c6838b102e22f440c4333954229745098b8d15ca10bc1da87eb05fe0ccc5bf8efb0cfa1b147008411081e26e44d989bb11ce244c63a8945186a0c647c5820b0a1a23a2388c7111fad22f615f88bc8e233c1464a80510e2228a44ef8a6d0fd6103440c8d150d121f4c3f58e43076a268c6758e010fee18f47fd471180a2119c3f58711081a1b148158b5088cf18e4233471180a21fac784867d06661c443e989fb151240a2199c7eb081a390c2c887eb081a0cca787c6870d12239c7928f8b1b8223dc17f840d066e08cc11a8bcf1f762ffc03745939aae164c2b586ca9de7068419c4d1b8b42167c31b8d5680a3014468d4e83841615226dec6cd0d9606840ec856b1e69346e5728d1b17461cec5d84d1b97622b9437c8eb698b30ffc04ac3a91ca10146787809500a12ff61d48f92977b1fac1ab8536950f15b46e581810da11d563a98b48818f10346044095938a33b47a9405180a202545c78adb171a3c2433b8bbd018e3bfc5438c58818f2af456d8b8f0c0a2ff42da85dd0eaa031a5fec677171e195430e815515b60d7c5468a490fd60bfc5b286930d2213d47a989a31342) (ReplayFast.packedGroup 6 0x327a2cbc5971f951b06019803713ea197c2d94597816a02e436086f687cf197c2d641e197fa3e3c3ce83e70cee2f143a88a1515462edc2cb8b6f0bbe07841f28baa8b2f2a8c50a868b0b2e2dfa1f2cf3b1d220f9471b4fcb816a02e437a4fc38e5e2d5a7d6c041007a17025e2c67717622ecc54f8a11178a2db42ef81e10e9627445cb4f99972e3ade39a8ba0978b284454f868b16fa327c3a58b9687cf3e3c5e28f990f3a1d445518a151d6e0f9c5d54fa780da25021f3cc4f07ce27425e2c7eb178a2ec2129c2530ea21d527cec7eb07fe3e847b5881884a7094c5d84f9b89fe15e27c7c79d1f3a2ff65fe840d0fd63e6c40b89c910d61d447c74f9b97fa1e3c3a88f9a9f472434485890911ce23ec63a8f8b1ad201ce1c6807307153e861d48f8c97fb2ec459883ff1ea62ec41af89a3135a21544358bfc9f3b210c7cc4f938bd6192c8084bd98bbe2f627c7cf8f16652ff65d88bfd16613da61b18f029ecb0edc7b188770c7a1dbc3fa4f638c7e0ee43fc43b7876e3d363b887f69e6b272c47b8f551e67049c6b84f07938a271c765c8f7139625146b88f4d1ea91e760ec879d15fd3a0e3a98aee8f3b2b3439d87470f390a2e1b181d70879031618283391e56161405e80c5051632ba72ec2371df9388e57e870115f529ce238852309411db630e8435813216c216fc3ff14e507660288ae91c460d1457481d9173a292c5da41d995d23a0c5dc81d911da26f47008ae9172218e45b08625176a0b7c2f88f3285bf404479941d995d23a0c5dc8b911e6a2d8431c8e01137625144dc8dc105fe0ed45748bdf15963c9461a837f1d7e2aa45328a1b05be19dc21a8f0703b22ed221ac2ff11150b7e50d8ae9186a082c31c8e01137223dc7928aa91f1629941da82ff0632036c3b689bd10d626ec4a28dc117be0dfc75f85371eba39740e78ecb1366244c4dc88f705be10d40378fed0a7216043054e5d966e39745da4f359e6a2ba27aed0271c013cd679a8bb49eb725143674f359d062ee41da82ff063203547878f338ea62d32793c4a90b793c3e2f88a189d072e441af84672011388e0288ae900122eec7118841166e2ed41d482e71ece3a0a783c57f16e617a42e781051ab13a0e5ce8e83146d3b86439887a9d9728bc5744e8390aa242c51748b590d625e20ecc20b1aae3ee42b588b50da606940ec4e778b02166a72ec42f1552286c6de86cd0d9615ac42f88b903b2068c19c4e4398323d4a71ec1d5030a1b32711c05115d22ee43a88bb49abf17642d54d43817a044a68dc6550b5931ae32a90109027204c0ed4051800a00240288c6b171e1fac5c5840d1a36205c5c4878f2009346e1da8d1a92c70bfc31286071c3e0e3406a89629a67239c18c4d1b938633ac3fb8cc58ed60bb2135c40f08221fac1354c6b95b62a3452487eb05fe0dfc4208b2907fe0ea41ab8e3d121a242c48488e711f631d47c58d69071a0e2c40c80739a2a205c10581ab057e310a002c00500e6298e2068ae30fd6298c61bc8170f1e3e8c5704a9399d623c2531c3b5138633ac3fb876b1f3900160398051000a10343f586c5076a0bfc5318c370d121a1c3418c6b0c7238044dc89b319d6370463a8817152631e45348a850bd20d146024c7985fe26cc47c838b057e0e344dc88e711b221f45e788b31ffe16147b2815d04163c1a635c7eb0d8a388c5a84c37876a1fac40c89c319d638043fb863916b61dac7d64a638fd61b141da82ff186e2064531863917be2f365e68e0094c70d7453187eb05fe40c436289f3147a40ba61bc35d14c60bfc81883b5138a270c4738ceb11f6236461a8f8b1c020e341c5820b0c7a405a5efc35d1a012a0e5e6831894c72a0431c80e11e4d09ae5418f5a800b01cc1da80510fd60bfc2c8800504d619f4344840d14c60d147219035137226cc47388f906323b2c1c64a638cfa1fac1ae90350fd60bfc1ae90310cfa0ed44dc89bd11ce21ac46c8c5f14f228d4817426b8fd610343628819138633ac1354a19893616ba45bc5890b790a2637d8b2e800b014403982890d061a2433e83b50fd60bfc45b840d068a001472189b91366239c6e088f906320ce41c680bf022631e40d349a599d6301246cc02b005a0c7245bc6890cfa0ed43f582ff06ba40c445b840d000a26e44d988e711f20c6461a8f8b071a0e2c06b820b02ba22cc61b8c75102e1e5c13648b78fd60bfc1ae90310cfa29645078a9d081a40ba144c42f00e60ed402887eb05fe0dfc14488d9134a3c244e289c3138e370467588fb128a38047458a190c7a18ac3b889fb151221dc60d88b7071a069c63548b78c7a18ac54489fb10f222dc5228411081e3e824d2c07305121fac4d28b7c91b30ed43f582ff06ba40c478489c51386239c675831918ae380406a80d70c4a18f43158e1f148a2a24531900f0b12222a2a4c62b0a6f38046f086ca870318ac700428980a201cc78489c319d61fac302840d04d70d1481a415981623bc20abc9870eed01ce02887eb05fe00240398ae714da28a44208ad107fe0ea40ab8ad502b219dc33e86870d062b5c0d68aad0bd2173c0828343180a0ce442a88fb1bbe3c9403389c9102d06b61ac8d5e82b3210456883ff0fd60bfc40c89c502b23ecc56c415995a228a44ef8a6d0c0a0d0c17f83a90fd60ffc40c89c311f60e2c4e4886b138a239c6b488e10512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e44d988e71b8223e463a8c351f160e2c1c6840f041606ac13688db012600f419c4751876a1fac700903b0d162ef451e896314810e163f5868d1a2a2fcc81d426b908a3c62039c089081a2a745078a5904d60d141da87eb05fe01cc1da87eb05fe38043fb86410c86317443f8879130e1ddc52388e311f231d41c5838d102e34540d582bf179d09ae1a28a9d14b20ed43f582ff0d8609ac039c9b91366239c47c8c75186a3e2c039426b96b62a7450783b50fd6380481d868b12c62db2044c3b50fd60bfc13585fb0bda17842fb83850ea2103440c89c51386239c4e58ceb11f6236470087f7076e0e2c1c6876f02f6217c459808906ba2adc55c862f1091022617f83b511b205ec43f88db10f630d418c820b017e09b404680891f52215c3178609169e3c9c59c4751815a29a45408c9514f9165e015802900ca315c80989da89eb22ac4ab43858fd62d6c7948b6c84d70ed43f582ff04d62ff42068819138a270c67588fb1c021fdc1db838b071a1dbc27a8345070913d66718a78870b239c17f83b5186a082c0bd88d91b8221fc46d826d05763bf2135c3b50fd60bfc5078a9d081a20644e289c319d623ec70087f71f020e341a2817b0a3a21fc4c388e7148e1dda09ac0b5076a1fac3ce813509ea1d445098a5d15422edc1358597070a0d7456385e30bde2dbc5ae86930d221d544d98c79194d1d562bf87eb05fe38041db86430c8221e45e78f1b081d165e3a8826b1542297450983b505fe1a2c5de8b6f1372178c2eb88e7158e2f7c5ae43858ea209ac5508a5d14260e144d989fd18850e163a8826b1542297450983b50fd60bfc3618e012076190c32089fd11c62f7c5378ac70d26178c5b7426b870a09ac1ae8ac70bf21d521c2c68b16de177c3aa426b954229741da82ff070a26e44d988e711f230d418c8f8b0416165c5ae8bdf1e4a2b1c2f18b6f0d2209aa1c2c3ff08222a8452e8a13076a1fac17f86c31c021fdc1db876f18860e14321869110be2dbc45c85df0bc607745a48ac7192b03845ef8d2d18f5310e2cb8b5c976f0d1420684f50ea22a8452e8a13076a1fac17f8bb70d1a1a3c5de89b91366239c47c8c75186a3e2c1c5840f0416310a5dec68f0d1a0ed43f582ff1c020edc30386330c6a0e3443c88ff179e27242074bb789ea1d445508a5d14260ed417f8b7f176e26e44d988e713fa0c645ae80d503f52ede27a87511542297450983b50fd60bfc3618e010fee40ec3b7864313fa238c5378aa3835606bc1c68df911f929be1da87eb05fe3fe47d48e97081d27f61da87eb05fe23e463a838d081e34540d58ff69093069c7aa45978bd61d5227ac3b50fd62ec45078a9d06be1d2c7a984f5134633ac42a8e010fee18a428e815790fe055a09ac0b5026a0d141bf875119be0f9e37d8baa870b1fac70083b70c8619047ac42539366244c30541e191fe26f209acbb11c860d7c3f58c35081a3f5476240b58f3a0dfc0f080b515ce29bc4f08ae3107e0e1433b81350bc217dc56b868b15b2193c1f38f3b15c104d633b883f0fd60bfc361837f04a62b442cb834315b21a34347868b15ae04d456a858117a20ea41ff8a2914da1fac17f83191e4a038406d88491b823cac19c88170226272444f886b10fa0b8421c484987fe24344e2843b081e204a1c2c7eb05fe094c56883ff075220644e288e7186e17ec2f68aad15aa0b8e1ac8d0084a720fc4f08a6f07ca2b8205ac1e10fd60bfc3ce8385016a0b8c5308aa517662cd41ff83a906ae094a171c67705fe0dfc41f82e3186e17ec2f685e10bee0f9c4248b25169e2ae41d4835715460cb45ef43e78c9e20244068e33055a0fb40c681930c3e1bcc2a68578826b20fc32f83e7185e27f409a86f095470ffc7d049fd907e197c1f38c2f0de203340c880fc90931fac17f86930d221a2c5938a4515120ffc1d483571f422434485890911ce23ec63a8d6906323e2c1c6840f041605dc80c42e385fe1b0c52c8a0f153a2cc41d48c370bf617b42f08ac516b62db45ef868b05c5165e32786f1101220340c980b9855a0fb205ac845016a2ecc05c87d686cb11bc25041fb8c9616b205cc5f7109102d642286770d860d942cb85e1016a32fc4fc83e516d502d605c85970bee17b42fd88450cee1a2c05a81fb06ba2a8a0fdcbb713fa23ac64781fb15472b0c4ee83e483f72a8c1f289f503f627c2551cb59168a07ee2bf80e103f502e637d85970bc22dac42280b88b2f21145518596911b223434a45978b2e2ef24fecbb713fa08441d38d68977b1d1c5db49fd93fa35b45bd49fd87ca203432789fc976f28141f28b9495471bec422859715461a2c6728b6a86cb21141b2438583c21e745db838517662ff459a4385870a2ff461b85f71779311e332880c986f20fc3eb4bfd86ae3e721c2c7eb16620ffc1d4835707092ede0f0879d176e21143f58ec5138a272c3eb85fb0bda17845648b5f1b0e2dc25dbcae518ce3c2454b8bb713892f162f08b6a976f1bec6728b6b108a1f5c2fd89cb0df62a8c7018ac295cb211454fc5f70fad0d9654f8a1107ca2ea20f0c7eb03c22b945718bb715a20d941ff8c95186d2ede0f08ae70f3a2b8442189e114de0f9679d866507c9094e7d18fa083c30784129440f8fd6103c3cb881695171dfc62340b98cee1a2c55180b5816a02e4545864f0de52a8e37d8b7b141a) (ReplayFast.packedGroup 6 0x19e3618a1d002e00540098467194e267c1da87eb081a0c144eb89cf004e39643e989a3134233ac42a88fb18ea38047c08ea91d8a345449586290a3a019c3224ca788ce0ed450e840d060a005c00a801319c617842f685fb13f227d44ca810d01c2329a3aac03300621d52233c03300620d041a3834913ba28542fd875483b3294c50e89e90fd6103418289d7139e005c00a8013140237644cb86c5076a07648318e0119e226e44d988e71b8231d447c8e871a7234541c6838b13820afc5e78d0f08ce28541ba8fd5068e000c4ee4fd586320ce40bb81a688cf41f42334dd994a628744f487eb081a0c144eb89cf0066005c00a8027002600d483d83290656267c1a083a70fa6268c4d08ceb11f631d45f387f91ec63e041c58e871a2a0cdc31e88770576220a529c0770066005c00a8013006a3f548478dd9135e41fc20d841d083e09fc0538a5313ca2fb619484410655294e0098017002a1abc4af86b313f2161c3528a530aae27a43f38305076a266c3b3876911162fb283fc013002a005c7ea908b107620aa6eccdd920fa285441b907f2127339c4f04dd9906e423c7ea8dd921254256830895ea127005400980172102265c17e88370cee20ac20d841d083e27a405386b30ab61abc4fc895f0fda161c3e78da51bbe0cdc11887230e5a2822847cfd5211e20a2818d03111e929be2c08a6ea12311143784c9b9a462642233c6c31936119a847c0150026005c41d908aa11b04442df44679402005c00a801308ce38044db86251b45240e42f89030791422e4cf90899422328e3a187371945421e37c8a08a10b005c03c87570a113d963f38f64a10700cc0188377029129be0708a6ea0f700cc01a907aa007365c1954fd5a00602840518017002a004c0128fd513221ebc39790098df62812801d009200541be00b8015002616042bf906ea0bb00dc0188017002a004c39c905ca10300cc01a83e3065541f61a0834920f941fe1a0834520fb1aec4f2507b86d60ca283cc3f70cee20c2470c3fd11c13a163f584111d09022e1b0808aa0ef005c00a80130c4a193c4af85810b3934fe3ca8d3ea0eb00cc01881e30bf2052a28ac8351051061e28985151af905f60c3843b030205f46b84187830e060c6b85073846201dc0188035056208d417c907184c22782837c9c10d56257a044c691011141b617882daa0d71a6c41650698cf2372a833c7a9014d41962b686d2a0c7005c00a80130c4a18e46d189b6a0c319542d8505f880a0cda48ac7eb122941762748998a0b71f4c4cf50598fc6345a82bc1c5037e0e827e5cfa91f9607a282ac1050392052270ec0330062054c0a781c9020a3872829c5e120a321144574cb3987232ca827c5e51965413603a80330062054c0a7811903d1412e03b8031006a098c13382c905f1355e4eb89cf004e0c6c7928d56a08b17a481ec3790fb540ee39a8976a06f13d4097503585ce28ba818c8bb1a9540be39c8024a05b17ec3ee502b93ba40a62fd87d69af315fc0708d791b0936b62bf8daca04f34bc6e5501990821f6280bc037006201e445ec4eb117a13ba80ac1d7119e3492809c959129e3612807c0a720131e945065003814e1e8c5064fff8e8a00927fdc41b107620b27facdcb12e625c44e58ceb0b7a1f243fa41478ed6009209ec13d028e3fd27fcc2e712ed3fde2ab86209feb00cc0188017002a004c7f6c14b029217f41bc8fdf996625da7ecc1bd08493f5e4ec8017002a004c086833911ea22ec6c28f550b0e26dc682895e9fab1e845064fcb836e20b27d1c8330fb600cc018801318663e8c2f48eb902923ea60dc81e89f47309c41682d9084a07040db81489f3b0f043ff45d78bae16b27c7c3711f1703e41934f59896212cc5e94f5387d20fac0404f299286252c5f388ab067210c40964f2786723bae6ef87ce9c8714c44044e0d9a0a1954406880907b60f7429880809bf316047b74db18e762ba26bdc33b1c1a167a67ac57f01c225242cf4cdf88de133a65fc73515d1329e19c8c03980623c264acb3707f22c7a14fc39f053e0e92642c72f174d31e659b8ae918bb0ebc4444c43873e0e8c1688e8c9863101417e8e111d5d07461e181d1087d30660fd864b0132187451d862097fb06e40f24be988da1fb45884bbd8fce11b45884a8f951e006c00c89a6976f0c044454ac7841a2fa2551c3c50eea1fda0d8c04110f206c2537c3b50c5e298e18c8c850b39284e41d8fb493fb06ec08e49878e061c144cd41b18a8e06c45e7496986720b0419d43038b1212a42e040d781ae0c0c18c49638b5a16bc0cd8cf491b33bac618484980aa13aa3bbc01b003a01123aac1e302a51d4601980370b651a562e8855b070d13ce3458b66870b16043074135819a03f205ac0b500e6298a045c0e11bea306418c40898f2a12ac6d84073816a1e7409a808900e610341a2808a812305ec322408b8ea20e143bb83b50fd60bfc0458755070a1ddc27988e3012113ce70086430fd60edc320887f11b60ed431782ff11f231d44fe838b081e13ca048c3851c02190c3f583b70eee190442f8969076a18bc04582ff0d860c642ca80911f5229bc34a838d008200f447e89cb0b8102463f58aa281171fac047808b01221a347fc43858eee1d441c247778fa20bfc6bd475194962a4439d86f915290e161da87eb05fe1b0c1c287510eab)) (q (ReplayFast.packedGroup 6 0x19dc31288eb133234642fb812d03921bc24cbc75513f2294c0ec80e1021a0bf400289ed0686265c794907694a71d544fc810d05fa00144f68343002e005400989af077e294c2f685f713ea27c426ac0e10afe33d418c88e311d6219c68c84d494a700144f68013002a005c4d783bf00ee01d418783f50eaa27e408682fd068600cc5298625129226dc0fd895f0fca38641fb83f9080a25ac50e839f10723b94416494981c225246924a53800a27b41df875513f2043417e8343006e00cc2d989f501c235e418c867711c623ac5f38d19067204b420281c9143a20e437847558bc238944fa87550c4a038417e800513da0d0c00b80150026265c18c88550fae20fc41c89af143a10143f18c04932f005c00a8013074e0efc4d7883f10191d5600289ed0026005400b8067135e0efc2f082fd0686038418c88e713721f5c41c9059143907763b587fe80cf178461b4005802e0054009803514a628740029089142a322c4cb81dd135e0f4c420880d0c4a019c0ec8d6d0eaa257c4ca844f138217846b0444f8b0234943458d8080cf00140098015002e07744d79089142a21045298a1d0fae280442080150026005c03389c10bca39f2033c3d31082203431280150026005c01a8c8b132e113c34182fd002e00540098347021a35ec4db80c512be1fa42c385bf129e255c6ef833912aa019a0eec0150026005c0029089142a294c50e81dd136e368c00a8013002e00d464589971d5238942fa8995068e28042ed89f90d0604342f889f105fa18947ef8031002e0054009803506ea098c01282311aae372a754c5ed19c539fe0978d55067539f66738fde9bb308dc2568e7e83bb077450280150026005c37d899a9af71a0c6c64d57867632e65f3896e83bb00540098017211228540ee89dd19723ffc4f847558bf61d5265cc5fd0eaa405a0eec0150026005c01a800521122854645899714a628742178cb912ee0774631c76b1421077617e834701c2084418d88e317ce119c47389b911d6346463a87e313ae273c0138c6315462f4c3fa8235078e18e4320885f10f222e45e781dd1cfa345265cc0e1068e1f8c17e89d7139e00c400b8015004e004c01a837504c608c4012876b17a60f1c1e28c630636083465c87f5137223dc7b0859c9973275c4e780270c7219045008877108a3ee43f085e10bee27e44f8810d090e35ea631c017002a004c47188e717ce26e419d87f5020a043431c862f138228044af85e11a4d2f4e54187f68e7f25dc3a58a050e7e421a54dc415067206bc40c4a7b817e056a42ec9f10e9e2842360c3c51e99119e20a810906710dce8318a00818b00dc019906080e319f43f4881900cf183c004c3f702aa0e7a002ca5313d2019c004807113ba287400b80150026267c4d79081132e0d2400280c5140232e40f180150026005c840899706921034182803300620ce4082814920ea0dcc7ef42bb89522f4a062c7eb081a275c4e780270fa6268c4d088fb18ea2f9c69c8e85102e34540624005802a004c00b9081132e0d2450e87eb081a0c140198031136e0aec500800506e632e419c8105029e17743e98c6313f10aee0098017002a26dc2f786c080e3005c00a8013133e26bc15d89b700e2280432f8da28577004c00a8017135e420400b80150026267c4cb8a1d01c20d543f5840d060a275c4e780271bea268c4d0885518ea2f9c18d8ec5102e345419c833703e206bc7448a7b179d01c650e87eb006e00cc00b8015002642044cb8df5134231d4762867d212900260098015002e019c4d789e914a628744209081132e119c500800900e20d1c15d89c110ba26dc495c5db1c4921763f58f3e80e3004c00a801700ce26bc420844e8013004c00a801700ce26bc8408997108200241a290928013004c00a801700ce26bc4208a53143a119c4ec895f1a0a27d4840899713d2002403880e1089f2a6c4ee4009802a004c00b8067135e42044208a53143a119c4f487db06ea002215dc9e9081a0c143418fd680e3210400a8013002e42044cb8305143a01c44ee8fe10afe0aec4788c8110aa16746898318857728741bb884121021fac2068305006200d419c8337020a08c484182bb089e097400442bb8afe210440686251d6a35c2038c841002a004c00b9081132e1fac206830500e20c641d3880d0c4a3efc182831907620c6c7928017002a004c2bf89c10bca27c415d88f1190216842428d5721250aee2c28583060a275c4e7802706720cdc0f88fb910b2217443b88b311b612140d385a1128623e41c982bb204901c642080150026005c4af87eb081a0c1447188eb17ce23e46478339066e043408389c10bca27c449d892b074e203431285a1090e01c4502492b8b061fac4e78027071a0e2c0fa82bb10b2217445988db034e01a41364467802a004c00b9081132e21044f4840d060a119c0ec8d610bc217ec49589f9132a257c08680e11ada0ce41d38c02925727a42068305002e005400985e10bf627e44ca868b1fad1d561bb875483b3005c00a8013136e17b4360406793d2294c0ec806713ca24ac83d8a149257294c03389e5143a41f43f5840d060a275c4e787d31346268467588fb18ea2f9c7548ec51a2a0ce419b8e89035e024c46d892a994f19043fa492b8fd60c142068f810066005c00a8013006a0ca41958369074e25dc1c5823304d9) (ReplayFast.packedGroup 6 0x27b403b8017002a004c1fb83f912d60e746d1883083bf178c019803103be04640a541398026005c00a85ef13823d3450e86a1000a27b479489af077e041c4ee85e305fa0d0c70e8cbb0fca257c693810502720ce44788dc11bbe33ac48689ad08723ee43ff8017002a004c3e180249f7300144f686250de22f1c41c8a1499770bf400289ed0686004c00a80171e5226bc1df810713ba17bc4e085e31c3a3d3450e86a11976041409c83391c32377c31289ad0de220e482d4cbb877e178c0198031002e0054009814b1976349c0e489f512be10ec3178f61921633ac68b4f4d800a27b40098015002e3ca44d783bf020e27742f789c10bc60bf41a189d7139e00cc01884050fc63cfc19c81050296072421d890d1212239c63a8319102e345454d80bd1e553cfe3f183bf13ae273c01388f11b8233ac42a890d138a3abc82c8317106a10ec40c88171a2a0a5c28e8181057206945f84f298026005c00a8f29107e422a794c013002e005408389dd0bde27042f187d721153c96464823e8bf30b6421545ef820e27742fc85fb0bde331c50e48a3800a27b403a8017002a004c1fb83f9105a20ac4b586a50d4e1a6c4514f1185a6029a778c27b08420e926c0c6250de117be00b80150026041c4ee85f90bf617bc4fa857f05fa0014187807700ea36044d783f51de21f8c7754ef1820e277400289ed0fc610141df857f05fa0d0c01980311a7e052c0e4843b1d8b222c4864e7d877e101417e8343138a27244738dc110d60c5c19b8e61849620d2205c7e30c5e1a2c20590589b0317e441f8107205520d61df84388bf3041c4ee8017002a004c4cf88350bf221726bdc2fd0686100c0888338841f275c4e78027041e40326b0c3bd1e2131ee4e78027066a07c463d424f85ba08c40188035049e41c23dec7d30f7a10ea348c691095616f26abcd61087926d60e4814a906b0c3c002810713ba16d40da837d002e0054009899f049217bc4fa857f0b6a041c4ee82fd000a27b41a189d7139e00cc018802700261f4c4d189a1135a21545f3886710d626d441a814b020a048c69f8969067616fc2e0819d074e151c18c8317110e036c0f888c91eb208fa41ac00513da005c00a80130392350441a896a9a830d0c1fc8d40906b041c4ee81df039200144f6834300ee01d400a80131aae0e9c21d83f7080a287441a8d7b02e60e946c0882f1b470b4c05387a30501360635280a705a620aa6bdc8350c9e1a6c404861b0dda20bc2a990849aaf041c4ee81df03920bf400289ed068600c401a8d57066e10f41188d6185ba09826abc00513da01d400983f7080a0e7c50e8173106a35b24dac00513da0d0c3e989ad10d626845f3810713ba0c3c03b8075006600c400b8015002626bc1fa83bf1a7e26d40a54d3f8b6a0bf400289ed0686005c00a8013020a048c0dd833903820fe465ec39f12d526d608389dd000a27b41a1807700ea005c00a80130392077c21d83f707f210144b58a1d073e0e740b9869b106220b416986e9050226d405345ef820e27742f78e24836b00cc0188013029e054c0da812298f70c0c42941078026005c00a8107211524ae39b802489ab0fd41cf41d985ce2842083c2fd000a27b41a18017002a004c0ec8a01020e26bc3aa84d5136d1d561df80e10c720c6447588e7191e26e42ce87c91a2d135600289ed09aa100c2008013002a005c08389af077e076450081d70686389449585f113f227c43aa897306e61b4c2b68a1094a71a048104755821a0bf44eb89cf004e239c6e089cb01ae0c5c19d830303e2214c8238bcf09563ba226ac00513da004c00a8017020e26bc1df81d91402075c17e83431f9210ec4db890d1256370460489f8820f0764500812505fa00144f6834313b201d400b801500f2004c26a89c1125627d44cb8107143a20cc7e481ad074e25ac406866d0d5620a44168423185204742ea41078026005c00a84d51382294c2f289f1132e0764500892b13ea038400289ed03ae0bf41a187551f92042408383a707760ef463d880d0c4a28442b68d3f0da531ee4f68017002a004c3ea8025209625dc1738c7b087a34644874a53800a27b41a181d91402004c00b801509aa270449589f5132e0bf43eb8fc9077a0eec4198a1d004a03840eb8755020a04240838a531a7e32f43664d3f85fa00144f6834313ae273c013897312de25e447b88e71b8231d4435831b066e34fc21e81f105c201ba529c9d7139e005c00a80270026189c7dd895f0ba2173c2ad86770d5a029c1588ef1179e1b446978d3e932f00144f68075002e005400983f707f210144b58a1d106620ac41686ab0d661ad4451cee5014e0b4c1d2475583b228040098017002a13544e0892b13ea038400289ed03ae0bf41a1807500f204b445188a110aa2f9c18c8339074e0ea41fb840512d628741cf8833101a20b430a866c89ab00144f681d91402075c17e834300ee01d400b8015002616d408684d5136e03144af85870cf230f42df8a1d12ae272c4198ddf12e60ce41fb83f9105a20ac4b5855f1dca1ae41d280a105021d64730880889ab043400289ed03ae0bf41a189d7004e03842bf812d11462284640885517ce219c6928319067225a47aa85c10c6e18ec0d8c3bb0361076617e800513da0d0c00b801500261d544fc810d14a620fc0ec80e1132e35e44a4831909aa))) (q (q (ReplayFast.packedGroup 6 0x179e11b8ca88aef15fc240c6390fce3ff470041df8c7238020cec00513da0d0c1d489a310aa35a41fc89a117ce3bf411889ad10d600c401a843905ba092c8384119820e277400289ed0686005c00a801310ea17a44cf87d3135a21ac08c89e907f20ea46a081c9177d046600b80150026041c4ee88750bd2267c00289ed027228040ef889f13ea0d0c3e989a31902179c4f880a1061e01dc03a803700f200d42bb81bd037e06cc0b6895f0cda189c2c0859b090e281408c8405143a20b40ce83f510061c720cec077002a0e741408fbd1099046600b80150026041c4ee88750bd2267c002813903be046444f89f513da0d0c5008f39061e00cc018814906fa092417e87d3134621546b089ad10d626ac4a289a117ce26a44548c810bce27c40ce85b50672120419b4577800a27b41a182fd020e277409c81df0232227c4fa8017002a004c43a85e9133e28043e989a310aa35844d6886b135625144d08be7135222a464085e713e206742da830f006600c42bb83f7038a108c0db8339066e28740a4885d06fa1fa4124895f0c3a189479c84818bde0eec240457783be028400289ed00ee00541d2839f05020e9c5e384050aee28725e3c005020e27744f6834305fa005c00a801310ea17a44cf87d3135a21ac4d08be7141a0ce40e485ee8aef041c4ee813903be005c00a801310ea028c03c85e70aee1ad441887a1004a2644265905c8bc701dc03a8017002a004c1d2839f05020fd43d08833004a178c4c84a0d800a27b41a18017002a004c21d8d41074e32f243ac005020e277409c81df023201d4018803302963ea42e745dd8bba16ba0efc10713ba005c00a801303be227c4db485d934231d400289ed080a04e450085b5020e0d0c74388171a2a387442e41df800a04e408389dd002e0054009899b03be17a437d904d0e0228141bc903b1321077e5068bc70f9200144f681df143a101409c8a0100ea07a42da810713ba0bf41a1830f006600c400b80150026267c79c8caf0fa6038c4d189a9134226ac4d68c8111522f9c4a2886b06720cdc2f781050776052c0a488750bce0df421b89f104921b343448480941b004c00b801503be28744cd800513da101409c807503d2041c4ee82fd068600cc0188d0b209a052c08283391bbe26b482d8017002a004c1bc86fb141a25da685c013002a005c00289ed03be28742028139140201d40f4810713ba0bf41a1830f13ae273c0198031004e17a44cf87d3134226b463a8be710d60ce4082814906fa355c40e86890d8e1a1c21d843d07760adc6854d57800a27b4202834305fa26845f38337046226b44358017002a004c4cd8139140216d401880351e4e38740e78d569e4f1e64772c7011411387600289ed068626845f382fd1d12268c42a84050272280408389d7139e009c7958bcf01b63eec1dd8318978f00144f681df143a101409c8a01020e277417e834313ae273c00b8015004e004c5e385e910ba267c3e989a1135a31d45f3886b1d0e206440b8d150d8e3a2421d8bcf1b470eec7dd4bc78026005400b800513da077c50e8405027201d40f4810713ba0bf41a180330062052c08283391bbe26b482d80050272041c4ee904d002e0054009837912ee266c37d8a0d8e02281439a899090bb16d44ee82fd13ae273c00b8015002617a44cf87d31e72268463a8be71d0e205c68a8f2a83bf041c4ee8013002e00540ef85e90bce21744cf41df820e2774002813900ea07a401b80330062052c2d7810503be27d24ecc39f132f20cc1fa41df8026005c00a81df0d56257c83786b3014e01d4772800513da265c4b58ef11419265e17e834307f21fb479345e38e6e267a0efc10713ba077c002813900ea07a44ec8997074e178c5e38a150bd220cc613882d185217325e3c00513da0ef41dd810713ba227c4fa82fd06860c3c0198031006a1f4443a87d305ba26845f38339066e04141188149124709841be489f8bba389243ac7d10b6a04e4500810713ba0bf400289ed06860c3c4eb80330062009c3e989a3135226844d589ad190221544548be7128a21ac19c8337087a04140e7814b0292179c1be89f104921204005858501b63ce42cf831b0c6e121c43d84b791820852240c9d7139e009c089889b113e3eec43c8875124615a47db84850902013c42984d90476151c25b499783be001409c807503d2005c00a8013177e265c8454bbf8272041c4ee82fd000a27b41a180330062005c00a8013177e0ce4082814b0bd2267c3e989ad10d617ba5dfc9ed002e00540098dc11bbe24344d6843920b627b400b8015002617a4826802506f23fe22f7c00513da0d0c21c810713ba0bf40198031002e00540098105029617a44cf87d313422f9c127833683bf001409c807503d216d4500810713ba0bf44f68343061e275c03b8017002a009c00989af07ea0efc2f181df0bd2179c2ee899f13e227d45e38639134626844d68f39190233ac42a8be710d6345c3ff83171ac20ce421d87c9052e073c2cd8113090a21e444d41df800a27b409c810713ba0bf41a180330062005c00a8013209a052c08281df177e267a0efc00513da0efc08389dd05fa0d0c00b801500260de44bb83391b8224347c68024827301dc03a830f000a3ca41fa8f4d143a004c00b80150bde2704350810713ba077c2f1813899771e9c83345e3800a) (ReplayFast.packedGroup 6 0x1d40918eb9038234fc4cb882c809f01dc03a81e9036e06cc4ec8fca806f004c00b8015033a25ac08c89f90272280408389dd000a27b41a1830f00ee01d40198031133e1f4c4d089ab135a2f9c4a2886b006e061c1fb804f136e1d443128069029607240f481b30d9a17bc1cf4069806e004c00b8015009e26dc3a8800513da267c08c89f906861f4c4d08be7135a21ac0c383f7061e01dc03a8eb91a7e0fd4402882c809f004c00b8015033a00144f681391402267c08c89f906861f4c4d08be7135a21ac01b8187009e219c4d1885519020bf44eb89cf004e15fc6b0815f06763d542e08069208e032c17580db1afa31ec24281b1062d057e08c89f90afe004c00b8015033a25ac00289ed027228044cf83430fa626845f389ad10d600dc0c383f7009e35ec4d5894510ce268c42a810713ba0bf44eb89cf00ea00cc0188027020a0cd40a5815f039207a40d98e350d9a0e7c5e783a704723eea0c3c139020e277417e800513da0d0c03a803300620ce408285770295013e08389dd05fa00144f68343006600c420082b712d210f408289b4806f04644fc81391402005c00a8013133e00144f683430fa626ac4a289a110ce2f9c08389dd05fa0c3c02789f5006e09241be84ab030e100411a8336830f00144f6834305fa04644fc813914021f4c4d18855060635844d08be71af626ac4a28c810026005c00a819d12d6275c4e78027179e22747dd88790466061c19b833b02be1b2a255c57f006600c43408e3520aa3d52181c3bb1f1100de00b80150026267c00289ed06861f4c4d08be705fa00dc2009073066d00de4f0800513da0d0c17e811913f204e45008017002a004c4cf87d31346215402789f51ac226845f38d7b135a21ac0ce896b00ee00c401a803706720cdc0878231014e0c0c0f88317074e098405b82f908420e72181c57f0fa6268443389d7139e009c44e86810b7a3d642578d51047d029e1dd8317051e10e201bc1190272013c2ff84d1000a27b41a189f91402005c00a8013133e1f4c4fa857f134226ac4a28867033a25ac1fb8069066a057c2de84a7006e029c4c8426f91020eec13740a78e6e284201bca01006e00c400b801500f2004c27485630d96189c4af83030d621abc65d80a7091f090c396430390621e9c2bd415f87ee1f4c4d4898500ee005c00a80130cee19e42dd895f02be28244188cbb0f521e840b682810749057e729872680d300144f6834305fa04644fc813914021f4c4d188551ac215fc4d08be71af626b443588671902275c4e7802706763d542e08679208e1a04687888702be248403482eb1afa118c5ea84b485d7275c01386c71f760eec11cc295062d032e4eb80270632368c6b8406981b6032a027c00513da04644fc81391402005c00a8013133e0d0c3e989a117ce35ec433810713ba0bf44eb89cf0be627c410784010472013c005858b021e0cec2df85c10d0212b47928886809f16443e989ad10d626ac4a289a110ce26a445489a310aa275c4e7806910e2411c5e7804f0aca12ac52990490d9616f417587490a32162444b891b091d01a62c889d7139e224c1758a531c9201a2175c1d50862039c18c4069912616444eb8017002a009c009806901ce0c641df83bb135e21e4062856912be19e4368406980d20ef418c843f030a41941754239800a27b40098017002a083c200811913f204e4500899f06861f4c4d08be71af626ac4a28867020e277418789d7139e00cc018824906fa08e48238bcf0956294c82a85c284730c3c002824906fa004c00b8015033a25ac10783f70b2204644fc81391402267c4f683430fa626ac4a289a310aa041c4ee82fd00ee01d4019803111260c0c082823902920ef40f481b306320e7c71e85ef87ea19e4062895e8607004c00b8015041e0fdc08c89f9027228044cf800513da0d0c3e989a110ce2f9c17e89cf004e0cec181823310a6162c2df86770cf220b44af80c5109908e608c89f9027200144f683430fa6268c42a8013002e00540ce896b020e277417e8075006600c4082810f0292039c0f481b31c0a0c62107c1391402005c00a8013133e00144f683430472083a2bbc1c903d206dc254c1b3141908e61de81d50f79083e08c89f905fa00144f68343027228043e989a117ce0ce408783371af626ac4a2886713ae273c00b8015004e004c10783bf077626bc062895f0b0e19e47cb85bd10f221ec25584a9179e08e442b420f85fa00144f683430fa626845f38337135a21ac127419d820e277400289ed0686005c00a801307f20ea40ce89b7041e17d44cf87d3134226b45f3886b1dfa093e1278438841f004c00b8015033a38944db419d800a27b41fc811913f204e4500810713ba0bf40198031002e0054009857f033a083c4d786390fce38647628105136a3502107c19d041e364c50a420f800a0c3c03b807506fe0fb44f683a907f204644fc810713ba0d0c01980310fa61ef44d081c917ce34fc0a5419d8272280408c89f9000a0c3c03b807506fe0fb44f683a9020e277417e8343002e0054009819d125228542fe89f10aee23c46408ceb10aa35846b4831901b6077c4d78fa310660de440689770c4a35f4242847d041d15de08389dd023227e400289ed027228040ce8929142a17f44f883f906fe0bf41a18075002e00540098efd0aee26bc7d1837912ee)) (q (ReplayFast.packedGroup 6 0x7246944037935e0dcc3fc40318026005400b802713ca00c4182896b029226bc3e58033006a0ca419583a7004a00dc09c87f6806f00144f68037143a1014034802713ca26e44de8ced10d61f4c21c8a1505ce0dbc4f04075938a04346e0833c806f28440188013002a005c01389e5060a25ac0a489af023218943a889f50c72280401b862f12be061c1d3806900ea001434d815f133e1f4c4d6886b020e01e20afc83910b620b4378842303c901e600b869b00d200144f6807902be10ec50281c90dde1bec30d854d0a11061e01389e5006600d4195415f8026005400b802713ca0c144b58149135e1f2c63187f6829300cc01a813d87b20caa08cc0310f96009c4f28033006a04648018037940201a44dc89bd19da21ac3e98a15018a00da08cc013002e0054034802713ca00144f68033006a04644dc89bd19da21ac3e98a1506520cac1b78371074e057a08cc0310f96009c4f28033006a400a018c02713ca00144f68033002e0054009803500620fe44b5813d06560f644d78373030e052408c4187827a009c4f28013002e005400289ed006600d41958a01074e0ca403489b9137a33b443587d3142a0dbc1b8815f92ee26540ec8a2a82930e9c0ee8a10827b00c40098017002a041c01241398ed60466804899a820f005c00a8013018a032e651899e818b00144f68405143a20e44514031806201a601389e506821aea018c02713ca00144f68033002e0054009803500d237046ef890d135a1f4c0188a1480d3005c00a801300d2243467680c5133e009c4f28033002e005400980350652032c4ee836d0e7d032e0028db313d9031619b8339020a009c4f28033002e0054009803506520dbc1b88977132a08dc0868a091966270203bc62f0fca1fe2034c337004e279400289ed006600d419583a7049d013e2c0862f0b3900de01389e5000a27b40198017002a004c01a803186520cac1b783a712ee076421c4027800a27b401b8a1d080a01a40278027139221ac0c3402780d2041c4ee803100660bf408c89f9000a27b41a18037143a10140278339020a052c0e48d7b036a04e4500868313ae273c00b8015004e004c628881d0f921f8c3f48e89030e26bc4af890d121e031447389cb19da25144fa8929142a38d43668379179e25dc1818fba809f01a4027811913f204e45008037143a1a0c00289ed080a041c4ee82fd068601d40198031002e005400988f51b823cfc45d890d138a26bc62887e912be03144fa8f55020a01dc0a54069823227e409c8a01006e2874341800513da101408389dd05fa0d0c4eb89cf006600c40138069019624a450a85f50bfa27d44f8857f027a23c447a8dc11902215445d8945121a27140be8f550d223edc053881d020a044443c8149179e072429e413d85fa04e408389dd000a27b40348037143a013c202834300ea00cc0188339020a05240e481e9036604f44e4886b141904f6002813900ea01a4019810713ba00c417e811913f227b41a18037143a101419c8105029207a40d981c9021e0cdc6bd8a01019624a450a85f513ea15fc2fe89f1009e1a0c4eb89cf002e0054013801310d220744b58e89073e28341d3890d11ce272c18b86910b7a07c415d40cb809e00144f68037143a101409c810713ba0bf41a18075006600c44d089ad17ce21ac19c8105029201de0e484a903d101a608c89f90272280401b8a1d0d0600144f6840505fa0d0c00b8015002601a44cf87d3134231d45f3886718a2207419b87c902bd01a6083813d13b9013e00289ed006e2874202810713ba0bf41a180330062005c00a8013019602840e081b70292013c1188245066e0de46ef8e99133d013e06581b7020e277401880330382052c0a480a1000a27b409c811913f200dc50e840514021a0c17e834300ee005c00a801300d20bd41bc899f009e1f4c2f989a113ea31d45f388670afe207419b815f8b7a1c94772899a80d3032c0db810713ba00c401981c1029601a40a440cb800a04e408c8037020e277403a80330062004c0f481230856052c0a482cb05aa01a6065806913e1013e4f8800513da00dc50e8405023204e402740cb800a041c4ee830f006200d42fe892280d300144f68037143a101408c8139020e27742688cab13c20de4027c20f0bfd00de08c8139020e27741878005006600c400b8015002606744b58037009e032c034842302463fb2065c037020e27742fa8e2480d301a4002830f0272004c00b8015033a25ac01b804f020e2774019803102be052c065814882bf01a40508013002e00540ce896b023200141878eb9037620b42f18830819701dc03a87d5105620b406581bf09a901a603488f51176001418781390026005c00a819d12d600dc027811913f2041c4ee80330062048c0a581490bea17f43ea89f513e220ac416857f197619dc64d4069800a0c3c09c8013002e00540ce896b006e013c08389dd13da0d0c019803100d2052c0a485fd0faa0de44f8897702be06c4415882d073e0e742af81bf1e2106c617e81b082bf001418781390026005c00a819d12d600dc0278033020e277401880690292052c2fe837912ee27c42fa87d513da0bf41a1807700ea0fd40af81b187ee179c19b415f905620b42af900f019701dc03a801500f2028435881bf0cda0e944048759050101a601b8013023227e4187800500ee) (ReplayFast.packedGroup 6 0x26ba7fbc4eb09da14a42524fed96861d145d04fe1859609927efc1c118513f6e23d84ea9faf2d9c39a8ad69fab015413242d785ae21c27e8c755157121c654b88709f3f31dc3fa4d798f4a2e7a4ecc74715bd0c5618a89d880e7092403940b5902202d2028c30f00a1326e1a68c9a8f5b0bf46bc47ab952e062c040466f8f5602943d6466b8cd601f433749d9805627626dec97b1b7901ce408807285d700b41754f5980823d6205ac30f01693e063f38f808d8b1f9c362405190220142537c2ff14dd30c61a18c309af30d1c6bc4847815a211a7b1ca071f3d2e363f58b8c8eab0d643aa4f2f8fce3d8a1dbc7e7076d3b662348f2e9c8f1f9c76c4d518fd6391a38ac5551aa115a638a856893fb03444fe49878e02261a7e5ca970036006400e89909f7b2a5c00d8019003a26c2695ca971a5521c600d88709f7304b47d4c8ab12953e9e1e9880c9f4703541934f97877e376e1a18dda9f2b19f431586ca9f1332046be4f5386920c627a6cdc90c353cfe2e18c491a713cee00f80fc9d9726e476589ba9e731f8c6284f298fce0ed45e94f2781c20d1c18c4f25875e40d2788c3471b993b962028c2d18890db61b683289a8b088c6a24ed9876a1fda764ce1f019a30ba762c5f51d7116e62dc8d849d8320ec78c4eb986f21f72753c3710fb93a6601a90349d2307fc1144e898be616b26b1c3f91ac539761fc8c5e9ca7106c4154e49906e1fc2720c2fd067538e606a83a7064d38de3418d849c630bf47534e25804203f270ecdeb102d383631c8a229b6717d43ee4da385260a6421f4d578d0e40820c3c359030d239633e88e49aa311d42654d3f8c723192694c9cb138a3142685c3bf1b0532f62c3868b1a4532ee1e18cb38c861fe2655c641090a166a488c2e1122132a649f8ca3869a03841df82fd1806326a349c0e1063d042e08586930b7d328669e804e993f1f9c1d787f6993710146044c978a0a186a63ec2e7087d1b1e19480cd0d8d31ee0e686cc98c711dc2654c2588ee133a5fac29308712fbe0b783a2828b05140814beb877e0c625f2cfa70add24f649e856e979b00d421d4bc78d7a173a5dfc1d71bf92b1e23984a4955705bc3104a8b88e612822b4c4730ad129ae4ac8a5391e2302250ec5871e3605220a9c15102a603340914a1581f216b2508c4ed19be13ba506c3d9073916e63e685b893b333ac64087c90c72166c5ff80e313b21ffa4c6c329064a065c4c64a09864a0f5e1ea83d701012636156808090c321844c64a058fea1fe43b783b910ed28061b7837100ad27e62ed85aa93eb14cc0cd80808b1f16342c749f187b6202a2b2c5e307d620320bfcf950d961b342b2817f17e127b635a89e9883e20b24f2c83713c31ea420e882a93bb385462a81c30239031640b8d15018a0ae45e749d9852e0bac28d815693af03cc07d817293a33fdc30e49cf81c6265c1e58d70932b29ac00d801d003226524dac2fd1b4926a617e8343066d267e2b586370605265e0ea863b0d99258e0cb80fc924b246c19b8339046e04345604923959a2bec57f8aed11122baa48dcb691cba2c32488c2e517e122de23188b6800b001470648d9800a236246fc0051ea51dde00287769193001454548a9800a3a42451c0051249227e0028962913b00147204881800a3f6a128c00504a121d60028c7c90e30014764485d800a2aaa3dec0051e750276002809c8eb30014760409b800a026a022c0050089027e002809e808f00140234751800a3b62024c00500911cfe0028e388e4b001471b46c7800a38c235dc005193d1a4600289d08bff001464b45ef800a2fd22f3c0051849020600280808bc700145f242b7800a2fba109c0e103ae0adc10981331fa221c402945778336063c1d045698a6212822a3c7e90d16205229ec5270a1113562f980fc8957148c28344a9854a0be2241c18d02e1079e0ca81e687cb063c0b9437d83320dce193832b06de08a2184c199064d0aee00282ba86071a0c36542f5877e1ffa175c48909062b1a160c5c10a8e16fa03cc5bf00f204b215dc84307c90ade10683010635093e086812c84732f3461a42358f4220aa109c3bb04260c7a107c4ad03ef161c33c85bc83b3132c2ea41b58e5e00920d2c587034906c616e8438834b1a2c2df419d83ae04b20c3c6390eaa1f34428415f8bda20e43ed41498fd21a2c40c41398b0e19e42df411990761f62083c6391af9032e3d186af106103160d181a5103101a616582f8806f10e43fb803599d6242a019c7e70fed005e1608016806307dc0f88316802f0ad421c4005800a284200ac3090b0a2562009c8c911bd001600b801500260014065402788fa2faa002c03100d2009c4f2800513da00cc00b8015002600d4194832b06de0dc43ea83a712ee265401282e7006e0fdc1fc8405018a25ac50e8a010292075c4d7882d087e0dcc33b8910806f005c00a8013004e2794019803506520dbc4bb8031006e413c4e04037800a27b400b80150026009c4f28033006a0ca41b78977004a0b9c1b8899506560e9c034810d006e288419c4037800a27b400b80150026009c4f28033006a0ca41b78977004a0b9c19583a700d21f2c182896b029226bc21c890b19d600dc3fb8a090ed6328201bc0170026005401389e5006600d4194836f12ee0cac1d380310f960c143a0896b133205242fb803680f3)))) (q (q (q (ReplayFast.packedGroup 6 0x18e459451638f1e261c4c8516197aa0cda8afc1b5131142e61eb90b8a2bb07040dd83a4a2b70b542154c47974a18bc5bc46919086311c34851598df217442e7855b18c5267600d899ca2af14a429786f68b73253c47885b8a2ab27446e48620a06716c406a9032a2a735f42cd858116c5454608d85d4a29f045c2ea514d89861cb28a5c3f109d1452670a8c550d6a1acc3bb41e183c20e3285bc5d9216d451e2d78a5f01f9451636e86d70b5514563528514a287081c7465141835a2b0289fc627204144163d39104a27b03845e9513b803a266a89cc3bf087544de490887aa26b233c2ce499d803200744ce48c1918221ea899c4c5098e0064024513183260792897c01d0032006c4e0511b875e317c88d890a8547099413182a305f144b63828703008944ae6758e62a2531c045b55127897e174a892c57f1b49249e2998841124e11740ca808105420e72493c533054e02042bb82c705ed23161ba845908b60bcc0ca80808c2318bc30843e187c20f7c04048358c3a186c0b384ff0101092e1df801708720c5c053824b047e231410a4293877e1f8c48689b9138a20d421d8eaf1a2e0a4c0628181124d36061df890d137210ec68b81c91b01448e21c832d062d44862ed85cca23f0f6c747435586aa0d3c559436795860d9c5974bfd8dee2ff4376511d9016202433388de9efb189c2438f7d210d228e42088a2a23733ac52b511985ce0a2a10bc2170649445e3d28b6aa22b1ea44155113874606f40b9511187a20f3c040510f901e44361ee910b87b60202884c80d10120f744644bf585322fd2744c34b060e08cc82f4c6d938623ec6a84a578c0a295c6364a9781da3a223a5cb9b0e962b9a4faca9713e9280654b8a00931b2a5c4c64a09952e282215dca970575001654b800491bf2a5c46f48c9952e2322454ca971151228e54b88a2913f2a5c44f489d952e2272440ca9711013f3e54b8fce9a0b2a5c6824875952e21d242eca9710b91ef654b87bc80372a5c00d4019952e006200eca9700391cfe54b873e8e4b2a5c3924c4b952e312a35dca970d751a4654b869099b32a5c66c45ff952e17fa2f7ca970bdd179e54b85e680af2a5c02b4059952e0162614ca971851020654b80808bc72a5c2f142b7952e0ada481c29912050f961d1839d037a0f92883c5830b0a2f52882c4c10e59440e54b88710032007400d80490e59440654b86570ca6020246cc0f911b143fe154822ca1fb2a5c46f880b21f70aac1955039952e007481c4dff952e1abc3588dfea1f319dc41650f78a6214cc2d850f5976a101459845cb8b963b5a879c237170d43c620283388de31bc437a852b0af10f5e54b83d691b32a5c7c5832911b20aa4877c19b07e543b678190eb806a327a874ca9709d213942fe8056a07f2a5c00e903ea1cf088c19450e58ab2188c638861b21c7063c83250e18b9e437e066811ca1bb10841ce82d310613a4e0e28e92a1b72a5c32e8661010143663298620a1af1f2c3e48c3d8d0630f286ad0d317761f945c150d38fc61fa45c050d197661f8c5da50cf8eb60e8a866c747159d432e3978b12a1932a5c00d8019003a25aa863d0c70ecd224e449889aa18f1c24168827ea18b2c643f68b7ca1872a5c32c865b11be22a22b2ca970aca2022128ca9710820942860c73915fd262e0e1898aa17f155423a8506a17b1ea4418506583764192859c1c5216542ee3178a22a173059c1d150b7897e173285ac72f15f142ce0de861c918b231445f50b187820b9421c4a7b8c22182c0d58a7aa15f107c20e893ea15b046c04d4be5937223dc6be47758382034a244c6390d0636842bf87e3138a270c4e388f7139633ac4a28d7d1ae216f451187f9060612240c184b30eea2f9212dca9704b6015a750c3791d4142ae4e18eb0a1531034182833ea14f15fc4a34115822a026a852c7471599428e3f18de8a1431e74575509f8fc6288c5f98c44a13b1cbc57d509b8e8a2bba84cc5e50e29425e48a8bf3193d425608d816b01a541b62f085cc845f25644e1881e83fb07f4836822e83f307e41365093993e33fe5f98b8c8a8b31d44898819102a182c162854519fd423e3d28afca1170c1457550898a4a1422843c6790d9535661a18d58a10b2ca45988b2b16462c94841c6390ed642062bf907f9ffa1fd283ecb1920f72c4c3978b14a0ef2c4c1088ace92472bb457583af124541d60e08424a0e7188c30d818f02e141c603d8674a0df2c643b58b12a0cf0384794506581a205c27efca97105a3f7c414506395da2abc5758e5d869a397282ec7330e5e2d1a82dcaff15f6415639c8aee8eef2a5c00c8776a09f1cd4826c72f15c5412e63b8b530c5e2dd2824c2dd04bd411e13c839c8a9b1484311861b031e14ac33a45218a9a14842bd503b87e2188c30d818f0a5e19d2815c1c91cc940860eb88cf10a106760708359033907ae0f481eb032201540a74c17832e0fd2137c34305fa15fc4da87cf12b236d425984b111da253c1fc840108063d544438093021e305c42b88db041a09bc18b4db58afe36943e784b30962377c6da4fa1946e0cb47d050178d66403e3d18828a01b1e94415500985b21eba801c34305fa043407081d718123554096407985fa15fc08680e1068e302447888f51902346445d859d0c4a01e2601cc0318113ffe3d28bac9ff32a5c00d801d0032) (ReplayFast.packedGroup 6 0x4c0c4e289cb26254c6e6a48ab6a46f48dc589510b95e2084456a4493901e124c8855313a6262d1298cc3d707394c5e6228b2aa62b2c945918d8715654c4e5ac8b9f16d64c462bf8d2286a70d3c1a98ad0a61f2bfc5b68b5b25ee3634562530da60e2bf2985c9c319d646ac5d6530996b24c1e5b587ad15854c163a88758a607477c40a530198ea2ebc97fd1df25e6205a97ec3db101d32fe65f8b9ca5f72e9c574874116994be62028b2c9f7304347dc52f7a58e2d6a63ecba9165e31f457052f584fa0e92979c405165d4bc663a92ef988a2cba976c16d0d3a187a761c0a51d854bae92485aca5d3027404f809b22bd31e663c8bbaa5cf29cc92452e5a1164b7c83e52e39b8626a2970cd5915a14b7e05a8aff15f62b3455782370f1e0d442068dc51d614b7675892db938a370478b52d9a49245546e480a323214b5e5978b9f11122b8263ccb1f174e31e45da52d5a30a2d62969cb9315be2cb451b8afaa5874b0c59852d195ba31745954dd99bb22bfa967cdcb16894b361fc8b2ca5971cd456a52c9a4e22d5a941d28316e148169028b34a58f2ecc31c8b8aa4e349c45d252c586560c941b880fea0d720e483552c398ca26e4960cdc11c5933fe67f8c64a57f3afc3fc52bd98ca2fcc48a52bb8f1e245295ccebf0ff2480c58f8aeb20b22c1a716c2371c594ade3fc920315d6345c58352b5a4064a3457552b38fd62e347f58814a5632c5c5d68b89165e2b847b48ac2a55f2c241ff8b20a55b156c26552ab8d2e186a954cb19016a2bfa953c0d100894a968ba9268a5472c74588863916154a8658a83ff1659492e63a924b175d35366a68b60a53f49ac40a4feb9fd62cc294ed24d0d5a187294dc5030d32186a94cc61d0c421abc6e441a9871606a40ae529796d2361456052959dde2daa949cac522da352a948cb2d18fa2b7a688c3911a220e32928c7e724a14a3e58692831c014a361df8b06a5172c34592928987f2246a943c3af11120092942c97b15194a0e5b28639169d4a068ee8b88a4ff0fe459851a3a3462b7293ec23d24f7043c7ac52798e1249de0668044a4eb0fe459152739e122c5a938c639170d49be7e18b54a4db3ac4589526ba4d21e3c7848b18a4d33c2458a515f80323f2c00d915e84ff1d9c052827e9ea73d4c57f4cf396e22d7c5818cf315911ece05087b2a4cf1ffc3fc87e720dd499658c8e0115fd498e3b58e46a4c320c492a861aa4bf087c192525d8d2e173292dc72f166149661788458a4af391c57b4fc39f862d6a92ac5591b91494e2028b06a4a30ed41c8524f8ba203343a8524d82d64932924c61b24921882926c7090135422e17e908aa4972dac5c4923f1a7149260df9190a48f103458e524596260ffc595524394e61284297861aa4832c741ff8b34a47f2c5c1ff8b2ea47b1ac48fb523b803205c291cc64b198148de1fc8b2aa46b418c57b52339b962c82918c36b064d48be34c8560a45b0b4416582aea4571084357801ca45310ac8fac1c523e948063849200a44f1aac2e652259a1a4462911c92316054886010850523d9487e42086ba97bf2ba45828bdf1595487659c8b531b962d6a90dcb9116c22c1459b9021159548663288080a42f1aa400d52159c022bf2909c19903360caa216c0a3085948464d18ceb175a483e57e8e01162d483616c8828888b111422386f4a4172c2c5b080b515e1482641b86baa40f1a0c8515205875247e2901c3b5075e2bb2900c0d3013547fe5898c65165547f61f08326a3f72e243418b6aa3f32c7459a8ba51766222457351f7803a46ce00d91b2a3df467c8f751f5814606f46e48622885b029421651f39c5e1fe28f6d1ed0c4547c64d191ef99d61fd45d651ed831e06f40b851eb87ae0caa8f4cae3166239f457f51e7a2e62ed28f2c49523c745540b7899aa38330348e0861a849700642ab8aaa806300c412551e181da16b28efcb9f0f1e2ea28eec7f923b718e45ac51d9a38e2eba8ebc5d50b9a17a44fe5091888e42428eac52308e2127a8e9cb150f1e2c628e8c2fd15f9246e48d8ad6a39f0f8419549db8002276a8e6c741159d472e8c18b0d1b0a2ac28e4c2ff07520e328e3cafd016a2c5a8e2c79d163d470e0528424a3833724238809ea0ef41dc57551bf96323ca457f51bda32216b28ddc46f099146e671791aaa36f006401251b5803a46ce00c899aa3632ebc3f58b16a323033c8c851af9db62eb28d6c7db088a1bda8d5cdbb0fed46a603e807f07e5469e59583bf15f137665d08ae3168e2b146ec8b6ca34b171c26451a385ce2caa8d0c4210846006a8cfcdbb175946663978ba8a2d745ac8cc519d9d7e1fac58e519b9032205c8b8878f22e946668c08bbaa32f07140de861ea32b1e7483e51938e5e2c628c8c18b02e10e0e17f8382a31f2b7c58a8b2d1e2a2bea080c14f02a20644080518d970e2c545968afb012a2b028c5cb1916622bfc5c581ad158946265ad857f16d943ce8798adaa30f1e7458b51858afe2daa8b7d16f16e5460e586857f1615459e8b38b54a3031f8c5d6517f8c72166a8bece511585085e1b78216a2f70dbc192517997362e9439a8ae6a2ef2eec5b88683171d45a68b48b66a2eb2e1c3418b68a2e732145ce5171976a2db43418b8aa2df2e445a68b61174e18e46d6516d974212b45a3516b8fc62eba8b4c6831709459e31c8b84a2cb)) (q (ReplayFast.packedGroup 6 0x36821dcc3b928f651f21dcc42f28f6280c5cb8b55170a459c8b48b670f1e15fc78490a319e227144e387710772272c4a28d851b7951ee40893d127a61cbc5078a9d171645c4a3d52c1966e4b044dc8c64a5834b0457454839a1a38b2a40c5db28e94f1e6a5810d06a24f1c4ab547f9176223aa3ed167165645a467f49d5895a2752a3dc4891e1151d6a3a85cea8f3008408e5477881a2c2aa3ac5cd0e2a438aa39cb390e822b52a38c6551139439641490e510594f863bf93e0a80b512ca0250e5a1ca4022871c61b21c6188aa37c3f903590bae07182eaa8db0c14840546b993e3d1c4dc50818c7242020f0c3050fce0ebc64f83f903c151a60828e189b9b2c8c5768dcd1565519e1fc8b16a8cb15642845463974251865988e2d15c5517e5cf8b2f1c5a2b82a2ec07d0a11516e5b58c09158551665c481d71585515e722880ea7330aa40c6808098df4e642d542b3887210ec159819f18dd51561fc8fbca8a72cc41d48afea8a32c5ca27cba9289b38bc96b544b814602843d75449855a0caa8e1c0a32385511e41e89e8a49b4934311544599d65112872c55d21c95116a0e920e9ba703446e986230a4a1872a21d0710c3951069478af282a306dc0e08150a87f47fca1ec7f50ff241bc3b583af166150eea0e87f4828f006400d8147131147f61b491fca8732e845c98b1525921dac3f387f49e1b46247865437883a107c7fc54358a66186aa19cb5f16e23494581543188464dac04d542f965a2c54a0bc3af282d50b62928622a8572c2c9a08efca277006c89d531b96ae4d0498d5429927e0ed4864538d8fce4e32a13c61d0b6206f48c853cf8b164f3aa12c01b003a2622a11c2fd20654d8630a9360a8430084284541fa0e24d6aa0ed1db1759503e59a8b8f16e2503c5645411a8222daaa0dcb15161a2c248c18d229ad748ec00e8d6aa83314042845417860a0e32a0ac9a319d62eb4a09d1af23b647caa08cb2f17122b0ca07c1d7049d5036384809c8067480c019540b8c3a46442d85409986a48d270dc16f1c362fba9b9c07b26e5501e5a593792759501620f86b1105d500e5b89283164a319458654018846468400e8019136d4ffe08b80449b7b36f47aa42eb81b60baa0edc1a103b54ff632a880d10120f6446f85310a4e49242d853fb8bc6196c9fcc2b710194fde2bf93eaa7eb16b42d593f3813245529f8c27717dd4fbe32c910d10154fb62f7880105e61162101c2cf0406091a9f5c7eb27ce3d5a9f4c16f013d4f9e3f58f22a7cb17cc2d553e3880e05629f0c65910114f7e15482a504b94f7627f910ca7b7178c407475d82ce1d7485c53d981aa43f29ebc57b09cd430e8618564a7ab1cbc5c5464780da259432352bb97662cd495d8b1ca7a71cbc5ad53d18e5e2db29e7c23b109d28562f98a14a79b09ec5f74f13838a3c4a9e5c2d1073d4f2617f8948a78f377c19e53c584e20e72997d32f23652a3e00e8a8ea787444420b845ca7830f6c9dfc27707454ef658882ff15ed4eee59d8683167d4ee65758b8d15d94ede2568ee8a76b18f43b98a22a7670f5492f53b1813e1422446c1ab11194ebe58a8c6516594eb65848c651641269e4db8639134d1dd69b58775003142e685c8080a757087c15753a985fa222a6b7c16f26d633dc1d289418d5a09ec00c456f80da21e44a08bcf0ade35ba9d3cb8d258227121c7c8f11c5907e61c781f907194e968808834a74702b4057843ca07f006481f53a191be203a9cfc39f073a059c13b8080a73b13fc29a4cb3878e32ca9b3c5eb26cd3a4614e8e90836706cc9cdc18903c94e662d885f301314e5e07985b0a72b1a7430e53938c86190443b4bc98be62f229c8d37f220210d29b9c0fb26e54e3e68781a6a71b0ed417f838aa7170ed458b5389876a33c29c3cb17076a2bf29c2c4051669320e9c190d10fc62e946418b34a707206440a90f50f1e4be29c0d1df102d4dfe880861ca6f34de45a5537d8a122aaa9bdc16707e94de659c8639167d092e1258c0c85b70e9416d937782da006a9bac8cd044a17ba219c433102d4dce88085b0a6b705bc9ad8c0ca6e31bf44cd536f844244029b6c61d0c36059c27e8080a6d705bc606829f073e188c88092190336149433a5369a20213562d884d50b5540e600c9038a433193490c41d9803a1ddc0ec53678c9616aa9b2c01f02de3034079935b0ca64d8e11291eaa6c30a7c88045018a020072838c07f20e14d7e37e86ff13354d769a885d4a6b7188c29283d726b30e7c1d1935785a20a029aac2a907e94d4e6b88b6aa6a31bf437f8044a69f0dac51f534d803a05b4311534b881a32529a4cb530ada2ce26ecd1711bb14d1e8ef8baea68b0f5c9625301975a45ac99f930113654d0e675933ea68308dc56a533f975e2bf482c8b2ea67b087c1945319a3d60a7498c45d3809201142e94fa59f4a2d4a99dd11107414ce65a28b89173e36b45ac533796122c445858dad162921d64208874a66b2c245698b431c5a2c82999c6af0d62445400e4c1d87b630720b8c1712322120c03d8372a50346bc94051b999d646e45d653318abe1ec2997c6990d3a0072996cb4b15ce1d345cd532b8e5e2e52994ca2323b7476c5c4532796b62db43d68ac4a64b0f341b59323873a0b1c22c5321972a2d1498fc74d15c14c764358bad165e2e245618afd1c5e48fc7285313975e) (ReplayFast.packedGroup 6 0xefc93389b911ee061c55887e705fe3f42920cb0b16aa2d4c5918af116b64b2c3f38bdd06f226f493a94f7156d44f69208dcf28ea17a489e93ad962a2d5c5c38b2d15f65434560513da482373ca3a85e92a5e4eb45c28b11177a2e2c59493bd15ee2af4901876b06b244f29d6d3ad16262cac57c950d157d4eb631c952b13721ccc9d6552b8c7223dc82d8fe9030e2b1439c8ab4a48349045c28b5329fb2ef45c58b29277a2d9457b857f1ffa2f72920d241162a2e845ab8b93165a2bec5b487e705fe1d54a688ac11cae2d0a920d2410f961f9c5858b13160e2bac39987551612395c55854ad8e722d02920d52f248251f417f92c1a16a2bfa920c639256e26e4445857f16ce2bcca458e571fa13da62f281d9037a0704a568622997f4b54445427f84fe4a9465f950729f932fe95295371ed22c745af8bbb166a49049608cbf2a562c0a960c36f22f13da6952953728fa3da465f837929ce1cbca724f6986820dbc1b892c11ed109fea9b827f2a73212c3ec5537970a54d69ea8b86a54b0dac1ba919484ff09fc5d28b93287226cc63a92a4aa6742045b452a597424a943ee85e52a631d145a152a5a54a2e9a13fc27f29432e6ca3dc72f17650ee65dd8b7122ee4fda13fc27f28fa0ee4001947b15962d845da8b9d160a03843b582ff068e3ca2a3dd47d2a5e18e4783878f149e1cbc5f994a09e0f422c57f8ac524ca0ed41a380e115050ee6a3e8ebf07722d845da8b9d16e62c143b582ff21010ee6a3d8e572a5e18e4a3e8f0727a21cbc3418aff158a49947ae8f35137109fe13f83b9163a2d7c5dd8b7122ee52c48ce857f296b3d2440a427f8fba1794a5a94c10fba179483894ab04fe149433a83e106113c1e31c94af16ce2afc8b48f0714ed0ee6a3e83b9290954be9e98b54aa0f0d045d28ba725924a849d795071d7e33ac2f483712a5b422c602552b835a0de45645529a98218742f289fd0b9d4b0631c92c10c72549c63289b9137a37044358f031c5a2ab2a93cb2b0e6a2b42a92c88b0525548e14995219b823562a8fc35901c234ce6998292aa3b0c144ac88f11935546e1a18c04a9fb4b24a7e55198afe545e5c69399a7ce270a8d4d515064e0ca48d49398a4973d245c64e978c3a055474b4f39a3e6492c4d94e979d7e18e45b08b2324ea0c1479c83af1d2d5456067818b01fd544e2f48eb8a987530c5ce55118e662d2a60ac7cd182a0c9aa87cf590b795426a848bbb166e2b2c582950d85fe1d52a84d19d2a1a0bfc7e89508aa1b2bcc58194ff15d9542e69e81869fd32c847f48ab2aa132dc48bb8b35202a2b227e8d2b71372222c2bf8fd11649541e58a8ba5174e2e1c59692a115824ebc01a8c5eaa0b2cdc64a8acb035a2c127b4cb5f16c249d456a8ab7164650ac6868f68aa070d3462f54db890e536aa80cb5f16c22d3c59194ff8d0633faa7ecb15174a2e9c8ba8cff165953ee3a08adc99e32d7c5858cf116c153e65868b4f16ca2c940d68ab8a9ef21ac04a54f595f62be43998aeea92f525c5d047579066309c40487570c3d463e8c7832d865a4b4a7e2cae316322e845cb8aff16623f14a3054f395fa16740708ac2a14b429457c518ba3162d6aa78c02128ca188aa77c18d0c3953b644093e111bd53ae6b6864f0bfe307c30d514196ae2bec5c39141165953a61d48c2ca9cf2d6c87a918a885b118421681b71a5553965958b1315f22e745aa8b85157e0ffc0d654e3960a2d345b08b3717222b2c24394e18ada03840eb88a6a9bf3dac62c54dd8f3a2c52a6dceb50b3550d641f864f1ada202446f852728690f8e43a884106d60f8c3f885ef05560c92a6ccb130e6a2b3aa6bcb8529ab1cd456d53a7973a45a49d354d385ce448aa5ecb9315f652f456f54d196ae2e9496490a6944328844d454cf9c5a2acaa66d08b15d64b7c58246f1908a17ec0f183770de2028c0a9548fa91e2eb2a65c5b71115532610682b2847308e4970d2d1172d48169028b1c8473488c845907d04721dac01989b91b821cd49704fc1963246245718aff16621f9c17f8fc0a98f00644c454c58e662c2211ccb1915c64bdc57f8b3104220d5c11c4be596321f9c5f254c38e662d32a5fd4bf28f9530630e861b0e2a475aa5fd2e5173a2ba458294bd868a292a65fd4bb28fa52dc65f54bba5522ed2a4bd497172d52e625f84bb0a12438aa5bc72f016a2be2a5ad05d172952ce16a8246a9632ecc3c78bbaa95f2e5c3c78b9c8f67028c3d9427f8e12438c2ea8c630aba09faa56c7150ba950cea198ac8a95714cc3c554a9975251345d654a78136027c04e8d6aa7bf02cc10293dea67b4e5c079933d22015296416882923864022a51c36b154d4b469688b12a7af012404f93d6a94349b45ce549f8c9617b42d553c7846e4f1aa4ecadb18ba2ca2961d487161546de58c8ae325ee4b0c41d882d10521c1c20f841d0f46006c8db544da89a2c5aa4dc3712059526609080d2a92f1ccc5a35495890e2d32a49cebf29231cbc1c7548f907620b441487a3286d52366e0945ea84b0064a12546b8ed651aaa45c73316752f965a392f7090e2f94a1e5485a90a2e72a44c57f1e8d0e3e5718f0d071e2cc2a43cb5b15aa317459154858fce2ed45b08b73172251b63b5946ca8fb432c58c547ba8f62d045cb8b55170a459c8b48dad16cd51ee40893d127a61cbc9638b4722e2))) (q (q (ReplayFast.packedGroup 6 0x1beca22549196621ce45905055a0aa2bfaa22cb6b15fa2cbca0e8b891e5a0fe4a22548b91fa399e7338b38a88b0bfc3f392b70a6e3864a6589b89fbb0de43ec48fd83f223f4527c6fb162d23f60fc88fd149e3f7475f884b0fb20dbc63c92e5081a466c4e18ceb0df647ca79cc6391d7e3ce27eed42f088a2c2a527c8fd1d7e3f743ce884b1d664f4ca22908b149e18e4a844fdd9d7e2c449518b0d163e4ae43418fdd13653a5e5a98b4f2a02189474b5455a77a293e90189ff14922a345948af7149e2e42a22cabd15662ae4565863929fd4f4e5a98b4f16462d845788ab707fe31647b58d3891fb23f49e9942f86e2395a9e9c1f90df61534a52929d0faa28042ae48fd91fa2c1c5758b1116162c6484587551562395c1bc92e18e762b3a783c1590da523f60fc92391e0e1f742a6855d140223f41bc92e0a5cb4bdc31c949ca5c31beca2288f128bd157627684ef19be157495ed1c310613c1e0fc92391e0e17f43ea88fd253b46a4184c3090c394a6e051944b10624a060de89809ea326e44de88e710d648d456182e3165d23f690188fd07ee20c447f8f512502032c3d29454a503422c94094451372242c47b88e7246a507469282e316493d461fc8ab291ff1beca2548fd91fa422c90187e7071a05547a848fd8fce23f447d88ff1b82242c4de9235256e4a3c31c92459652356c55e4f51a1161f9c30e8625256e26e44de886b246a3d44a7c5239a90e11148b3c3791cad111693a8b23156e0d342224f0783f2317e37d94a49303187431185250f9f1bf4284444596a62d3c5918ab718be08e66868d5a83f340ec11c844519ca08e4222888d20fa1f9c3e78a0317262e5c5488b5516560ebc5ce94af248a4af484b89150c4a190c3208dbb0ee2270c64b929b10fe23ec94e81470c3a236c158815503f122362f085cf20da20e47ef47cf888a08e42da86c30c0a1f3c5d08b2d0ed6327c4d98c7511f2260441c8ba725422e8454a8a510fce320ca17840f1a2a22323e7c445047217842e781050f9e20e49e9872f176a283c52c8a9d166249fc7838ac51fda3a9c57f4fed860a0d0ca914f07953a296450793c715fe31fc6c0c73515c51f3e22289810471111611c8d810f9e2e4c589844516821ce45cb4445972e21142fb84450fc22e741b58375296d1f3e83e87cf047236047838fec9e8321142fd8f409e0f21142fb84450fc22e9c1b5837506ee4b923e7d05d0fce08e46c088450bee1f841a0836b06ea0ddc845844525c253343e794bf11da291c5714445908a17dc3f0837706ea015c8358cd9288e1074848844509d615cc00e92389b0308e4937916717262d9c2bf8d810bf62afc5958b13060a48dc1a68f069b0315fc5c98b130fce08e46c08839173a52bc9228f49102d36065cb8b9304721f841a08b2b16261f9c9688305246e0de41b78abf15f230246e08d80a2cf41f48b38fed22ce4172a3dc37918cd459e11c916728f62e84596876b193e26f443585f71e4a3ae456f547ba2ce08e42fb947b10723ae4a49547ba2ce08e42fb87e106f20dc43978fc4a2cf1f9c8b38ba1165a2da4560876b27930ebc3fb89b91b82356a9e3c3af05fe547a6adc305069a356a970c72f2311459e9e882390bee1f9c93787d71072459c63f9490a48317dc3ee51678afe1f9c845888b137200cc3b58bb516622b146518afea0632b3c3a68b089e0f17dc2fd8b41157e12b48188c089a0312b49e34a4f87fe547a13fc343068e2aca048cf8101220e3211cd03b04fe08e441d882d07ee49041a0836b06ea0ddc83e92cb149e4b248b3863929a9293e83e908b1e0e293c4dc88e71b8252f477e8237159a2ab41da8d00a5972d545788b5b14962b52920c27f023208e28fcd4832231464e59a8b8f163a0ea4a378ac906f247e211cc239207724b45cd4be580a60eac770492da8f62e9211cc23917ca0dbc1b8903b125a4b8281dcb1524822e1a496c23917ca0dbc4968b111faf52745c5492d84722f941b78fd714020d048c9903b0a9a3f4ca62863906e21f9ca1e89bd10d624b43a293c9156924b659883af1259464e7eb863923263f5c3f3943d13723704a44928a9faf4b0c5ab4be58fba2f945c98b971fae17f4a564fd7a2ce47fc4de886b170a2cac5898fc39cba2afa5f2d5350fba3f5c2f485fd1f8618e45f28b1517422da45a187e7214d2f96a45872f17c93f5e7eb8b1524832cb4a1c8ac1210b26f44358e5c9faf3f5c8c943098c4641c429290ef061219d27ebcfd70c721f9ca1e89bd10d642146e7924125961d149e4ce5d16414b2e72e8b30a4832b1489ec745156942161828fd70c721f9ca1e89bd10d626e444590850afe419e72e8ab89faf2c2c5918b5b156e1f9c1d7876b0fee26f44358fc1964649d4a814239a27a3f5c9208fc10472419c55f8b1316562e14a868af8a0cf3f5c920834125962c445c593bd15ee2af43b59066847344f47eb85e906f2173c0828238a59718e49658aff15d6418c01a8a4ea597422c31c92cb275b2c1c3aa8ab0a5971cbc7834fd786822c545d08b9315f64eb4525837915bd3f069208fc129fa2e127e0d241068218e47e08b9716262d9c57c920305fe252455f837925a13f0692092cb06f23f04845907d0ed61f9c8408fd6a59718e41a092cb160e2bb45928ab324064f22965d2cb15fe2bac579876b0fce422c84052cb8c72) (ReplayFast.packedGroup 6 0x10b60fc842d0c9e50d46b68809055a53aca7783ec885b07e4216889c9fcb2b2c58281ad166d10b62a691b103f2189432d85ef085a487c44094ed11920aa438e86fd0fae33442f285fd187910b62a6842d0ae23f748c3442d83f217bc32c86250a9a10b46b98fe5249a2c5a96ecb2b274e2b72926cb59268e2dac2bf8baf1d62271447b93d90b3910b6312854d03f249348ec85ef10ea0a9c15586590bfe0dd49f6842d04bd49362a691b129ce539461e87d723db1794a718b1723be1534a73934b1d622724435872f231930f6845875727a64d2c63c857f12b224ec4e189432336167456580e116091d5e5888b0d23062c1c58f8c3d156115360fc8833184e20b416c854d04a210940de875724421d7c92650e59582397e3978abe98f353e4579494996a62d3c5918af1156e1aee04a8d0d1c6115360fc88330fb220b461394a520121aec2208559101a369c8f643099cbe2d3a0fcc1f9061215342f0888d19ca1f742e78341020a25241b786fb18f2477c96e8b151ea34b8458c4949861215342f085cf020a07e4672888d0df6422c5d78b1723be2cbc7588afd2a4227122a6c309129215341b583751ea23da6a6e94bb0f3a4b827a8c83b1ed21f5a2a6c949061207e47a88a0121ca1f542e785cd0a9a51d48718fd3097e1bec6e44f0398ca00d478150e59ea20c243eb85e51ed225241b7929d2a0d3da641490e5105a405c3d28f689ea3252418493ad23263d443ea9474a3272d7c8c98b029ea3513c18481f90fae17a437d8f50a89f0c240fc86fb21c93d467a88b58a75b0c240fc85e52573173c2e684bf1f831bec678cdd326a1252695c8b9f061207e46788fc112914e2622882669f831f742f48dcf00b23f0494ed29d263b1d0439c8ae2a53b2d1c39d8ad29f831bfc111826704c60bc41234cf1aa72252418487dd0bd21f6441d929c92934ae45d6894902324ae46788b891f822c5a95cc6fb03f13f0631c8baf15fa477c9c44cf1929204641848dcf16162d5c5788b6116b60ed43c794c10c4a33c27a8cf511622515455e4f519ea218e495c931d13793d4659b8b0517762c7c5c8950d159525264a483090fba17a47a88b1d171e2cd4581946f15913d4618481f912921f742f48dcf2982422c31286fb1ea22bf49d68b109ea3422c3f392031ea24ada66ccb2905c62af24a4cb5f16161f9c18487dd0bd22adc5a98dcf29823f04312890b19d64ada184c30912923364a14c84519a933664a4830906d6046466c8ba516be2dc45d98bbb22ee52c42bf919d102a38244e28b4b13962d7c2bf8d851cae2b22972c73b15cd33660fc8f4f19b207e41848949067e0dac08c92bb242a4b9458892a30d064f3e72b9336a5cb33641848949067e15fc1b581191d7e4b945c3939b860a3c6c43452e583f20c244a4836b02320cfc66c921525760494217878f1d6227144e189c711ee272c675894525ca395c98dc739167d0cfe1b5811916c20cfc5a74d5d8b163572972c3b70c721a0c6528f2f1b794aee2bf8ebf25762c545888b1915621a0c3c78e5b10294aee2bf92bb170e45d494b8c4910d14aee75f92150f1e4b9290ac6fb17510cfe5858b5713e62a045a98b5b28ee21a43418305138a270c6e089cb19d63d9419f8cf38e72395c59c433f947a27cc55b8ee9021a361425893cf067d33660fc830912920dac08c8f6692930c240fc8cd91291191e67985190c8d336637d8cd89d433afc5ab8b6115e22d6ca3b8ab70f1e38c46e1881699b32c5c6018baf1e8221148458ce725bd300e422906b288e20a43eb8ce7083a17dc62549a781c20d1c60149498612252458e8ba516be2c0ca4783b9a9620ee24a4c1f912921bec4d34c5f8bfa3a824d3cb17175e477c75889c319d6507490a4949a1160c2441d882d10521f5c3ec8ce719b2107420f834106ee18044d387a31291269e1bb8057211646bc3d78afd0aa613a423d8b6b27160ddc1a089a719ea2b0a4d3cb5326362a4c8ee4949a8520074857912f003600644ca89a7129226da184c1f906124e6c58e8ba516e22cd495d8c5f177652c448a89c51b82356c7168ac915ce51162fd8c7ea5774e6c5b88309163a2c0c17f8b5f0afe2e940fc8c5f1776467478d92baa78f17ec81e539b83f2293c0fc828903f20c2462f86fb27354ebe2fb8c7ea7372d648c28ebf175e477c7a48914a66b0b8c5614fd7880a3f5a972c57f1e923ac294dc2091bb53f5e1a195249f7717ec75c4f478de64e6c30f4c5f9072317a74bc3ff278d0fee13f834d155d0c260fc83091d2e0fec5d988fd17490fee5d98b8f16e22cd458e83fb1a8b0fe40eb810d069a356c47a8dc11a3224340989119087a012c57382dd1a893ce637d8bac87f750bc56442e587520bfc2bf81d701c20d640d682e31a120ff41fd88e311d621544338945121638d421f8bcf05ca3eea74bc30916be2c0c5d28b8f166a464c3ee8bb3163a2dc41fc9003159217f447ec73916950c261848b1516ae4b245b4857f275e26e43f38f46861323f41848e9716162c449518b0d163e2c2458c86831b593a5ea22830910963a5c6b98fd69d2f07e41848e970df63ce28dbc0eb064d0c2647e9493288a07e48db83710df64a6c184944f2322088c1b651b791fa524447e948b288a180463f92e5289e31944dc91b71b821ce499a544591fa5114a49cb090e722c62a22c8fd03f2)) (q (ReplayFast.packedGroup 6 0x1fbc1878cd90afe4a0c7e88b6499b30c3c90187e705fe24ec24088e319b14fb6154871c97332e645d553d781c618ec2ce53ad8f1e4faa900c73917612e6637d8b98a3370efca8f4a05876e28128b0c7eb2a39446e408919a99d30dfc88d41fd83fa08b250ec7e91439269e17e89a6900f201c73848438e0e4802308c5810c211a46421869119d217fa7f6c3390222043c8b0451792f6145a109c359042515be4bd856e8d9302b436445458fd215120bfc97b02fd3df62028fec940b1f9c502475d8eba02023bac16f0ee903162bf8f7c815f02bc0624fc986b23f22510c343144147ce02193d69db73b6c8f941fd939a07f29d3c5ed186d32fe3f58cbe98df1954637532393ea4fb28afc4172645249e00e915e900f201c49350fd80fe43f24e7c63b139d01ce1878072828f00740a35325882e4c9298cc07f26314b662d492d88c231f9430850878c4e421a794c2ff1e51356617e8d58a6971a9ca2353478e3e4d1a928c2ff24a148869108c9687071f9c1c1522b838a48aa8d2c37f26950fee21783fa911b1a5c446519d8caa16aa8a0c55b23493e8e408919c895711c425549f5855a27d2240c2ff090134be05680af087d15360c68d9d0a9924f6071863b1a111b260e786c92a1d1e6e34281cf0d99101e203879b103915360c68baa84df02fc688425b9ffa4ada0fcc44516bd06360fc826f04a2063449e825b21861bec8a094750bd21f54a6086250bde20149fb94930a9a2c2c5838ab116123e8c589454d83f215341378251031a096c37d893d21864504a3a87d5298217bc40293f7292618949d685e926964e9c6975493970e497ca6b53a7a9821894a3a87d50bd24e9c5968b4317262b047d1c4870ada075c7d153a78f1e3ac44e389c9128a21ac3978b2b274e2afa697cb5716a62c8c55b93490f1e075c3698d2f12294fde0fc826f031a24f412d86fb2282525a9ecd05d17413e8e7d188a6a28317942e787dd21c6280429083f109dd096e0fc826f031a24f42a6825104b651d437d85e929ca4fdc9ec9141291f1d1458452afa55e2cfc5908aef035a2ad28a0c1f904de09440c6854d127a096ca3a85e927ee4f6437d94e526961cbc8a05435967e2c845778c5915694fde2a681f904de063449e825b04a251d42f48fcd96c22c7ca828b9084b7063412885e50b9e1f743eb90e30a421bec1f88fd302760dec4fe825b04b218742f7880510021d94157418d84a220fc32794351ada202471985e3031a064c3eb861f0de617dc2818578927b07e41378251275a24f437d8fcd27ee07e413793ad127a1bec12892451f9b2c645d087eb1f994fde5a191c58e8a2e4a49ed1c5285e07e413786fb09a24eb42a68251127a439458a8b11161a460c5838ab10f1e1a0c72d8caca1cb1fac9a58e3523362d5c5b49175138a15fc4e592969c6b1e3c75889c51b82513c65b878f21c924f65c58b19141e29645d08b5b23122db45988ac522e22e5c3f581d7171a27144e388f71396222c4a28f210b7a0c2c18686d11c6a12c4429893ca38b09bc37d854d238a459c8ca51c5a75a15340fc826f04a247128f6c7eb05fe47b45948b250d064fda8e2d08b0eae1fac9a593d3238a466a9eccc3d16314eb62a6826f174e2ed45f2c6fb0e5e2e72216cb9d166e075c5548a1b163e32546ad834d021a23c447a8dc1190234644868f21026205f421d911917c909be2a681f9085a20fc9ec826f000647561bc8371230d3f365c58b1923122db45988b4707fe275265fc3ff122a3f348e4426f973e4f6465f942f275a07e49ec8cbf06e209bc8ea82232539475630d91d50e3a1dfc4c64cf386e233ca9d6d3d9275a32fe58b854d197e2eba678cdc121162c8c5788cf10e7235646a08b39020a40aa84cc5cf21321752a45c22322f53a6e4018e9b11bd522657b8aaf021a02a2a37d18916da2b148b88d84a7b309bca9493d8a8ab11e438553d983f210b42a6884123624f648ef8b171d6227146e0944f1d622714a448b6aa89f2d3c5918d5b156d4f665b98b1f15962cdc6a683051dd6356a24fc5270f0d09be0fc842d0a9a17bc402826f093e0dc400193d9044a0c929eccb17175e477c8d88eb1138a2d649d6948916d14eb61b88ba91cae491639794ac893f09bc21681f9100220142f78659107e4914112871d0dfa45ec192832b093e015c3ea95150c4614846e4855509d94916137842d03f2189441f88410a9a491458b8baf23be4d2c5d48b9f17122cbc75889c910d6271c4a28ac3274f075c88c86d30ada1cbc56e8b410bca31fa922c625107e21045d78b1723be4e9c5ac8b6b21cb3ac44e289cb1b8249142bf86831b0a43929d3cb8b16622b148b88bbf122947b61ff8915238b2c6c63c4c3d96620ffc8c54a3196e6286c5328aa915962c1459b8b9105ca2ed2137c1f90bde10b44008659107e21042a68c3d04de28c48c34cf196462bc41a1942a94630de4110871d0dfa395c24f426fa30e0de400191b1175e32fc4f38a75162a2c2c5188b1316222c345838aeb0d0609ba65fd1df211646c47588cbf138930f62a6842d03f220042f78625107e21048d891ed187a33c41108b17238a477c758924da91a2712678c71d0dfa33442f285cf0b9a12fc67851ed83f21964312842d107e21042a691b1187a47b42e785cd297251d28f6c54d236207e4216883f108230f4a7291ed29cd) (q (ReplayFast.packedGroup 6 0x1cec57388fd171e2dc45d98c7f0bfa2b246a2903a84b7096c1c78b6525062cec5b694031bc2372a1c7c7e70afe0c1449d8da5136612b4a03425b8fce096c1c792231a7e31765928c5d15ad34fea178d3e84b7096c5798b65164a500c63f89bd0bfa21ac833425b8fce15fc12d8c7f0bfa34fe2bf87e7060a3a8449d8abd156626cc69f425b84b62bda78ecf491e113a8618290129af31f9c64f91650fe9096e31c908b04b533ce0c6867719fe2c8c5788d7916c22e344e28b5b1b8233cca274d799af22d7c41990c316b135e65ad8eab088a521c2fe8c7e99ff02441f38091178132c6327883f0ef220225fdc3750fc11b7e7048b448a9b312498843b98dc6054a048c54d07721a6c33b809116ae2da458a8ba70afe4f9c4e186df17f635e45d24bfb96ae2da458a83b51e821eb456046df971a2cb2048c54d07721a6c33b809123061b7a5efd3a913891b7e58f8bdf0c9e20fc4048b1f061e2c643c786df23621de48654bdf9f460c3c58c86f78f1e1b7e40a89c50af3422c44540918a9a0ee434d86990cee0bfc048864f107e2024406857904a217fc8d8852d16b21b7c2fb86f708961f822bcc83f0c9e202440682ad074e0bfc1878e3307da064c0cb8bfb18be15e437b85fb19622f7c3f58b4d25123ffa658c2ff16e62c945b68ab90f1e0b8c658881a98bf20fc54f4bfb96462d845ad87eb07fe1e3c40f89c5139237044358f3115aa3aac62f944e8dbf2dac2bf888f1176190e9888b448b0715fc44789591176270c9888bfa81230bfc2a683b90d3619dc18780910b06190c5b88bbb0afe1fac4ac89c32962491c40f4643861e1a7434c869b0cee02442c187e7108a19dc7a0864306ea1f8436f85f700b22f7c89782f108be34ac1324bdf85fe15fc6d284ad22da4eb45a646438fce0ed417f830f016a35345e88bde8b072d7c5a78f411d41024617f86c30c0a024478e8a8516e627dc5208b2516e21fac67f83ff075219043218b8d138a270c473888b19d623ec2c285830b2a3e041c5831d10f607cc42b4fff966e0b8c5654f1d8afe0bfc18794470fce24ec4d98033187a2ebc5da876b143d2fee5908b8d1699145e59582e3157d024617f8b23150227cc5b08b5f07521fac67f83ff21262e3428e89c319d623ec048445d9b5638c21dcc54d0cee0ee45288b8716ae281c5b48b150afe0bfc22e8bfb174e1fac9f3888b111e25c44e189b9191e4f5c6bc92710a2e2e926bcc251173d2fee35786b11f96117441d8be5883a35e4415445d96d22d5c2bf8b150cee2cb422e9517174d11765b48b57170e2e8422e87578df62e7a22eca95162a281c5288b2d05ca2b042bf8481174a20cc18783f91fba463a1dcc54d0cee0c3c3ab845d07722c345b98b6d0fd61e3c40a89c319d651045b8921f196d0ee633b8f1d07722f941bb8bfb1ea32c6495193ce97cb2ac45f28bfb84a22c5a5f2d2a31b190ee678e857f08ba19dc18782ff07722f9412891b1111625644e2894f262219dc3ce930303722d325f2c677061e1e740dc8bfa87730bfc2bf83b904a246c44ac894f268e4fac51843b98afe0ee45f28b8b275a2e4278ec45d061e2d6c39c8b39241606e478e825116b13c761878ea116bd117635886af08ba432441d841d10561e9458b445d8d5e1ac47a88c2108b9324e547841d10561e945c44c2186ee0462241c41d2019117641d86b10d5e19dc6108c931dbe117478e912e88bb21d4128921f1076107441582cd08ba17fc4fa85270c42369c2414f1d9a262652610c2ff107630845b28b71250644bc55c83b5083a03847008f5d105626e40e482cd11ce3c7422f4c21907630847fc94371ffe20aa610c57f05fe1f9c4ac894f17ca30827a8c83b13ce107441587a516b133c6498894e97f70bfc5fd8bbb224a2d2a66ccd2515952f962bf84809463361456549e780320074a3a47578a9a19dc66c8a31161a460c58c8b070eae2f9458f878f14ea279c17e8405068632b44e28dc1139635ec19b83390b7a08f411d927a97cb2c744198c0b1fba4734584475799b22c745f282fd0ead2f96585867715622c344198d12946315346788677061e3d443ce8a3103722f948c9cb3b0e722db25f2c57f187a2ed45f28bae837317f402a8ef90d7e070c0dc8e64987b4e649594a31861e28c461e878f23d93d462a68cd923263d42983c72f1655464e8c9883318163f7494e5193861e2ecc8c98e5711f9445e00c801d003626627a8c54d19b21ac43578cf10cee3d44419911711020e9c88b86fb260d445e419830f264e31e489783f7222e20aa993c833264e2acc689c7ad1a263632993c3a9264e397c1d487ac9ea32e3c59a8a17154a2dc45d98a6105ca2b22678c677061e2c8c5ad8f5116c21fac1ff92b327a627144e4886b19e13d4666c8b5f10663d446058fdd28e551d600d89b6926f0d0c6ed8319041a24da892c4ad0fd64492a23cb3516e254645dd528faa222e6a944c8e310ce4c4291cc73515c13d4618792751291336666c8b0d16161fbc9518b110cee2c1c58c9337202a2ac472b83791ea133663f7867724723364a238b6d25064a3c5b28b25137226ec6e089451b962cec72b834106f24a22a23c7e705fe1fbc2bf8481127625645c589b3129e4c44a038e5706f2527291cd2391ccd4fde296857a9fa305643684bfb8fce0bfc2bf848117f6369266cc7e705fe) (ReplayFast.packedGroup 6 0x2d1c083847d139615fc2de86810b8206bc47b8bff19f6260c5ea8726a48f36245575245953a2ed48b884b2a3db1ac48e6c4231059459647388a522de0efc8b28abd05fa0b8a8b7cac901c20d64a07516591ee061c56251259d3a0baa3e2c35903ae1b443e2843f087a0eec1de840927c5439656a835726820bf482f4cad8ad618f43658de105e922064198881080f4f8488642eb8d920bac9378407173a2e4c5959169295e43944e28caca1cb2d9c2bf8a91140643945c94d81922221ac21e4407880e1e6692d8b2c8c7718ec0e986cc880f101c2b7d3d116d1101e93782eb080e1e644ec8745170e2e9c3418b4322ce15bc56047998e5e101a2b7c10d09eb067427a8f54880f2e846c082eb24de2e2c8b889cf17422ed4892890d12e6271482e82eb22e22e845da840714b2283c5c584d121ea20743cc9167158a075c72884d3077615ba892ca9d141e15fc872cdc1139612ce2de84b309623fb617e840506863fb2175c2eb0fa206e4419901527f643945ca4fb983ae1e6c0ac80df1f7235c2872c2eb0fa206e4419901527f6432e8338ba8a15f400c68983f721f1423e1738ae0a0cf1cbc5cf5015a7de2022175c2eb0d934b0457d42eb85d61b2481d42eb8fa206e41758bad20273d247788ff908462eda175c7d103720bac5ca900d9e921ffe3ff8bb7284a3bc67a8816f1de12ede0b692f51ffd1ffe21091a108460074a6342eba4de1f440dc8bb714a22a545b48b87165a4b245d083bf0ed61ffc4dc88f711ce041c1758d70976f1cbc5db4fff81421ac47eb94309f4710842118fbc976f2db45c58b3123124b1c1df8bb713721ffc5d48f491f463ffc0a3827b115a3d427ffc0a10d6205b49b592f5004a3f5e282934c9f4710842118146976f0efc52c88f711ce041c5db859c9ea31c1ca064f498d5e032c28187a317c6188c83894ab07361d9a78ec42128011b26a9b884b23ce1f8c93786390d922e4c5959169295e379c82c46c98c721f8c3648b6922ea2cb45d0901529a22b045a18f1b9d662762364c72f0d924f425dbca9d05d70bac6ed49b5868637044e58d7b13520ce493e85bc8e431f8c17e8fd68d931f8c36489eb14f212262448a770d0615fc39089b48d931a0c31c857f0fc6345c4dc89b3137623dc4e58bb718ea25146528bff080e1b2c36486cc9e1b0bac18b445b85fa41fa0f1c18d0d3a1a641f1836b108a1a6c33b89271e1a2d5c5b48ba717262e945d0857f0ed649a44e289c3139633ac6c28e7915820e9c0f184610596116a786ce351b2e2f94a974ebd8bee1f8271acb9d0e5e2ed265bccb7149f293c83e4cb7982a32dc75e8e350ead3af641f94ec9c6b063433b8e35256627146e08ebd17ca3d3a75ecb5f289e51149614e35831a1a6c7b34cb7831a1a6c33b8cb716ae2da45f28ba6996f30540c6869b0cee54bc65b864f107e15948d88baf23be2dac2bf91a51e92207a65bccb71b2f4f445b34cb7831a1a6c65b8cff8fce1fac5dd4cb7aa5e15fc0c6869b0cee32da679d25b165532de6cb8acf166e2eeca358b9c982b063434d8b0515e619dc5788be58afe2b3e3f58f1c8def23c419d43e784461bfc16441b983720f9c37b42c984ce098c16482468def06e45e0425b83ae0d346ad8d55049d06e667f81b904b510b611b8351021a3af219fc6af0d6220ec857900d127d06e60c6867703722d5c5b48b1515f615fc1f18ba50fce0cfc5d38b151e9249a219fc6af0d6220ec5f28fca8373063433b842d06d60f8c66b81b9161a2c2c58e8f51163e4aeca3e41b987c6335c0c68677067e2dc45af8b8f17762ecca5892470afe1fac40a89d5138a2d2c4e58d85159206e4972433f867e4f442c1cf4f16cd0cfe66b818d0cee1bdc19f857f0fce160c567916f1769160e2bf87e70b062b3e90a878f2969160e2bf87e7285e160a37bc7e72a6e5214a97857f2735160e7508aca885b063433b8aeb15e62bc42bf8aff085a2c143f586f6885b063435786b1107642bc49f908f1055096e0c6867719fe096c5ab8b69162a2cb42bf842d174e1fac925442d96ae2e1c5968b15031a19dc5b48afb06162e9441990c3173d096e67f825b15d62c345839183031a19dc58c842d163e1e3c202881d138a272c6c2941b156206e4970442d96322c1c8c18b0d031a19dc2c18acf0e8e2c4c21692a3106653b2216c42d1621160e5838b1116322c348c1836f0fb220cc951842da66e3644a178ab084b733fc679825b031a19dc2168af316e62c945b687eb270627146e08e2d15ae38d465b442d885a33fc0c68cf304b619dc2c186fb23622ebc92693828b0710b467f818d19e6096c33b92dd0e5e365a216ccff031a33cc12d8c150cee38d46cb842d17221fac87283050372160a71ac36f031a3b0c11186ff048e097c2548324885b33fc0c68cf304b619dc6cb92450afe13440dc8e35085a2b2a6cbcbb50fd64e0c78689c2982b15fc33b8b0521161fac78d93b8909f0dc43ef425b831a19dc12d8833109e2bcc8618b6a909f213c8618d730ae230545974d3f871e2afa60ac57f17520e3c47ec73b1559213e2bf8aed15fe1cec566838f1fba2aba1c7cd851b56356a12dc18d0cee096a186cc8119d625646cb8c14861718e42bf87e718ca26e44dd88f71396222c4a28cfb020e35c47d688b7061a0c2c4cb86cd109e075c44880e484b7096c59a8b031766))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fc29f8cac891321047d3862507a6116423083f703921a0c6fe8cac867f324c01a87d103720944244883b083620b47a48ef1202647b480682b90cee0cfc607801d151e279c3bb8639003236846c68043222e26541bb85fd02011226649803504a254dc9378f4b23ce1f8c2448afb17262e8417e876b2a6512263f18f59172e2bfc54e8a0f09113d663f1878f0e5e29dc57c82fd16353d2e81d8c93806a324c1b581190df62d6401a921f0fa206e4649836b079a0c9c37d8bad22d603545c486391ae2250c63a8baf1ddf1a0c9814e378a061882649c6fb16b21f440dc80351c6e1bec41d9405083620b43578c93006a487c37d8e3710761f440dc841b105a19dc5d6863915fa2ea499c87111b1a2b0a71bc6fb16b200d490f86fb171245ac5d791df0d0620544e289c311ee33ac5d6863923ba2bf46b88311163500d601a8b6b006a365e5b486fb1b2d31f6597945918f901d65ca9067292d00d601a80751acb432c5ca4d09981a4db44cd4cad8d0625ea52dd4d7170d25ee8ef881c92cf05bc70d88b50c4524f62bf8966806b01d43e881b9006a24f4778897b201a3d246078fff00323f2c3978a5a981f3bc400d91a1176d2f561b782a292f720cc861493d80ea1f440dc80350e0e1c243ae953710964ba4937816f1ae615c48bc88610c7224f44bd8e1b073e3b0c749842a92f705bc1eb832109fe034c76b8622927b15fc1948a0901aa13fc6b88623128619dc63a8867190628c2430ce9104520aa45f7475d87b21d749f8911f013a21823aec5ef119a1dec3ae48b589fe0f5a437c78b2956308a430c09b085501d63e881b9006a0b0c37d86fd0dfe01d45ac935f10c24d7c37f8329064a035407583d526b619dc5d68f850afe18e46b8894310ce3bba03ac6fb00ea2d62430c3710f8601fc8388aab181a155c28440758dfe1f440dc803500ea1bec161935f171208943e881b902de4d6c9ac86770d620c8c069810502423d54a1789cb12e650747c1484980fa01ec3c447df8afe18e46c847c3a6b605bc76b93590642034a3cfc3d70102059c9ac433d861a270a03ac6fb0fa206e401a82c3175e2d64425833d1ae61e7c59484051cda01d23cfc57f067a45ac34192ef0a7f27144e59294867b212c1b887df175a2ea45d78b8916b21a0c31c933880eb11b45c890f3157a01d488d43159a1a0cf2161d4ed07b2220437d82c31002196c2f79375258a05bc5f78cfd04e20bae914871c85870f6446688c90efe1e040b390b919fa310c13c8c0f085500d601a8f4f05d500d617580350ead0ae677880cb176e3f2a0c3c301002100d61758f8505d60a243e881b905d6061c42491250f862044437803515fe0efc15c83150d021a1454e8a590f3d0ae615c82c50586288218ac2fd077e18e41a18d09102215fc43088e71b82272c6ed8d7b1f5a222c29f8971153a0c52430c81112e61e6c52c853f92f61b2c29f879f90c21e7a01ac70d1ef21e443c986390f1a0efc1a18bd511ee37044e58035016202b469780db916a1b4a01ac57f1f5a35ec08382fd077e18e41a18d0901b600ac49e8887123232b433b883107ee26a411d806f0ee242c401a82f4995b18e46d688b7091a146c6564bd593721ed417a486f97661e34581886f1592100439c8bd490df0434801907909e91f0e17587c3030d212644087c38df64d1a0c3c2eb030e0a22391cef101962edc7de418785d6061c7c245bb853e0a022cbcacd0e762bfa0c3c2eb030e3e1c39d921489670dec3ec4401a5ca2eca105c3bd02b1061e10590550416278c5169125030e26e44b9890d05d61f440dc84b311022bfc8b38b03155e18e40eb86d307f60b847dc87711f390b8620082e1087912ce1058187138a3594582420b85d6082c39c9214841744940c389b912e6243417587d10372082c5ea88810fa20bf41a185bb0b2e28945348ac515920efc31c82f5127a1e6c3e087c30ee21dbc365843910f21a042008bce8417061c4e291250966082c2ddc1d706b203842bf810d049e13d44508be710ce16ec2e044b3830e271425945bb8e4616ec72044b39aca3d62105cd651595061e89282eb0fa206e447b89cb030e082c56884998e762cc2105c20b0e722cc2105caed1642459c594857f1566349431c8b35110238dc59b4187939644942bf82eb0416061c2598af7160a1a0c0548d230b7a041457784a70e762b3424c9488896744942bf87d1037212cc23693a88967082c39d9125030e272c6e088f70afe33ec4248ae914da12ca424d12504161ce40c38f4b10dd12661bc80550bfa399442484ed03d61264051857a9e9715fc17e83431e963d668b38b4c90df449410587390e76061c2bf89cb1f5a0bf41a18f4b155221bc5654f4b93963704341905f0e4616f2259c6830965061e1059125030e29c45168af70e761ce45668aef22ce2abc437c1d713963704452857f07f604346c285c1058204c4342872300a60cf443784011105061e3e881b905d6220410588a5224a061c39d873915ce2d2c8b3916e830f082c17591251f0a23dc0c3873b0e723e1c23e8bd5a2ce3d2a23ec6fb1585082e57f820b224a272c6e088f70afe33ec922420ba24a0bac3e881b911022bfc23e8bb3171623dc67d8aff1306370447383bf0c722ffc54e8ae31af6376c11b820b135210047ac872688fb23dc8b2916717162a745d992c722da) (ReplayFast.packedGroup 6 0xb0e55f82c315f121be55b8b5f15e20efc61647558b9a173c64984bf1eb1196e2e685cf0e2a21ba31dc2fd23350b0e17e87548427084c161863b2186296c32d8b1f192a2e9c59b8bb515d247e4565465b8586430c31d8213031a19dc82789c5139237044358c5921325364397865aa1873d9c161863b0426063433b904f138a27246e0886b18b2426437d945f25c142e627684eb0a5215ea84ccb87165a4a8456f9119158118ee161863b1b632e9c6d88bb48c7700d42f482c3042618ec753919498b3518c58c465b965638b456e463b842618ec161942f0df6471a31dcfd30587084c0c68677006a196c2f28c7f2116544ca738fcd209e27144e488e710d641e431d82c329c918ee10980350cb6179463f95131f9a063433b8dcf068218ea161cc590e5e0b0a844c3391e2e494a31dd08b209e2714473863b20f32c445a98b29157a2bdc1d482e28c77413c4e4886b138e25144e294e70df618ec62cd47716462adc5788095161518ee5618b2f0c764a1445289db1b82422c0eb84d30da2159c58b840d18b210f451684671221413e9358f0924a62072752d4391749196e109818d0cee196c827900d0426063433b865b209e3a94801d4c3174d3a9680193d920f2417459692691d4a2d0a83cd05d1581400e5c994af172e400c55f504f80b21bec1f3904ea0ab2c8c1a68ab687cf0dbc1f3504fa09e2c445948b91157a2bdc78483ff29d1413e7fb8ead24e5404e9578b08a01b2e1c82e8b84a0072cac5a0926d1d4b075c2b68ea49fef2c7c64a8fe516c10b0e1618b2c9ddf2c8c29e8af090e321c4151498388f21882251cead26050b0e9508ac115f606b458a4213806a128c109916b1dde17a42f28baf00ea260c16186ff26be3e0c33b8c831f3b271c4a28b891f3a2d627e9d29d1f732e8456f875316853e765d48bad0c724b3a7c1c035283e5302161d1df1f060b0c5ac4f83965243cc57b8e6d080a0bf424442c3965e2eb457e82c32a162b0a4c1c4a3042600d477785e50bd23e0c33b8b2f175e320c4e3894513053e0e109884b006a128c77785e500ea1f641b794c120e230ac7c1801f26d64d5c5f74f83a9824d4484c862302ce0204299852f0e3a08649b84f5993fa3d2e31190890c393bbe10987c590961f5a161cafd077e4772109c4a30586369c3e282129d5b271c71ac9451b732cbc4c1cb8928b23cb436847c5806a179403a421389460b0c01a8db91ba619dc356811d0ba2129c6688baf049225ec4e289c7139223dc45288e7130625144358c7f24de477c3e28e3509a23ab4393872f007e2cc45c58a9d141e2bfc1098ac49d5b281c5288a95170e2cb4560821315f538d682e8b9e8f8b280c5268b2b170a2e5c57c87c5157d374e2e78c9313fa0474311861d014642226e6c4eb08e63fda6dcc4a30586196c668ccd11729351e1a1834b159933468278b9e8cb7544c01a453d8686351a161c4a3058614f45ac42c38dfe1bf416184a3006a17a42f2899b1b72196432d85ef19a244344648bef053a1c726dcc16f181a2aac35485c90a12034c03e8102995b088438e453d8586128c01a853d195a36e26e2c0e11cfd32b637e86ff0ea205bc65686a90d5a006408b915901a6373c60581411b8a2aac6e485211fa534b60cb81028a7b00d425186fd0dfe1d440b78cad0d521ab400c867705861f743eb834106f23714555853d1a5937162f7880504e22fba696c16f1556203c6e483a707ba1c74081820901a604146e28b05166e2e445658ddb1a5a06726e2c97b138a47444738dc121e237324bdd2f312f532b62e685cf1ba615543114c938b9a173c23a886f93fa188a251c03509461c2437d87070eba4ba46b7816f12ce33dc35680190bf209ec5f783d707aa13fc437876689471bec93786fb006a128c3f795370c721c1c38492e923ce324c70d8c2b1819324e0b78cf70cee1ab44bb8019074e4f324c8c5cd0e2a186a4bbc7ef0fc637ac6414941859a09922bec2ad07e9128e37d8035094645e43b9897702de15f467b83a31282386a4bbc7090e0e25dc4c887351311128e37d80352a2640ec2518773a7f64052251c0350e0e1c2425185e50ea205bc2be8bef1c360e7c13d86ad085515f6402910d09fe2aaa251c0350df61c24383805909461dcc3ea875102de33dc2be8c63192617442e68bef038609ec3bb47738e121c1c3b9816f19ee15f46498bef1c360e7c4e680b70d5a456c12e4c93900a4434401939c8ee7011c04e82a2806b00d43b9856f8ade2d9a462c4610832079a3b9c0351e9d12266e2881687c72a0c3fc433f9d5a3a4201ac035067e0dac08c833f006a0dac3e881b9079a0c9c06a8c9307c61224937953717262e845d38ba525921dac6b88d3d1c1912266498035067e0f8c937953706d61f440dc83cd064e0354187842f06fe122431c8d711286320447b8c7510ce25c44dc88c50e5e43443fa877322e226e431c87f90fea3d5494280651c26240a462cb9d295e29da244c035067e0f8c64994a0867f324c01a87d103720cfc24488c51076106c4168677173e04641bb932b261d303e2fe8b44918b106c41d83d31f4e196429fc8c5100d1226649833f0912467c5cf953724de3d2c8b586390fea26cc63a8eef1c69122619f8b89067e2d6401a87d1037221047d388750bde0a9c19f8c9323ce21047d3848906ea201c1fb83770d06)) (q (ReplayFast.packedGroup 6 0x18543278643124e3e744608977074e4592321c0350772193c0ee864d0c2a1a7434c86770e1a1bec5d786df1c360f5c8b280188773077433b83b910b62ebc2b7864312f5216e0ee8677077200d43f9926f1f3a230442d856f0afe320c4e289cb1b0a526c7b448c1974e2d3439c8bb490b749bc641856f0fc627142bf93a920b5190e4e289cb0c851fce41f87728c872d643218b9e8dbf2eb48b58c831f36216c4e289c90a3a2bf43f988e71b8221ac17e8b2f080a39f44d483431bb607c421d93a318ae2fd410a818111810ee601a840703ba19dc1dc86fb22d62d645d79303138a272c5d48b6b0afe1b7c94b485ba606270c6758ea4877300d420381dd0d3a19dc2fd86fb1d72016c5d78bad12f62cbc865885b06e20ee2865cafd1cfa2b82203c83f080e2032863c84519cd07760ee90c3973e411e5d48fd78e722d120eec1dd006a1bec7eb864d243244449f890158e12466a7efc7e308653f5e37d8c0d192e1c249744f2785fa3c9a7b4cac11e93397c5624ea59e922cba70dc0350c4a193432892192602084e112934483bb00d403a82131f3a07748b5919f175e3a948d587f5074e18943798f69181a187430d8167258a0804a2a46f3a5f243d4202930683bb3e74384919b02de4dac60683f70c4a386c4b383a703ba0354069810520061f8c3fc89b91366370463a905b0a7a3fac40b45c999e62cb2109c0350de6193437d85c9042610ac05288d126bd084e01a86fb04253e6e5d6916b1f073a9499f4f69a3be205c4e18ceb165e2eb47a4ceaf15f91bce37d86ff181a4dc22e4c03500ea05b43798f9d0b9236ec8b58baf1d4a288c312861c9d4b26cc63a92fe9b17477c19747cf82da4e522e4c6f30146028401a80750f9e362c2e4864d0ca24864384827725d22fbc3ba83d70205362e01a807519ee1f3c3798f9d014602842fd8d8b0c4a4864384827725d22fbc3ba80eb074e03540ee4d8b836e028c8cb8f9b0ddd077693781dd164a2cdc5908b3116561f8c85341dda4de07744dc88f720b6362c6b6c2fd06860f8a0eec7f90fc643440ee8b9c99ef1f3c0b6936b25ea026a3e7c0a101463f5a379c0350df605b405185c90c9a1f3c31145c982da1872109c3d100eb20fc3278d6d202a3e9c1ee910d0a5a307c37986ed25da17ec0f24035806a084c355818d00ea179491385cf097e12ec7ef883311021ddc2108ef126d6011437f811d2a263342224c7dd027613ba03ac03504261aac0c68ffb00e9076620d882c80eb112401a82130d5606342e481d91e9201d20ecc03504261aac0c685c9110211240ec8ef100e92206051847f08462edca2545c98d5620cc6138773105a47b48048c290ab2430a224c6ff0df600d410986ab031a2204a60907108920a049af8f8318562fba224c8810d56108477883d1a6d64d7a109c213006a11241e885c88893112403a83d10892063433b8213243e33da224c03507a2084c22485c99b9e0dac1ba8f688893084c12886fb006a0f440c686ad0d5249bc49392a51d4a11247e982f10e1254dc33b870725d23e7475f86390b924afc3fa83a70ed20c9c19280ef043e3b7c040845709fe0b648634f9da51e2e92224c03507a2063435485e908913a9637d821304a20f440c686770d9254dc93791951d7e18e42e48ea51c0251f22e4c9b3137631d44a2929f1ba9112638384cb0e12432a1e8c0350b921ab435483d10bca11241098f9d1b4e249c20b87d70fba11341bb90471c9d3e762f28dcf0dfe1c4472787d702de00646e9c44d22c9172601a83d10bca112410987110ea90f461e884490b9219dc67b414582de00640699165032e051267bd16b175e3e749814bf19416295454c8bf0918b280c5268a9117e117261e88035298241c4224821300ea1bfc37e804502de4dac31184170a4a0a048888bee808b012402285d4889300d410983d10892174c2e486ad0bca1c243888e4e8ba717942e685cf097e12ec38485d324ee35bc20b87748b931ab43548d6f082e0062224c3d10df6084c01a84490d521ab438491d088931bec1e8870919ed0f461e88213006a2104128921f100e3ed46d38419082e11242f28e4f242e374a224c213243e094403a43d1842600d41ba88c507a20f3472682171b9e01d49148cf687a300d410983751b9e112435486ad245201d43ee86ff0bd2172437e899b02de00648b280d307a2040a914c03504261ab435488c50e121bec8e8c927082e35bc8cdc70725d146565cd8bb319271d145a54449806a084c1ba8dcf192601d401a83751b9e53044628ce70fba1bfc2f48059232a105c224824704c9465601a86ff20e24dac8ca811d0baa44940245195814602840b6809b269a0a04292933a992700d410988c506ea373ca6090710e12465437d8059192533de01a8213224a4ba46b7816f0832105c67b81d8a32b00d41098375000523161ba884110ea0f4c7d38fb50bde4c8c17988c4900f21044038fa6a2df35a405391c929920e2a8b6cdc31d8d38b65888b291c5a2b6a2e5c709009205bc4b386ad0b960064069832122cb4f2c1d1515b8b9e045c9a8512588f211dc86150f3a8b21b327c1c6ff0dfa00d47c1804926b943c67ac8b2c916b22d43b34a5b8c72296a865c751022e1742727c751023a393a861d1d70c4542669a189c29fd33fa45954f5996421ccc5954c93845a0b2252dd50b20b1) (ReplayFast.packedGroup 6 0x5401a869b031a41ac2118421107220a416d805907ce086c36c42db86e230ca160c035002a1a6c0c6807520d63fec41c8829111a331c2fd82130437156410cc62302de33da109c42308420fdc49f8f1d1f463fe48978407132906ce1bc8fd482a31e648d340918aaa139200ac035002a1a5c2f0818d00ea02444228fb50cb6174c3aa4091806a005434b818d0bc2173c836809108ee054425f8c7f1f823344384896725d1054601a8697031a41b42f089910e2a193432892190c460f5c0b792c504360122048c035002a1a5c0c680750bc2173c836809124de1b240a884bf0976084c3378da70092081c102915d04320fdc08e95130365086616d839d074a0a949bd4213820a1c2497492771ade05bc08b877504fe0bf41fb916506720e9c478885503bb3c9c7b44151802a00d434b818d00ea02442f089910c4a05448b58bad20061bcc1604151806a005434b818d20da1c54311816f01221c2489292e881231a5c2f092b90d2e01d42f089910c4a1bec9804015806a1f440ee8015012232dc1dc8123908a0dac75e4015806a00544228a9f03b9005600a812302a20864668801502a208640ee803507a20bac424857507ae1e2410982a117dd15d601a81dd002a054410c82eb0c9a149c555935e85d71bfc9af942f248205bc3e183d5044a4594175450195c21cec5d44219806a1fcc37d850104320f5c3c5807b27e23872280c6fb0e121c1c974816f12ce1a6434e89270bf20b4445a916482a3048c00a803502a2411c1d383d907ae45e410c8b9522d646ac4d98c75175e362c3cc42198c9a13fc555901482a300540ee86fb02a1078e39d8ae082a300d4a17924126be007c0b7829f0f85048e00a8035275e077200ac1dd006a00541fb850103c6054409181b3107e193c4068809221a0e5c6114123806a077400a81e302a214041fb87f324de10048f3856f0fc615fc10c81231fc63fac5ed84b185fa3ff210ccca90f321dac54e8a59141e1c8457f41e38a0200541fb81dd006a1b0c30281e3043212c42ba91a70f320efc84e8afe8a0300541fb803507a2140420086430fc61bec9c089c51b823a9457e91851416295454c8721165d190e5d38bb5166e2c1457483bf05ce08dc510440188022e92280c03507a2077400a83f70d8618140a882190df645ac25882c10c4a1f3c215812105a21ba40b78bef1a5a034a258cb6116e62cdc5828acb080f0efc4d342c1a1324e0210ccb71142e2eec5528b3516062b242808e31077a0eec4788c810c8e50ca0a8c5f700aa0de40a8842b014a101a0d9cbaf233e477c8bc81238fc6205c4e18ceb1cf2469c3cc83bf0217429457f4015824600d40ee821903c649bc0d982b123ce15bc2bf864323023da4379810d270227144e188f71b82272c445801519f638c408582c10b823eb41838b9f14e22f3c25888528c87048c8f38219036609ec0918575074e0e722bac56f24de3da437989a70d9112e685a8afa843306cc05080a50246077401a821924de101c8bc91e70de61f8c2b7857f0aea19dc25c8e6a8aeb45e43798c8323d215d43b5872f17e62cb41df8afa8aeb2cac5018a4d15221c8457c44b9a6d63d42203c5f700aa4f1c1bc8a110dd6054a10cc123006a077441f87731d6633420d9c03503ba15d40f181230bee08643378407124e1a642b9936b09724ba4321839f073a06cc13a92190ddd190e8b5919f074e44c437786250c8635345dd845b1609190e8ef85010de62fd2280cb35080a230225cc57309721404917440783c6101a10cc03503ba15d40f18123043115d609181dd006a15d4937864322f2479c379856f0fc615fc10c8e6ba70227148f48bfd91160bf485242198432249c34c936b2029190e01a85f71d7115d641f80750ee6190a0f1c5f7107e193c40683dd221a15d45fe41238246078c05081210dd205bc0698d2d22c91ba637e86ff01391b8e456809c83c7077401a812307a21ba437181e299ef1bf437f809e8dd30f44203c5f70d3a05b49b5811f038e1f5c374939484331a7467b4123806a0f440ee81230432029437d935f004205bc8b2829f074a0fd403e92190a12416a10cc21918150f463278406843320fc10c83d10dc71a649b586fb26bd0f4600e801b127e26747e58ff9003240fc7de83430fc6009420282fd046e1e3c24442198d3a33dc1e84123806a17dc02a93c706f220fc10c80a102a61b8c9b58123020108661518247043239ac25482669cff265489791171f9624fc81f810d01c20d1c02682fd046e39fa630cc611f35416e1cc86209f373e6c5a05047873e0e740b3816f1d224b127cdd4fb17253a965ab8b2321ca2bc25f9c7e310322fcc73c4e1d85564d12654cb671656280c5268a9115f215fc3904c15a07e50943a6911697eb1f8c70e49e78142029416982d7074a0e74130816726a923065b88b5f1606269c56446d9a22e3f2c3a0903e83c73ef47fc912f13ce2674654899483bb00d43e881dd012232dc1dc86d903c641f236cc18d0cee1bec8d893128773305457541dd806a077434c869d0772211446086d90c9a48645fa8e1b924e3f2c37d904697eb0bbc9e148c1806a077434c869d0772211433b8fa710b6249c93793251f3a23043f1856f0afe3d047b48d85129e24c482d485b8df6430a36fc37524b1190e34e8699265d0ee601a81dd0d3a1a6433b83b90c4a))) (q (q (ReplayFast.packedGroup 6 0x109483a9427037a1694421422b8e12064c3588827084a0b4411582c10c2729cc2b4876685831c1c9cb809c8457440430985a50ece0aaca24421980660bd45754171832605c405180a50d5e20b4414947107ee30a42a985590c36188c3129101195208641cb839b233e1e0c11582af05820bee2fa903c85832cbc5d68afd077e0fec17a89b9137a239c43582c0855f0dbc9d9422ba8e21e0c17d82af040208ac385857100ae3f4c2f88eba995305c43578193294905c60b887af247a20a2649c3391a1a44e222fc425104e06f431184791e9505c622f817098c32e1455f8b1304b62d9a625cac1170e2da412d8b148ffb24344dc9235165e0efc3fe4c238b62492407e847928b92fde9698b1488bf192ca4f869b1e9905c6050845f105220ac695898307ee10841658bf71a0a31340c9817129512fde68281931b4e31345d68b17295201643ec83e704c20d0457e9203041230d442a890b165e45f45c4445f9306117a4f3c0052339260e2fa87d68dbf0efc18b445f989a028416c82d7059a0b4c22f8c33032620b43558c2300b205c46b982cd05b2279a0b8c6e900b2467c05086df06de0974100821f013a05c488089828dbf1aac58b8bad0326422c57e8bf70c4a2cbc1a181e11e52055406a86de9847309402b8c2b184530ce32a93fd101a00144b185b098474d7c990445f915a117a5fbd1af162e2eb457e92b713723704597834307f2516a36fd2990b61117e0c98d05105a19dc6d38c4d00b2117c3ec826107ce2c5c5d6834104122bf461a8e3511d5064e41d819313d21c0436f49e98d5e34d236fc83b0326278445a91f6832722d441d8193014a1abc41481190fae0dd42f88c4a8327064c5fb88b51d8220ec36f8018832722d441d81930d5e3fec4f4419398462fdc45a8ec1107644ec20e8193105a015c3558c251fa630ae2f890b898471bec80a4bf78c9617b434d906b2122057a4f4c8290ab241ca36fc19308bf1f5c2f88fd283270dd441d841d0dbe0bc4416845f03263b7a45ac83b0d6227a23d8c8b516d51d663ee86dd0fb115d60248047013a1cb438087b0828b005403a81450d62108c72a870502da108c5f74145828a01d400a883b08363fec88a9333046a1abc8d9424b8e02266a0a2c0750aea1abc3558677028a0054375802102de00648b287a908423bc488a88ad10660b3c125872d094e1324a178b5902de048434cc0d301aa2daca0e893c87a30dbc1e8467588424452328c703013915d60a286eb002a01d41f8801f02de303400c86230f4e140c27c8c270ce90fc621090bc8427468c21c414580ea005438088390d3641ac69a8421042501d600a80750e0a1c040a2816d038a2fba125c88d18564df209dc6f9098617946e685d10fba04ec02b414587e2005438087050e0601d40a286a90ca201242e3913302de1f5c6e987dc828b05141f880150e021c1438180750d7e3b0c3ac855b0abe05bc125872d0b7609141ba8ce72032110c8388574828b01d434c83f1108a1a5c00a87010e0a1c0c7a086510fb21f5c66a8121028a01223c4cdc10a791ca660f8aaa87e3005437c870100ea0fc4394855b0d7e130c1dc4729802a1c04382870300ea1944052809f02de1b8e21585ba87e3005438087050e0601d434b869907e21324328c6511a561e2439646518ca2440c396809d059e22b2328d33105a61b8a1f8c01500ea1b6c32886990df21c0438287030bee1f5c3ee883f07e21ca4024910302de2aac8b28c530a1213bc500888c87e313b4272804307e22aaa5fac7ad15792fbe05085ba91a31f8c6f5881490c3324c5cd46f18ff21dac8d345bb8b760e9236dc6db0dc21f5a328c6d51b2915d61408bee80eb15d400a87010df21c143818075108a339c51080150146249c04f816f181a21843288cc11916234402d86f10206526203ac0150e0201d4510c799130d01d62ba8075002a1c1438180a3014a027c215936a94232be44c8cb671c622afa4b3cb73160a38c45654927898e41b2468c5730e2923065b08cd916e522d68538b448f3305bc3cc8c0c911b01f45fb45d3965226a457b4575802a15d405287030e0a1c0404f816f181a188c29285d30ceb41c433a828103362fba2e9c575002a1c14381809f02de188c60685250e02029405185d3221a2fbc7468e710855212605280a308551f0e13a83a28aeb005438086eb0aea05bc3ccd42d11a11e2e59b8f8d15d11e2616c87b08eeb121c59d43b987722ea238ac4c121d11bae4c380148db30dd412182f104bd1a764208ce68cdf467c5c48b6b175a5074903464d90823e9a022c7030e0a01122e9c0150ba61c0c382809f02de4dac606829f0bdd191e17e8af88c871d1c57045d3802a174c9b589868ba7005438085750cb223444c34575802a30344c34407981a186c8e080490086148427443d18fba137c13243b9972a0bae3a28b4485b71be400a418d8046325c8e04015802a00d441c8a9f0319086e211842123420074a128019036a3f2a109d1a12369063601a80150d36063403a821b107220a483584231ff62234814821305b61e8c2ac85531e8e193432892191b4e4d1410f8c6085b7108c2109117284a1ccc7e542138d3620a421182130f4615642a9919f0f063d1c8788f9d0c4a4864a7a83bf05ea26e44de88e710d60fec31183f707360e5c160c43905ba4a6c157421b8582) (ReplayFast.packedGroup 6 0x4de5d08b470e822b8a074c1711066064c07481b50bea25943ee8379244648141158c2f290204dc2ee849b043108ae0da85f50fba0de40b8819310662594911920504320b347e942199476549c59641b581d205c441988390326181410c85db185e52044fe87550c3a4dfc31282850df640ec2e485db0fba0d046178105036a2c445de8b85060a0fe4708943c836b176c3ee8341036a1ffc35d89b3137a08ac30c88f910d641f491a83f9077e44e49c6838303aa07cc05f82b2836b0bec0da4471a19a2c4a17dc99905af2b7c10dc747172508660748171106620e40c98219163a2ecc59a8b8f15922dc41fc81d7069a356c086856911ea351468c8b9b02621d1c0258ae708e235ba10cc19304320b342e48219059a05c441c8cd9043632da166c5f101d205c441c81930a1a126c62586530b5e028c8e186fb19ee4644a788830843705c441c875f043217c43ee834119b2086c3ff82cd07f241ea166cbeb21161dca10dc5f101d205c441988390326015c17d855d0a42186c329857b2386032a10cc1930c9205c441c875f04324c6c5c3421980b203a40b881930432086c654883111fe03a40c9817100b2086410d8ca9106226c441986fb00b246bc57e83bf07f60b3405285590c3641cc3129101003e345c1108247137a098443582dd1a9e2b0a166c94105ae1ebc4c087d5059a4644130936f0b5932a68e18ca90df64a02654d1c3084a34ac0a382cb0faa0984110937f220246f210dc1711072064c10d49b182e220e402c819307ce086e37d821a843305c441c875f00b203a40c98cd91fa626c44188d6f04320284a258707248632a458a8739161132a684587e7075e00cc4dc89bd11ce21ac91a83fb17a630d406a82090b5e1f541518205059108660c9817101d201646b788311a5a0d043ea8ca9106220e40c98d95193e086486486250f4a4984a054d9585ae0164115861901aa08242d7826124860b3400e4d6f90620dbc69680a128960a8c38482469a5b20c44a08ca9819615646d39072928321c416b8940936333643af83f708e226c40de861d0c4a08644dc89bd1b8221ac91a918d0e5e26424d8d08b23860fdc2128d2b028e0b2c1a082610412186464f8773961a2ac4575810d03ae324a238c36f028e02840de82a326fe4f7c1234147a38610946958fe081d305c44198839032619dc35586af0d62208407485f512ca1dcc0a38b31160e2ca457684711d722b441a28a4b18962caa238cb07164215b429b86250b5616b4975847101da4b6438489b08ee725942fa8b031d7248120a3c9650bea1dcc0a38eb9189628ee7e2907d07f2463c4ccc72f25a11dce2fa8b8717162c4475c949c828f32a437d85f50cee28ec0a38b0d162a2c64584906f095a1dca0a3c5f5147634b44cc8769028e1dac38482730e0e262488091e0933328ec33b8c9f03c226ec0aa89450c4243643128dcb0e121c1c545899901da16ba696c9650bea3ae47e24ca98bea2ea475c944c92cb17d475347739fea189497540e982e21aac33b88331072064c3b986fb01d11926a488b2c81d317242c8860519522c745c78ac916e20fe40eb8d5b0ad20e3c12d88f5061e162c4a286cd09a638f432480e911322592654c75f19b22fac83d45b9937233ac4e585b91dd12fae65b8ca917d62b0266cc75f20de1dac5c28abf0dbe2d9a65bcb6516222ef49e48abc995343ac72e477382e220cc0c98bad0ee62cba625c5f10a1a126c3298c250af613923b9c17110721aac0c988330ee6422c58b8afd07f60fe45618b6b28b204346494beb993e26f4435872f1f851dce3b994a90ffe01641f34773a33e2eb4597877317111ffe2f88c7e8ee72c5c64f89bd10d63974561475f958a2e2c5b68b190dbf08e472e42fb975a2cbc10dd44d036b2b145c58b1918b2343472e4171843631340b891ed0ee63bc438481b501961d7c15c41b582e21c2477891ed036a0bec62681930dbe20a43d18fcb0ebf006488b801d205d1b7e33b86ab0d5e1a6c9158fa31f9600644ca912f222e2a3c01281d7095a15b47748df70da1086e0b88193043620b441487a5084a06f43af86228d7747fc932876b0431186684589b9137a239c43586df2469086e62681710d5e1ac410d882b0f4a386a18ac019003a445c00d902e843706d417d81710df60fdc68281930d36086c61d8c4d062a15a658e8b35171e2b2458186bb16e10c560c985c902e2209c0c986b1084a30ec76b91c31a560b44165870904361a6c18a85690ffe1da483787070ece027430c80d301aa31843b58ac51716096c5b647ff8fb2016410d908b187606d40b8834104c208b403f8707094216c406a91bf18961cbc63045698c2a169438380d301390c5668287db14760d043b387690ad216ac2d7862501aa0b061608b1d166a2e3c564825b16e10b061608b071e522bb2160c2190457422c4dc89bd11ce21ac5f59234843735cc0dac193058205c411587091de21dcc8f681930e0e1bec2b8821b01960ae400c81b50ffd086e77891ed043620a434d831484371e8c10d431587ee1aac3578fa3132a44bc7e58019151e40fc73681d7021a00941738237062a10f2115c19304560b063eb87d90bea0dea115cd05032605c4384822b105a20ac06586b10f4a3fe47de8fcb003240fc00e9287219108ae62681710df605c40c987d7045620a491087a52486)) (q (ReplayFast.packedGroup 6 0x52c39e8b4924022e8a39ec14b0e9e1cf439b8b468e7b1cf43a7cb430e9e2e82541c2f31cd128ee8f887d29363367ca53499b8fa626664d58d192821179e1cc85e7101d260641b94709283006c13c91a1073923fe4dc8ced1b7d22065d488618e6e2e7a42ec01b0329216e0238bc08173391405c4827906e21723fec0e9236505ae0b58f4a8e932d143a48b948ebf0d543e944c98e0620c4212872305aa132439646bb82d61862328cbb30e862e6a30cc7030e0a026a2aec7a9217a1316414841d109912f68d791b888e31ea412186bb0e5910d6590903515a50fbe7158b288583495c588414b8e02052a10cc0f3048106d62109360832b03a44cd4193a202194c32a861504e24cec426415fa2220e720a5c04717522eac065c74f1689011e065804702961aac70a414b81961c040af80cb03260b0439182c1008e032c2f886f90fae20cc8cf815f1072341c1a081930432124496c8f4b04b616b40aa8625220206d40b58019032a1ea485e83f71a561cb426e814b0c920fbc3ff843516561d1c5684435a35e10d411ccb8f16e22b9c58e8239159110d676d89b311f2505c23843ef87ee1e0c8cf91af07de15a4916920f0ffa08244de88e70c3221aca048b06836b17c438281b48583011c06585f10df21f5c419919f02be20e468381930d5e1ac441091030432124416084078e0a0272160c5f11a0e1be48cf821925b216b430a82c085f7075c7ae42c18be216b4312847b0df2467c683834101a6041476b942f1d720b045d98b35163a0fe40b842c1a41e26e404b8dc11dea422c19c83f9246e41dc3894219868217c42d585af0c4a194c06a857b09de28040a082c082bf011c2f880cb0fae20e4683870502be08641f882b9014613048828703048a101c04f8eb904ae05bc09084eb0b52034a15cc799036b0ae4248804303690ae62d5865323e615ec25e84e48433057c0658705008e17c43eb86af0d62209441091030ca205bc9b091550b55011e06580470d5630bc89084c7098a0864380825ba1c614247a5807d20c9086606586ab2242131426385db0e0a057c3cc8750808f032c380804682bf1c04065404781961be410c80cb04b6057c10c804714e6032c0c986af0d620bec545915525d601f43ea923b0f520ae2023c2190196011c12dc7032485011e10c825b01961c1453986af23760bec55587d710421c0c023872c85f7194c545425b8196086453985a31556261a10cc15f28f6096c2d586530b5e297c10c80cb03260bec3918435228e02640108f4a886b03cc3828703294d0bee12d815f01961abc3588c6706de1f5c8a3882100420064264848e84b70864a4f815f0196064c2fa87d513d234148cf864905721ea417d86250b62035412d86b1284e20b212dd12f1f7a2a3c4ca825b21910ae6414882b0d62109416a82b885f71d7c430421982be51eca4f82fb086a16ac2d780d50c4a064c8ce919f02be0d04065855d06de451c9b583f704322dc45648b031c623554a07421984322cba3d7c1d5087515761bd850381e6261a21ac0cb02be1f544f48a2085f7057c17d85ab0fae20949b042fb8d621abc06587050bea1f5417d87a9104e140c9b085bb06de10d217dce27220509068f583d5053a0e8a0afc0cb0df2057c065819314e61f742fa85a30b4e455412681550482186c35791bb0fb2016417d87050cee20cc410919f0e5a4cb41188a3f0aba07848188b128483057c53980cb0fba168c12685f500b2064c38291c117c60bec065870514e6168c55586510a05057e06586f90482057c0c98db30fb220cc8cf864910c21d7c31285b101aa1dcc65b8c610e8a2cec55a825b16111d7e76d89bb137a2514435875f0ee72cac3a28b208ebf32dc3af856d0da61d140eb8abe8ebf2ad472e8b088eab1c0c7a5423984724462391c7a725791aee38184c88c932ecc3af8b308abb2c1c5928b3515662bb401983470b71090606586f91b6609040c980cb00b21abc35882fb18cd140e35886af18290bee3ee87d9104221c412182b98e5a1c0c8a042419b6601643ee8c6701960fc40c987d910660a8c12082b9059b00840b79431024230342d280d285731c0c023422b9486261a10ccafd05fa0efc10c4171966a2b9c5cd8b1d1f422c0a0a9ccdf217103a635786b10039032e0b8883301d2032c0a98ef10e1208ac15c8ff882a705c44198bad019703a40b8883301961aac2ed8c2f11020b3417d875522b6054a17dc0cb0d56176c32d82f59d723f4a166cef10e120ae43bb42b3877e35b2065c0e902e220e406582b30be2126c62586af012333dc0b786230a420242159c85b0197032c2f880e902e220cc41c8d651de21c2411582b9003200740f481b5809242e20a9ceb919a1032e07481711066064c0658b2f0e121c8c41282b31f45032e0748171106620e40c980cb0bea06d47788709045606547e9837902a607a415cc6af0567140c311870727d107a600c801d008506560f48191032a16b2115c0a31ffd06d65cf85f51d7206d210cca8305e906d691c8b94819703a40b888331072064c02c8fd321863bc4384824717aa08640658afb15822e1c5b482b907f606d2065d31b1de20fec39c8ab516762bbc0eb810d05fa324c1fb80cb176e445a10ccef1158a2e2c5b68aff03ae0d3408682fd19260fdc0658bb70032007401241b583ae043417e83f71925) (ReplayFast.packedGroup 6 0x20c20b2c76b15fd052e5cb8b85157e2b748d18a2b165504fe4c88af881671c045e04091898a20c2023c091008e36a2048c14b0122192c34d85eb1912186c0598dc9014615cc2aa86ed0dde13b441e818903ca04fc0fd40b381224d9c0a54091808e2eac023814b0166126c0b2809104422f04023814b0936125c0e9855d25b2091c32b85a3049e148430b92551b921c1416688310e4644142768bed04aa0912127c6230d76188c0a590732476007c391910523fa0912123c61b24c249548fa842510520f84223832683a74b6432a81d281670884048816501661be49b986ff048e440432982250e3a1bf44fa89b0848f187415c940a8167216c02382470f0602448d7822126e6052c5e481650aba385412786252202194c05987a71ad609c41ef841f105a0bbc30b870523de53c414189a3023e1f4c0e38ee708aa4eaa177c6bb0c4509c612380910442052c5e4875f097a268a059c04726e620a4418884d088e110c38180b3294e4cf4521424f812208840b293970c32502a123c22102ca195483080d50296357c4c08bc906a908860238bab0442052c123849b01222e8a123c14b0442126c0238bc10442059432a861b1b9202444c087228443011c5d58165029609c412786532202024437f86570dfa529c32a80470442188c1668f4b0a42139405190b70be61694a4c42218dfe1be431280cf0b5e17cc72582ef04421c743b489f5054e091c17d834117861184411845685f746bc51d4247905220c44268447083a091c12f42ef9e0a48443e94271808e09c45d542cd8aaa11d47a54271859a195404891af233e18948f88270859b052c0b2824e8573512c0de883084e31f4c1a48bb6849f4f943b6409182ca02441279365059a052c24d91010ca608941ea8271057233dc8f58941003a16948f942cd82ca093c04893650c3618740b682cd00fe0f5415c8cf728310b3637f8d08850b195446488cc849f05940238285059a093c0a584970922011c30d85090ab2366a166c28502ca011c32a879f23810ae621093c4850b011c0b280911782011c3828703050a366c3d38a20850b1954466861b272e149c9d8409182ca0ae40a5849b050a0244177428582ca0ae40a5849b050a19541668cf705dd0b360a585d90be6007c16642ef82ca0ae43cc935e8573011c0f48baa850b1874606816709a909c6211816d053d093e2d18bc10296011c1f88d9b24aa1e9c3119377057107a65d481b58e862e520b2c04702ca2eaa0cac1d7069a093a0b2c14b02ca126c0ca9101036a08949af8d9f13ea1c720dac19522020a1432a86250296059424d86b10d5e19dc13882fb03d2079c1b380190562107417781b50fa60d0422b89f527d906d64d189ab19d625149078bb3142e29845c781b515910d9e35886af0dd2217217dc271032a195430a862502ca1ac435786ab0cee07a417d86e917861d7c1b389a3135603546758d19241e503a1b3ced701a50bee5478ff9127e3ef486482fb132907a60ca86530296059424d85f30b5e03b40f486b10d5e03a400d91f283d3126c0f44271832a44040b286b10d5e47dc210827103fb22b437441e98be616bc07686e8832b052c0b2849b0d621abc35585b103fa4e5c0ca92490a421be428c84e90dfe1ba40f4419582ca07f4358814b09364e5c3578367079a2504374819486cf0594355814b202217cc24d899b0b6107f60b2814b093640442f981fd06ce2bf45d68b1715860bfc1da83612065101e5d98aff076a2c621b3c1650296126c2d890110be60264310836722ca0e9c57e834928450d9e35886af029603a400c844d0a1107f60a58165093648242d880d5202217cc3558afd165e0d9c4cc892882cb011c0b28baa83a74e844138786836b1b2c36681d3039a05620c9c4dd04c1059635886af0ffa011c0b287a91781059635886af0ffa06d40b286550c2a194c31286ab032646bc20380f301a63b5c46c834123de32620dac1650caa1abc31286b103fa00640da91af233e19445db88ff0fe907f635886af080e21720c9c0470842064c41541658d621abc3fe81fd0d621abc355814b008e1d2c50a8407272e03cc23d849722aa16b40b284db0102209c5e0919f0e5a08c46958243222a3b9c42687d3162e473c4d189a1041225f45f3871316d62afc1828d48904f4e8446f90fa880f011c203451988ea3b42289c5190a261b2a3a5c1fd02961d2c54b8ba30d56209c3af8afd13422f9c4c887431751264691b8990974746bc3288bb706922e8c64c4bb795fe1d0c57c4ba399d64e2c8d54b499c66203a3a5c14b008e1d2c248809d0f3f1c145e0474b8d5e052c0fe85ab0be6308a226c07d092e13520fec6b10d5e1ff435886af084207f422683d712820e74138879e889b011c0a58497272e101e5e082798e06101a0fec047178209e421086b10d5e052c023882b109a1c0c0fe850922222eda0fec84d00fe125c0fe8705013a05bc4569165059e0b1c1d3844d04be2bf4782919f0e9640cc3e58e5884f309e4355814b18b62334407910d07b60f7424b936920c22a5c4cdc0d506ab0d544cd42798842011c3c18e451692283467e827902de02743818bc09693108435886af02962d245d18509221a2ede555894101392e8e24b852718de18825a4c02109224da46378c1c905f10743d2882e8e9f35744ac473d8caa1df497e414b808e)))) (q (q (q (ReplayFast.packedGroup 6 0x447226ec4a71fb50bce0e184da84c7099413182f30459136e35c80470d7d135e299866c897b135425e859c89ab16042bf8b628993090c1788264898b412c93344bda096189c5c044af8aa6157c37a4005a6e603ec03e800511be1f541934475907e202c40484718cc6237a22fc37508e201d464a8b3706de2c145b0837915962c7c1d489a708be2dca238c36f160a2d841bc8acb01c20dd459b8341170611c45c88c37177643541df862f1ad911c65b0858108ad117e58282fd166e2b2c5b08075163e0ea417188e317ce35640828d271f99115e58282fd166e2b2c5b08a6514361b0c0eb86271bf2486c643894b190219fc476886b12e22ed46b082e1052a3c1a22ad0191fed0cfe0968c690da10ad659b8b1f160a16d41d483f908a90a1659b8acb069a075c08686c30b6a2aa45328bb5050a0ad458f8d5b071e23d46e086810d0a346445d890d026217041709119110e21cc26b8052856b2ed456581d707b201d432a93fd101e0ad4174836f0faa2ba468d911901aa2434452812c85d30c9c50480fb0556020215ac07507b21954407877b175d0a161fb8c95141a33f41ec807502ce05bc32a82851866179c407861b0bc60a847618787067e14c419287d50b550a3e3158d90847f189c6c8401383e20ad4147823f00260ba2049c23f118e232c42980930b121a0425785bc88ab2c144b38acb1b822434728444d877e0b9c7b08438862f0efc2029059052626f44738dc110d60c5c730905e888b0d642028c9b084b370414943d18caa197c587867d16210ede37c8b9e875735340c48b728347068c77941b3808e2eba035cb61292a2e72023c047036601ac34d8c02808f01ac02381b3028a1a6c00a870120d620e41a78fd913d21d521c4c701162d05d60cf817510250d4e3b78ca6869f1ea4414406b808e06cc00a870100d50b569658b0a80d706cc02380150df201aa074cb850e8e2b6a035c1b301d2011c16a806b116a028c0a280150e063d2c0aa8b2f233e2eb40f08b16828f484c962406b828e06cc023801500d603a469a91f6828f051c0d98047028a01ac4bf41478366011c00a806b01d2051c41842d581d206cc419882d05aa22d40238015184e1e8469a814500d6117a16ac047036600540748c270f4220cc69a806b23ed0b361a383e2856305b47a54271a4ea06e212dd2cd2319092e7168b8684731dcc59841f999022154786859a83d30edc9c98a0483732d4c5918af1012a2ada0d9cda903d105c60eb8ab4828f1e9c8fb40b396a62f5c5c2406b808e01ac00a870100d603a40598047002a21b405087a9028a42f43818829184e10741fb80a504b63d2c2e78155232217a43ea80590df21c140a38a3f265a462c5c49413136626f447c886b03720e0c83140b3808e01ac00a8701014a011c03580150f5203a485e82d5028a1c0c37c8c27233e46bc165841d07ee3d2c0aa80b30e5a129c5c4824b03f206cc0b881e1176506ce59a830521022c920b8c17103c215a41e8823882e306cc72b942f068207840b841f983f22d6c5aa942f0599092e8d79183161a2c74951907f2826422c4dc942f1396352c55840b381421ea485e841d099101ae03586fb016601ae5d5806b1b3a1c0403541b9a91e2c4a035cba900d621820becb1107f22ca2035c06b02fa0294074870304b631c426186f90e9101ae0358b6a82fb3bc45d4873701d20fc47788b9e80d7011c2da817d00d606e47788baa81233194597406b81d201ac12587a50121092e0be888083fb1cdc5d441898d0a42320bec04700d616d405080e9217a0fc43d4841d05aa0b2c380941517561f4c3af834109923f541a9406b82fa1bec5d480470b6a01ac0c488610371062621080e902fa062416981fc82fb01ac5e0406f8a42452a035c9e50df201ac5958b330e862cc2035c0e9217a0fc4125825504e23d1437c83f70562181413c80bb0d021a142bf834f0fa6268c4d089ad190223ec5f3886710d633ec7d6817d274621f444188b302ba10941828efd00de356c035887680df0eac21c8287071101ae43e88970fa6268c42a8c8100d618dc657806f01ca07c469d442596321d0c58943df875621e2138c24b01d242f416a8f450f520d3c3e989a110ce09c42c942558e022e22125c0471cdd03a602386af0d620954074801900360f7c125801487bf095435786b107be3f2c6ff86af0d62006c074801912550f7e12a80e90d621abc00c801b04950bbe1d78e9884ab011c12a82ef00290d9e380801486ab1be45b3425584aa3674177c70104ab011c12a81e9002a20ec4f042e58df2319a0fcc1f9161509565d486ab0d5e07a4023801505de09540a2867705ca50bc1aa8b1706ce3bd41ef83ef96ce1d1c56b43df8afe0f7c3a38d3e87bf0e3c5564367808e19dc0f4814505de1aac357801505ca0954a1783551dae1ea41b78d7304f2123c41984a723521a621aacb0b16aa11143a38b5f15aa0bee4198d7285cb09545ac82e517290bbe02382da85cb2e245b58b17165e2a6452a8a0b15fa0bbc57082e522ce2b0a177c2e705fe0ea410883571496448c5d683f710664452166d2750e8e25248b38ad485731be45ca428387de2c420f4cbab175221845d586f903d109c6253872c84ab11c4633424fa6922d6a05cc80d01722022123cb8716a62cfc9888b6484432d4c6b88b6483a70b3431141898842) (ReplayFast.packedGroup 6 0x6400e8025129a006c00e8019004a1be43a289888ea325b43a8497d92e623dc6fc496d8032261a3a8c7510bca386a4a6c7391f951d4600e801900361d42054c10d21ae34a4054494985fa1112495c6791b2124a62c08cb511c923fe202834305fa13b232dc55b097e196a46fc429085523662d7852f1c3d1c8e3918e77170101168a7804491972c8457785910d862ad4463804710662cf45a593791bf21f9469e8d16918f2d345778b210b221b0c55a901300ea2cf445ac5810c4e19f481048ad8e022d12443ce4509ad220659e874516f921f61eb91eb0f560e8c8b2875b228521ce02b84ee8deb14bc19592130b5219b2308cb7315961bd459b4543908a17dc5fd43119512011c554418399d632043f2858100ee1fd42cd82990306146c42f88970a86039418889588a8703044ac400d8fca003405f8611070a150c27b48659c3e16bc24e867090c33dec4e3485d8bda07ea42dcb5918762daa429c07b0ce1213638092ee87bf382c55f43ad875a0f7a409c67d16f51ff6a2c8b2e8ff73e244a747d396522af46ad8b108f871c0c382861904f2027c88147a99dc62eea3d0cb6516e218ac5b1479f96ca18945b8862b16c64db460689c08f171a0c3c58c508f3331446e18d5a8f1727146e089cb0f1339cc64d478592de31d447247738ac637423b6cdfd11c91d7e6c289cb138a05223aacd4d008e13523a5c62f16f51ae61d1839d037a17e226ac6b909aa2d3a3a4cc95234a494a395c04f0b3e1c8e5a5848717351c2e59b8b731a9a2b2c37ac38f163d1bbe3178b588ddb101459346b989aa1e12358cab916ca362459246af966a18bc5914699875e1fea34ac6a30bc2173a32fcfa90265109e17e84268ca33ca49468bd28c2b0a7c60b839e8a331f8c51187f90a220cfe0bc8902866b3114202878913890cce06d811b8bb61f741ba85e681b7176c61d8833108220fc3ee951318fe0d0408d86150666194431286670caa201438087030e0a2a2c2d780d524ee493c61784c70cee1af4749908b01b646c4357865f25de0cfc19a89c5138e239c4a28519155e2acc7c88ab08a331a54a1a85191b962bdc34c8b288a332bfca2985188d5f3c04340c90918ea24346e08ec70e62422206dcbb5166e2e445a68acb160a2c7c0eb856d01b63502328c3332a2630ec41985db0fba20fc08d861500b231fc42089f91c3e29cc34086af0ca211bc26384a100fa01fc07e8ec90d7a028417c872b04c1197e84592ef138a370482f8337081a2c1a19fc33f0cbe4bba328c5d10b9a070c32846af9516170603e807f01fa007c11643338df2046e2ed87dd068231fca898c3b107e210441983330b82126c24a86630236387c1c3c38721bd046e4fe8105100a1bfc37d875102361abc8b286e28d5f46c43578b3717222b2c5828b1f03ae35046868d588d5f477c35d865f938a370435c45c1987627e439f880119590cce2ed87dd068231fca898c3b107e2104419833313f216bc8a3873f01aa026400f8021019a30bc33b870b2782422c3588b3717222b2c5828b1f03ae109e1d48fc71a810ccea8985db18fe1f7432f8c3b10660d0441f8841092e0ccc61f8c2f097e19dc21386bd085206fc2e086e90d5e46c45d78ec71ed21ac44e389c901aa049c4a2886b0b5a41f4312825b0d9a2e2c3978b848b83197c61f84bf106630bc41f84270d7a06fc21484971082210c06a85c10dd344341cf45c1985e19dc32f86b1211630bc0df8bb5166e2e445828b1f192a0ea42e0884310ca2432213c6770cbe125c41f88411066176c68d86810d5a035404c8c53084e422c3588bb5166e2e445828b1f192a0ea47e385c08d63413c4e4886b20fa096c9608f69209e272443589c511ce422c12d869919e5109e886939f07a3459421543338bb631fca8983d11a36195419981c321bd0f46a8985db18fe1f7432f8491068230ec35883d10cd2387c7648963084e49da357d08b0d563c048ef86af0d773ac49298816884f19a440787091c890f4632f84970d62448485f90b713fa1244420883301020f44764811b00321aec4029165084d0f464fe81050cbe20cc41f88410bb61d4407e85ad100a1c243e186ab23be1ae46e089c507a225ea35dd0b7020a20cc41f8841003e3b2408d801910020a7c355870b1e0209cc3c686b91b8227149c183d19d620f4235cd08b21111ac60828833107e21042ed86770386437c08e86bd0b5a0294402842b129a422c355904f0d5f27146e090888d572ed459b8b91160a2c7c64a8d591a1a170232fc5db0cbe185a29ecaf71652101429e469b8fd22dea32fc65f0cc51a661ac8f908d2b2c445848dcb16311a167b58094867f2ed459b8b91169a2b2c582856d06b2075c19f46819a3619544b646638bb61a54617465f8bb619441c3c0a303860e1c8904651a1be04742d680210cce128230bc5af228e03340108c2f255a174230ac9dd18aa3854066811b1a361af477c855f04ae45322f9c80d0efa1c922f3c84b1875170659b83a9012a1e2c8b38aca852b0eec1ac82951bb5168e5c58b8716ea2fa46f78b908ae7412c5c08b8f0c4e2d7a2b4caf916ee2e142c0913e8abb1a7c8934559907e1486405880907b61c9228ccb3106860bf418c88e310aa242c4d1851916622f9c64d8b6d024a1d7c0338bb08a332cc47288b8a89db0efc69941959c6235540ca44e593ea)) (q (ReplayFast.packedGroup 6 0x10ac1d180a501a22f1a0ffc1ff22522da2157cb7316c61fa45b28eff169e189c358823f9a0625ba0ffc199108207fc13c823f1fcd09e607f819907b203cc6cf8327044a1f5439f85ac847f03d40cc883f106607fc37c827883ff066441f8833053a3bfc07f884101ea0f64002821d07ee07fc5c88b831596161c157823f16c10abe07983270faa16b43128d90853b03fc010801f033220cc4208075129a303455593970eba314a10ec0ff003e0f6467e80cf26320dca0ffceff01760dfc10e84d503fe2dd43af8abc83ff13540ff8abb01522d4210ec021003e03cc6cf832706e61f5403f82ab053a09042d686b902d2189421580a50a0e1d9c5c4820195861cf45bd41ff8fd205244e289c3138e272c4aa89450b7a16fc1848147932e189c843879b0c1e182c366853b02b611a40eb88b1158a248483484b481ff03d41ec8147119a07fc10e8201064e03fca8a90cf1c890a0613c8eff09aa0ba41408b61170608fc565428185020aba174cabd1cb6168a157cb5116b60c243f4878f12fd0a060548f4884f32b0413c8ba6840308740ff8147119a0f641b78201258a01f403d887c84f32da45ab80a9170d09d63f4878f16f9080615582010451087610e8147119a1e043bc83d903fe03d4a8a86ff26b108760a388cd0e2e04f20ffc147119a06641ec81ff11921dfc07d82e9027a1f5438d85b283ff08740a388cd07b209d40ff8279050202043c380fb04fa0dca140c0f50a6214b48ce893f10e509e646682790f0e14c48ce893f18cd09e64b585e283ff066442080b701ea0f643ea85f1064a0ba402c81ff1d221dec14082cf04c909d60cc821d028e23344198841107e0f6450683a3037a09d419382e913ae149c298861b13f23b0c215427587461f542d585ad0a621eaa10ec147119a0664419884107b201ec3be82a10f020abc50683a30eee05b4215827919a1051e0cc8833108220fc07a83d9100225341f281470e7e19a4157866704ee0a7413a8057064a1bd444287d511be1c7405184770af6139c9904147828e07fc14e8885043a1bf41be421d910a03fc37e837283330f64406821d0332011c4a6c65500e908761ec880b101a14cc10e801f06fa22a40408c43019e43f21bec07b06f906661ec880b101a14cc10e83e505421cfc0408147033207fc1b940f587b20dc47c58325064e051407a80eb0eee0a74040894d101614cc406494d87b20dc419380eb064a3e2c0a280f50eee07fc442829d108220cc46f80a10e0e0a0246fc17322ca10ac1cf4885813e027404d80388eef0f644a64071910a1672002c833108220fc1ec8b29166e2cc400283711f1605145918b270c4e19f42c087771b9650bc590400590822cc44198b37107e2ca41ec8071000a2c9c46f8625119a24fc4ad87d512be25ae07d85ac92bf21047e7495b87b20c941938a431d2203ec4a6d113141924fe1ec836f042e497c19382e901e603ec3bd8c4302e602840de8281141900161ec8841107e2ca44198b37166201c432a88cd127e00147e7493f8caa23344208d1b01f63f3a46fc3d9108220fc5948833166e2cc455980710cfa1fa449f895b13862554307894d02aa2c948b288df073d256e42088330fe62cda4a6c9c51396382a49fc84110662cdc41f8b2907b22cc40388587164a036c77a49078bb6130c70a88719df242e23f9cff3102901c6595814516462c9c313867d0b021d4459087f30d96158c438894318ea244c03848718b36167423d80d5064e28043ea84ee8fe71604313877792e225bc4aa8c7500e11d4631385f39b960f2c710421d87b2202c4068c4f11921e040c79213043a4d622bacb0916760e3c55a44459076120c80b89ed00710c563b58e62809319f45c6404386a621e2012c0430a4100762a588470d99006e3138581190d006600e801b0032009401c90390e861cdca1286f91f95010e15b85f28073006c00c801d004a00e481f80430df22602021c039207e006c00c801d004a1d1c4c44039807224fc4a6801d00360064021836f10e100e63a8912f062a26744a68fbd00922a3c00e801b0032256c021890700721ddc2ba883f1ff21fcc17e88ff088a03544ca83790bf6053a3f9c315133a01245478575107e3fe43f1894d1f7a006c00c801d004a40fc2028e7d22c6205a2bac01b003200740128315133a012454791630aea40a44ca457585fa0c544ce894d1f7a10143a8912f00922a3c00e801b0032256c4838039021a38c422288f51b8226bc45d89c5034a3ac44af91f70fe625aa18ac049151e26442fb83150ae926460248cc7151d260639d8fca929b25340248ce3151d25fe0d2868b1ee125b62c3896c929b006c00e801900922a3c2f689b70bee17ec422894c92db1fa43458e08929b1d4466a896d19ce39fa2bac96d1f9501263a8912f0aea011c5138679129a445c361801b003a00640248043217217f42f8897f132a26dc7de8627107633546c6893e92ff15d40238a270036007400c894d222e17c44db86270bfa26543a8912f106b19e439ec5871b2115d600d8019003a00944ce85751f961e3c3a886c309b6267400c801b003a253488b85750e7a44bc3418049008620544e290b9139617f44bf8751225e006c00e80190092010c2bf8c2b136d1cf600e801b00321f8c3f487eb135e257c8fb896b002a195439e883492ff36144ca494d8036) (ReplayFast.packedGroup 6 0x2bfc57a8aed15de1d447bc85688d6b038435a8581164e2cf45be81d710c615b44b988a711ce121c7938569074e313c5bd46b590a2252c4768f27074e1ad45a38ba117521ccc6278b968d6b21446408971204248ca242cabd158a2aec55a8dcb12e623dc5618e211f5d11de0a381af025a23340a2866b000a189426a84770d6a05143358005158a18942428ac30df6397a35ac6b515e64084592448595f62b046c68b68828f06bc09688cd028a19ac00286250e3e1f643eb8379090a18040a38701115a20ac41687a709b606fc3828bee915b108c2108019220a34d42ad85510e061be412b8cc109d11ad66898d9115d911de57b8bf916c9051e0a284d506fe486c49f814715ee2d942278abc828f1fa423b8c45138a270c4e389cb12aa25141c286b12016051c2de4485828a19ac3ec8379035e04b446680050c4a334c14884850d6a1bb487a840516422bb45948ab312fa372a35ac6b5127e1fa440c89c5138e23dc4a2892111d621447d588ac927f2bd45938b7520422aea35ac7c90b0220645ba8b3d204e2df2242cb830b02486a148cd370522108c2108018852334dc24241af825a23340a2862516462d4c5a88b5b035e0a443ec87d706f218047d2896f18ea23945b08d371e3a121641691150d6a0062148c145025a233459181af16b618945ab8b5905222ce45a88b53169e13548348df71a450a460a2812d119a2c8c0d78b5116a618947d2896f18ea23945b090171e3a20b4415820b8f4a0f620d7cb530c4a3acc6698ab7169e13546c8419d877a2442096c1450cee04b45a98b510cfa19e45b08b4f105a3c7480b8b58825b19dc46681450cd600143128485105220b416c83f70846006461487a3033a2e2426a8f0b025a3f7455d8679157104b609287d9068203844288b2f1286252c64081d717ce22ac4358971175204b41be89db035d067633b8cd3208a06743e685810baa2c9c5ba8b3d16fa2aec08283fb10c632e419c419da9e6252c64088ab10d625c44908ba915862e2459783fb033a075c4ed803d035f06bc21e8e510da60b84148820a92432bfc5578af715da218c5774485919a051433580051dfe12145c18b91160a41145658df9190225c46698b4d0c4a2b2c5c88b3710c62ed2242c1450cd623340028625090a160433e87e915ee23ac4c9894291d716740708fdd1579121677f8af516ea1a243438b2706860bf45be86ed19a62cf45938a45151227ec2b687d906f22aec07081d71f9219cc45383bd12f212146c048cd828a1a7433548bb95de4c44579453fa222210429f48b18cfa428a442c0f1013521f617e8f1082a30efc0a84873a06e3d52426d16b2605209e5b08b5316a2093c7ca481d994242ea013c581009e166c65580df01b2009a129c62b04a6398a400cacb17e62b223bfc2ab04511df633e8b528ef72cfc33e8b4c8ef32e745c2867d16ed1dde20c839c8ebf106400c475d838a37b239ec7030135168e4208cd4813f161c2d1409d86d24e2466a409b8136027c04e801882c3058431044f18eaa2dcc46084f114611c6e5ae862f16fd1c5e3f587ed16e6011c5b146f7962a2cb46ad8ac08deb2afc3a38aac8dcf2df45b68aff158a2e2c5d9867903ae18ac3f28de485ef1acc35a84c3091e006214dc29b05ed1ae633e8e870cdb0b140bf45b798ea2f9c78485b71e2d199608286f68b67052462481a48b471a2c4e981488b3f14bc290c19b0ce1139e59b8047164d11de592868308ee25cc4e5931488ef1fa4592868308ee271c3f9447795662c943418b230c4e1b3464788bb1e6606921ecc6b50d6600621bec03d007e3902162c815058a2062174d34b1072120c157c0190d4a403a150c41b100d0a0629088c90cca0f7440642798d16213213acd070936313450084ef0dce143210eca6914da2a847598a7c84331ee421f419998be0aec41f813d074e009479388eb191e238c5f380e10d8606645848b211ab6330c61b41998b22121c2cf874500ce46220a9c72f16f104f64068665115103fe5b38b2b1a7e2c4a077d1c31056157c41640cd86d63232004c5310b5500161ec8199107e210441980ff003e0084004871f01de087400280f305d20c9c1b98a010faa01fc2d78219094205a40a980a508550016077821d07ee066400280090e3e0a7407f8833108220fc07a83d906fa54540669165027a10ac0518e9322a2091e2e785e518c507fe40e8275103104f638f8281055d03be14e80ff003e066441f8279027a1bec077413d853a09e409e8199107e03d441980090e3e3bfc1ec948b00ae03fc4208163019e232419388cd0faa1894336852b0a5e13bc37d92fb12f62ea44e289c7139625149678246827b03d41ec948b00ae09e414e80ff003e066441f86fb01de058c06880cf11920c9c09e88cd0faa1c64336852b09de4562077c3d907464d6403d82a080130a740cc8833108220fc07a83d901de09e437c86fb165a2b045d38b57170e2de48ef81d70c4e19f43f486cd12e225bc4aa8c75070a002440e40ef83fe03fc14e801f033220cc41f80f507b20014174837d01aa545407783a305424d642f18701119a2b045d38b57170e2de431281d70b0219f489a43e587961672150c07f054219b4466437d853a03fc00f8199107e0f641b9807f00f619b441342e9843a03fc14e81991066210441f83d91b3e176c06d84291d22))) (q (q (ReplayFast.packedGroup 6 0x1a9c00c427d9bc241a2021c90d137242c465d804284e72b145b6810d0b65091e57a8aed160a2bcc578868b0c5e427a0c5c18b0e02091a0c5c455014a09ec8b2839d05b227f40c5832b064e1c2413e82290efe1c1c2ed807f04e60514283427d814a1c242e882290efe1c1c2e5807f0a0e09ca0c5d16504f60e744fe84210142033c0c5951511be176c3838c2f0d2e1c249824247848e0c941938e91073a0e8c0de845f0031091e22a84cf1d2209f41958707013649dc067839f08e200640e282470eb911c605184710855133e1ce83a30c1a06f44fe801908e31acc80b87d50b9d117e067818b2a2a05cc2ed86a921c1115664583cd06d63a44193839d0eee0e8c20b8019019e062ca8a89fd02e6176c2e887010cb50c861df8692852b0f5c19085ad050b14bc2d741eb9ee6083a0cac1eb16c217c43ee8285160a07ac5b085f10fae210459b8343176a036c5b98c5f17220de4565810d0d560a548ce8d1b092e035404c819507ee1ba214acb9103ae2dcc086834305fa299450d8b831dfe161c7058d91129e255c4e5862d10aa377c435897312d235ec14a8fd083d70a145828c5f172216440f5837906ea117c5658b370bca03845b98195021a1d2427a81451dfd07ae2c8828518be2e440f580751cae11520f5c5911b9e1d541428b0518be2e445c18eff0c4e07ac59b88411d6613c2142c36f0fb20a143ff8b60850b20fc5c8884106de373c5b9857f08e23bfc72b828488e30dbc6e78b730afe210423841eb885e1842080c5fd00aa0404732802103d6028c26790b88c2316443ec8e57107e2e44238921b0c4e2e0c03a845488e3395c6e780050c21115e2b2847102790eee4b9897111ee33ac3958e3900ed0cfe025814506fe0eec21783750c9a373c19f8e4d0006278c5388af515fe2c0c5778aaf0b0219f46e5897312e223dc675859d1956288c03b80df12050cfe025864d06ea10bc0a2837f067e2d1c59e8b4b15de2d042c083cd062a0c9c4dc80d511ee1caa19fc78521a6115c19f8dcb1f6e4a145078bb3090a23dc4dc8e131446240c03b433f8b02434c4b9897111ee33ac4aa87231c42336c6558a2300ee183c548833e8f0b204433e88810ef10eee40881450f360eec33e878515e91e6e408878515d90eee408814507761e16002877386de54e2335cb470be72d043978b4288af2df43a28b7687772bd457f87e90775012e0a286250cd60014466812d1066012c57f8af715ea2bb458287e90cfa0eee4ba8dcb15de459c923419d9b9e0162025c19d009618940a281f916ea2fa42c09513157a03844c989430b39012e0ce81f9028a19ac0968833119a001431285f30776012c22b8b27157624fc0eb87c914fd115e0a286250cd60014466812d03f206742f988330776012c2c087e908ae214455985810d6b1fa45ef8c4488af250c63a8c450fe50eee59b8b83159616041ac8456809719dc33e8b2716fa2aec1ac80e107762de4025886d1196347c37c8b768097075c4a58c81115625c409988630da6012c3b98b3c8777038433e8b2706b2075c5228a8913f61a24343878f0dda0bf47e483bd07761ad42ce894b190221ac4b882e11e0d1ad63e49107091117cea8981f88a772e845a185f3172512165a38e21172d06760fc951316a605145a8866b025a20cc5b08b5b119a2c8c3128785156e0d645a981d70cfa1fa44f98a81147a3b4c2b58567080a239419a89c9021221ac728819d087907e60a2866b025a20cc46680050c4a3bfc26a81f924361e6c2428b2316a62d3c6c88ab6890b3bfc49f86b50a761214592453b86fe1e9c4e288f71a4a2b1429d8ab28f4f052420284768f372bc45578af715da02a457941f9828a1354335812d10663bfc46680050c4a07e457f8af715ea2bb45798b0511ca27144e389cb128a16fc6e586cd020a40ac577460d87460e740de842a8b331e3c2a341f9828a19ac09688331dfe233431281f916462d4c5a88b5b16c223944e389451b96459c59c453b8fd2273c4e289c3138e23dc4e58955128a35f45ff88b707570e14305899f0a7107e60a28625119a04b4335883309aa1ad41bc8eff05fa07e44fd8a89164e2df45b18b8316f60d0c4e784050756320442a8d7d0b3227144e389c91b82272c4a2886b0b7a22dc6e5899f0d96029c29d8fed226e12d22ccc40503fe1c045bc43ab96fa25c46e58e57167907e60a28625119a04b4335883309aa1ad477f81f9129e25c44e183ab0b7e1b3408281c91cca16649198b308b3323946ea43ab964a23945b941f985fa0514335812d106613540fc83ab16e507e617e8145119a04b4335883309aa07e459b83ab8fd225620fcc37f028a1894466812d0cd620cc26a86b5190235f49eb8bff19f6255477f89310fd22aa45da8baf03f20eec2cc860d0756056c459885f1e42287a1d5c3ab1bee1e6a2ccc50f08ca21dc67c84f70ace15043dd908683f32aa453283431902167417e81f9143d14e63cd86cb02b614e42cc46b596ea2ca45b28b9105fa101450e456995e612168108ab888ef2c945768d8d156506be5df88e4828f06bc0a388c6835f2afc2b48b2a828f051c57f875115e9051e24381af028e2c9c3a88b30835f2b142f98aba828f03840eb88cf0b4104b67ee8147035e04b446681450cd60014312847719a612145ba8be915ee2cfc2c082fd29b60bb2242c4850d6a) (ReplayFast.packedGroup 6 0xa7415a82ebaa26319a15ac0f125aa011c0788075175e0ab65c48b1716d61a0c567429d81e2011c03a942f22ce461a068c04701e20bac156883f01a20a0c14e819506de373c27e8b88853b11b41dc428388da12ba138c4a316610346156883f05d60a7414186210c36034433b80f1002a011c03a81670e9209c424f8c390569127e5b0893f17210ad60b38ead25dd09c63a4908b0e1631e497789c51392272c445886b239615fc138428385d60ab441f804701e201d414e8021002a127ca3285090aae155430e80d10baa1cb4118874918f20a0c15a84fd965e02a45ac449f8a4e2d22236c0f105b50ab607880150df203c402382eb00ea202440682ad093e18840aa889d0cee0e9c0b3846c89472ed458c8b6d158a46248b0446d975e2c5c63692ee85d703c400a804700ea487c43a884119ce20343f8889d0bfe307c298852d049a0bac955918685d7339c1758ce718cd0bae38a8a9f0d7d0a7607886ea81532dac0548ac281fb0dbc5e540fb81e2011c03a918681e3011c0b38655053a3414420883f05d646744fc90610bea17c427e880f01fa23243c080fb01e24e4433b8ec326621f0c2518bae81fb195414e82eb20c2492427e880f0a4e46742fa855f013211b407e455f85d6467414e8d050caa13f440790612492149c3c382ab0faa263227ec2eb233a17d432a829d20c24924682884110060aa438e855f272e4e8427e809b0e0a35922afc6552492026407e8e3308db2744a1042a9832e0aa419183ec85d7195414e92d91a36341441f8e1f008e17d41758167175e2e2458b8b6b0f322b0a175c29d1a0a2104597429d8caa19345978655053a17d42d58d1b01ee11b45ca8ba920ce0a742fa8d1b01da261a14ec2d3107e2e240238baf0caa193414e816705d651642ed85f116d63cb434186d10ab34bc44b742eb8caa4fd20f2c10d066903f607e896328ad059e0f28047236205140b385f50be20bac86145159fae2e7a0b3c1e5008e45ac8d8894d000a05142d58d1b22aa059c04c846d1d7212be5d48643172911b624e88c9221d0bae0f28047236205148b5894d000a4fd40f28047236205148b5870505a620fc4a685db0e7a011c0b78c0d13a23b0c35f90b30b750b4e023894d028a279c40685f5221a1ca461941e590c21a6c169883303ca0d3c1759115064a11b433b895b0a7e00143e48afd165e2dac28a8ac328b21f5c257850116b217c479645158d360b4c4198ba918163f744d542eb90c21a6c169883303ca0d3c4ad8ba90a7e00143e583f708420c9423686f916f62bf45978b950686117c60582ea88bf2dac561845f28b50d3e4168d35069e108c00c45019c0e1b42257c833215d0b4e7678bac83cb1a6c4308005106614fc5cf850103ca07e425986a52539079634d8b9f10c220cc2808b590a7e001457e8ba90e762b842af8559205239141698ac307ee108c21081e50032145425785530bc201e45b5455f8d362e7c43088330a022d6429f8b2f16f600144db8b6b208a25d2280c69b175220cc6268fd685a7218434d8833173e14045d4882d1056157ca25801905a626c4884932a936327d42bb8173074114fe4198fa71ce2106c299853e8a03218434d883313622e7c28081f923322e524dbc8610d3620cc23686270cf23f7410049b19b4e26be884873f0f0227c20fcc97d050207e4884469b8d362eba4d6c83f050126ae5a289a38ea62b824cec2fd062f0d5c18b499b9bc2345a0a3c6270cfa051a4ccc2fd190d1b1620686c4932b242c7984887910e02e24c9cde100ed21465918851156526465d98b3515922e3c4318b4a93171e8c3d28018931302e444386108cb7196c4e344bb804600842f284bb0b9a17440e18e4e93032cb45608b7917422d5c5c388eb1686257c31383ca85072bdc17e827f20f2333c14143cb8796218a13fc3fb04fe2bb24bec6f9033a25f434e951300ce1bec06d801512e90676a8983e706de06724bec0db1d3925ee6698833032925d659787fd17122b0c5bd8afd0b02189c6fc9021190219f44b88baf0da620cc6698f2c92d727144b4c8f716b22e245618b7b1bf22bf24afcac116f22e1c7b78afa92b720cc148493f9fca2c7a098c8a5026124c617f888e92532b643458ae88c23202c71986108efb1df45a848eb96f216045ab48df95b2160456a48cf956e160455d48cd90c22562342c749161a2d9455c8af3164a1a1462248cb96ce03fc2c38b76918f161c5bd474d8c4e24a200dc74d0422006c59f48ad95ea160457848a7962e2b843538ac291032bd40a48af281a7034c04d461993161862438c82b038a20a2430cb170fda2dea3f9d4db172915d639985748f772cbc5c488e516f51e9e1b783268f372da43458b7889e713cc5bb4785960a2abc5768af515d62bcc345838e8eff20ec72947778e022b823aec82d083e0062392c7e519d625543fc860f074e05541d0472387fe01247b5828a89af203426b880a88eb0aec5ca413d8aca04f44fa84748dd321845c646ab95e63c2c341804716091a9e08683511b0a36ac78b46a59066302a34bc6791b591a4e43885cc8cb7251496745cba5ae2c5a0b8c17116410fae41f84750b960fac464461190123dd4405460d8dfe089a2e5c80b101a1e0439243258d4a0c9227ac60710c513c641984cf905a20aca2584718abe136a22fcdab1c15115633c838e864b)) (q (ReplayFast.packedGroup 6 0x340459043e196be2d445858ab7164633a45a943238d161014592428395ce2b5485d8ad883ff07fc5da427397422c545bc8adf15822cb45c382e70e45099633e8b7883ff09cc5be414fa546327c6bc8b22826f302c07ac711109501d667f8ebf1639016e2da86c30cf20f848b84003828e2e841328b47026e2d6c00a8b7d000617a42fd8b6d1716189c33c8da1242a2e5a001c05b176a000c0a38137002a2df45ad8265168e2e840a78841107e2cc487a8b8b084a23943a68b6d138a121c03a8dc1172e2bfc0ce80f518b1053e02d8bb5026e2d6c0a3801516fa16045d087e106820de41b8837715c62cc411b828280b7364c001c147026e00545be8265168e2e840a7894f00062db42568cbd03ee0c8c5da400380c62bfc001951306ee0bf402d414f9902051c09b801516fa2d6c5d9862f0b02049454e8a0f03fd016e0a38ba104ca04dc5ad801516fa2ecc1f98b3115c610cc57f8371069608dc02d8581029e3ad4027414f828e04dc00a8b7d16b618bc0928a9d141e03540c18665029d10ce317858105fa0bc67fe8d1683ff060c2ce407585fa2ed45be80750cfa2b8c0ff834505e11096345854d0291102e0828e40880f03dc32b85ac826f09947628147026d0fce5d987e521a20f860238b7c855b18ac45842658e22459c571814717420f845988265055a011c5be87e50bfa50bc6638aff17160efc17e862b1ada345c06a89b91e1e3ecc5ad42ad95c6051c5d0823716620d2c1328a9d14b2283c5da90f5055a0fa621289a887c31cd45cb422186960bf41104323998e2e2a156d42f15fd09961328b6d055a018c57f42ad976609945b69513061e302c41994bb05fa2ecc605883f171620cc5da8147055a2df433e87e904ca2db4a898ae316620d5c5da8ba121ea4e0c178cdc318010ab62fe8015233a098c24b910c84cb2ecc2fe82650fad0a0e57f82fd0fd23bac82f4265828e0a0c57f8265002a2df42da9189106620fc5da91710fd22f7c9c142838b6a2cc407a884f163220cc41f8bb522e22e344e28dc1028e2e848b3946084cb16d4132830f028e0a0c7598fc517520a7614983db056e1cfc4044293901a19a4454428396620d0c17e81470b6a17f4419883f176a43d48b88a1d16fa346c8ce826301aa125c1d3910d06322c6447185b71879099659885fd028e2e8475c8c6b0d4a30dc57190f5176a45c411b92e303fd098e2fa80d10caa346c07b93da845b101420542218422088208bc8dd022e44b2110c293077e3a7a10fc6fb01a1073668b88ff0c4a407a0a3c701175101d6a89821f061e2d6c5da86c3158a03840a390191766434497b8221168e07345be80751632101c17f82cc839b2964507867d1bf2250c64088f718ea25c44dc86cd00ee07341e2866c8443087c6e7414796b62b141878bb50d862cc4a738a5b028a2ecc5be897d1b9e051a10fcbb50d860c3c1bc8375158a2cc410f833316b6539c0a288b516f9087e5da86c322e22db408690d70669079e88085ab0b5a455424b87aa832b1ce48e241518de605445f9416b9be2261a078c09d01e217c41dc40fb95da101458240f1813a1f741ba80d118fe3b1402387c510ba527c32593f2813b02741bc8e5701f602741bc902d008e03440b3884b1cf603c207dc09d2a26027438880d1013a3d040b380f1975a2e545d4941d0f622d6204ec09d008e01d4068816701e2467c5618bad16b2422c57e80e1165e0d6432840f18dd600541ba80f1218e03ec0b5819504ce1b6402c80190d5a21b20cac375003e027400a822d00f6040c6e780590992425400c40fb813a011c03a80d102ce03ea0b5c0f106ea1bac00f809d002a034435484c710da249c8eb805904ce510c11640f186ea1bac00f809d002a011c03a80d102ce0bc4673884501f6373c0788baf00b22eb400c913304c61aa42ea91d70462041430e8625241e26e46e090a9162d03c635680f081f703ec9c38bac81e30084051816a813b00544c3836f18fe35cc023807501a2027436e86e5108a46a430e409d808e2ebc078801f013a0dcc06a80d1233e0dbc02380750772373c0ca88f716b250749a9419593722714939932922ed027606880471ae6212c04e919f06de01d40b383a70646114407d8dcf175e01645d682650fee08c44dc89b31b8223e458b8d51215205546fd40fb975e47ec07d409d81e2005463f8d7301a21e0c8cf836f008e01d40b3917b0d8e0ca41d380d52a2a065c1f98081108a027436c844308a6016426f84e31b9e13840ca80fb0cee45dc0e387f7003226e427c88f70a6a1584312878d044210cc341840d161906565b08b9116e6359c5dd40fba61649ca078c36f18fe35cc02380d100fe087c8bd83e1054a212c13385f700b1034606885ef08da03c41f48283043e45ea078c1e7053a0344327862501e203ec156804700ea539c5b08b3717222b2c0ca8b4d160a01aca7042ad808e03c403a8b17055a079c068864f053a011c0788075247e11665c48ac316b206b457e42ad83ce2cba07dc0d10c9e03ea0f3c29d01a2196432785ef01e2011c03a8875108217fc1538ce7036e0dac8ec41b788c211640db81e6853b0a7406885ef01e2005415683e9236e261a156c0d10c9e03c40238075230e544c5d78b5916d615fc156429d81a2193c02380f100ea4752068c0d1053a0ad641f9028853b03c400a86f901a2) (q (ReplayFast.packedGroup 6 0x2bb41bd8acd155e02dc121caef0ea62bfa09ac56d0a0102de68387dd0fb22bc42f285f715e62bdc15486ab160a1f7c4198b0280fb165c57d406996fa14b46fc8afe806710042f087c3187600cc36b865d0cc230bc890813506ca16ba019c7c3187620fc422840100b2178403c89f90bae035404c884d08de128403e807f0b82223479d92771a4e30bc331869521aa19dc89987590e02090c13f919f04c201a405b83a10712422c42792ef138a270c4738ceb00662c0c7c88b34909f2eec7948b048eb327e4426846f0bae10043e184a100fa3cec93b8c3b108a30bc1bd8758909b10042eb85e120da174435190de90731cbc4ec4803a1be51e425085ae8f87178463f8c668803018c20046ef8dde2dea33ac1e3173d100633a80672a2610048bc87178e022eb2200c0790bc219d467280670fba000ca8984010e2e0d043e191730fc31c045d747c38e5e1f0c71147cb8e022bf23e1c4010daa3bec2e446d585fa1b5238bc341173a2be45958b9b0c8e1b563f18405134a2f6a200d19f0e0210043b58add0e762e4a33ac5e11d721be47e946658e762e7a2bad2db103d10ce31a887a87e7161c53543eb8ed6327a157c677071d01e6663883900f235cc1f985f718cd01e61f98079055e1c041f583f7102217842f687550bee17ec41c84332116059c9908ce704fe29ac5b54433855e1c042fd8ac287e71be4157c079071220442f085ed0eaa17dc2fd86c3055e2cec5a78ab90e2e0fcc57980e108663d3c6654433890e324449843f38bc20abc2fb8b3b10722da46b983258e822b5a174c62f18c90abe1748b9f0df60aba174c2af00f20e241f583f7102217842f687550bee17ec41c86fb060a15d45618957021a377c19c82e906a2339c57042e99ab638c41f98d7315d90abe2f08079071220442f687550bee17ec02382af16822e4c55f84ad060a352c4a78957119a377c6ad82e916550abe2f08079071220442f687550bee17ec02382af2a6217dc82e42afa18a0abc182947e855f4a4c5b6407987d6108c210801910720c944148553055e19d41fb85f70bf617b42f0843316da2e845ad8ac5168e1d0403c8e2915c510ce33a82af08661ce45cf44338bee0abc5a243eb8bc217b42fb85fb107210cc3e183eb0cea20b436a86651ae63f4a332c82d0cee2d643328afd175a2b0c40683a70f5919964088755098e253c6408b59008e2bf4561874b1a490fae21985ed0bee17ec41c87cb07d61f843328389008e24045bd8fd715f62d5c5378ac08fe30d141a88aae86bb2dec5ac8ac315fa2b841ae8a6e8fc31f2c21985f710722d146b989a28aeb2d146cc8ac2804f18bc01343eb88662eb43f08433102217842f687550bee17ec41c8047105a19dc36a880d074e2d6498683eb1c92232c2ba8b2e8fc319942198b9e8ccb20e433247cb88662ea23e1c4331789199688a86648ceb20e41a7867506491eae05a8aec8ab3156436641838c5e060a0fbc1f716d51e662978a8a8f172f343fc478782de034a3c1ce0b10b51e061928828808b011456146ad9a561cb2354c6ad0d52006239ec0c70e53370c4344657916629ea0ddc0e10cad00863ce8388803f00840dd801e80434a9c0dd80208e471a3c204881888af20fc22b47158bca334c26188450d26348402b44c18be2126c27584ef098215ea385cdf71c151bce20181cb08791bae64b81fb0dcf1c2404d46e58ada075c28046dd8e0203421c4c389149d1b6638080f08d33130c92e46978cfa37f434c460d8c4e1a5a2bdc49b27ee15ec38e807f0c191b1e37e809a8d7f37dc10746af862a378443145658cc616ba098c1311371139633c8d8f041d101e14984e50ac90fb60fd949f0c964b9a154d0d70f150a9633c862f1d960c52133cedb0df650fa131c5f5080e0de406882630caa467468d92eb05520fb415286fb04ce0154539469b92ca005234ccf010cfa14c2342c5e518fe015c6698dd109861a4c370906c801b33e460d860b08ca16043f2860f0c1600340ad808f09ed19b62048e3e8cd31a2463d41839902060c0274665864a20b232fc7030e0a49da32cc8331055195e32f859c867f1b0c19f43e986860fa2328c8110d09190e4088976829f1fbc0a744bd8b2212f212dc25b162918ee4089382898f16d4263461b902221322ffc6831e7d11361ab844c884f0d0c21340c7860a031a190c359064117be3f3869884a305a45f7417399620342079c25101a1026e079809a82c7058c04d416982d2026a076c0ed013503ae075809a82df05bc04d40cf819e026a05dc0bb013500860108172823f008408f401f803e05ca08ec01f023917563578b268b6f2e045c7867916e1137e00184de8abf19e42b690690da218ac270454d8a9a2df22aac62b106915365bc8739167914c640a92b323a514b60018ac48a4f18bc2274509a70a2eea27eca0f14b22a745d98bb500062bfc56290f5166218ec5ad44f9964e160459144e387b2473401c441f9076120c414882d0f46107c01c44e1971e2cd40eb8ac889bf1b9c59844c9967e2cf455a8b210c5624aa263d2970b7e348c0868ab4895f127c6e089cb2516348c37b44a387f233a224fce6d15660d44568446d97662e2c58c8ac5166249fc6748b7c88c3399c5ab445196e22da462e8b0c855f20e4219842308420aba219c839105a20ac3d2832487e72cb45928ab315a2) (ReplayFast.packedGroup 6 0x26cc48980790b6a0fc421082cf0cee0e940aa92a7070a174480e85e5243906360548ba909861be41758109a27a2afa054c62b1752059c024cafd165e345c1ac89bb137a2514435878d077e075c89c843f07ee1efc41886770d9d010e67085db052a176c2e085af0e320caa013d4df0091006e5d4802700362d647628ae10e8e04245ca401b80861f7400d8bad0b2202a40138043031a0c3c8e3814516f618bc570816706ee2cbc979844c831b3a9c57e41098df2477a054c02706f21f74021c02723be17f45a287450571009e00d8bad23be059c0548b89031a2d640e5802715c231fc2fb85e10df22e54078874b0f61009e0548b89039650a45978ac306c606345ac801b175a2a645058a550f2a1e5c0b392f300863704013890b121233ac63a8cbb06a64bbc084863317e10426347810916f63c5c1b24027a3be02a45c481cb28522cbc0b387970f2a29545058a9900362eb4561818d16b24bcc0218dc11d1223dc1b182e70de63c940e890b107122fc40a2876f0c822dec84f80270d162d1410cc68516d5010e1b182e7121a010c3798bce839706345ac80a917122b0c00d8bad0f2a1e5c57e81cb0c5e2dec0a28389270e0864597884519ce471a10cc2ff01c20d641718f2910aa242c10c41cb831a2d645618afd01c2006c5d68a99141629540e580a9171221143eb80a917122bf4181824923be17dc37c9320860706345ac8ac301c202a45c4801b175a0c0c22f8b2f098321143ec445f81c2059c1df8e1686072b8400d8bad1532282c52a8375039723fc597418d81522e244088ac300362eb454c8a0b14aa059c75485ed165e1f741a0818d03962bf499f89bd10d6101447f8e19024e44e20e5c0a9171217b43ee836f15c213040548b890bda1f741b78ae104ea0a020c6d1df01522e242f687dd06823aa459785911586006c5d687950f2e059c0e5836f25e62b841738303121624246758c7525de19dc0c6855908be18ce1e087711cf115661e186f92355117e54c8a0b0e4619120c6c76f0c6639e45bd818d1c5d0c0e85881d10de62fc43198b7b0a0621720e5c62501522e242f687dd06823aa45978ac300362eb43ca879715fa0c0c4de886b08be2dec31981cb0c6a2fc420290b0839710240e5913888bf527c9f9885c84331ee43b78771043207440e58bf08607006c5d687b51d5d02a600d8bad0f2a1e5c0b3845f15fa02a44b8896f19d631d474586c10f6a1fd431e8e8717e102a600d8bad08be2bf456186c30f2a1e5c0b380a916b25074070866905fa0d1c1f18303078e0f143b78bf086072074794836516f502a622f80a915c2015c18184c18e8e2e52181cae10d86477c26082808153204456180a9165e1b0c00d8bad23be0dd41998d0716d63cb4181865b1d99117e561801b175a477c22f8f2d05022b842ac8f9516f6196e37c80f08ab3204456180a9165e117c1408ae10d8625cc4b789cb18ea15641998b6b0d06382c9398b7b1c9a03c22acca990f2e29543ca801b175a059c56180a9165e117c1b5828115c225bc63a8e87110625c467587dd061e1b0c5058b59283a18047b2833f0711117e0548b2f06d61f74361801b175a059c2f285f116d62d64a0e857f08be0c344b8445f8d060c0c36687b71e6a26e470642818ea62d12054c6c300362eb4408842f109602a457087d725e60aa488c8b6b121e334c36389451e5a19ca054c81100361b0c217884b175a35cc57e8a5b16b230ec1548b6a8037034400d8b2f01524e9c5c48281158620443dd92f313920aa44358b6b22320ccc5704281a3be02a47628ae103cb1d1c15c40a980362cbc0688b7b0f2a1e5c0b38b5901520ad45c481e516d6189c33e8581153229543dd92f3138a270c4e3874d0b66272c4aa89450a2622dc08889330c1507965ac80d116f6477c05482b51712189c33e801b022e196c3dd40a981a22dec5ac801b165e059c054883f1712516433e86270ab102a656180d116f62d642c0801b165e059c22f8b6b0d1602a45c48c5f050235cc0f28afc85032dac1408005114d0a068e382812641117e3eb80d116f617846698b89168a19f43a88b9512fa268a00dc0d116f6477c42090190b46339c1a0837715fa2b8456182fd08be2d644668b6b19ca1c5400d82b8919b1604345844f114e1894326445f908220442d18afd05fa40641bb834119ce03445bd93a718762e2477f8b6b08be161c1fb8807114d232e2968b7d171611745b648c9919236bc57e83a925ad23265c48ae123f22b0a242c627090922d62968b7d17162db457f845d88ba382a458cafd15c22dec1a282fd08bd22a62c3834705fa29aa153caf5155e382c6d58c08836f1cfc4fa82a7036d227e5ac8b7b0c1a2daa43ac0d5269d21b603c8bae90c317b482847238e462fc242dcb270c562cd2427d347174d1abe5ca8ecd16f61abc5974221965a294454a8a0725f20882012c83f004921361da8f268f8715b47ca46c78bb617848ed85e10bb61b1a3acd1db0d8f412c38080348d2b1a548b2861d0c42155c00c469582da3042330c0990c2919765618b89168a2bf44cd8862844b0ca4112889f064d139e33c868309cd09be073800b04dd15ee24d85f109de13ac2a7857a89331264596418d828a2174325949f19121c140c680ce8b831bfc3634597905220ac21083d8816f02dc58043a18f3a0d960a28388816f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3c57086f90cca000a167cc5f0df6059c00d8b8912d227144098814830f271c4a289c5139623dc6be8cfb133e22dc5ff818716350a2e62f879c82e708940b983a0844b001437d86f90b46050400d83890fd6493435d40f78b5a16ac07b85e3092503e607c822484af0e2403a83b507c508161b5884a83cb176c89085d10386200a0e8c0ed0b5905063f08db0825b1a2c59340f590722b72054c9e70029010e62680f5189a341c425836b06ea015c2bd401f893633840a085dc801b006c436800d003e2daa006c0a9025a0034021837919de2e24597804715863b340e84043808600340238b89025a341c82581e522ce080433c81d1157507960068cef165d00365708ba903ca00320e8c047106a2dea052c0a50142136c1f8412d8f1a003400f8043175a07440548c271b26196441985f1038a1f6426d80a50ab6441438185510e0a0914677825701de13a40968e43094906ce3fd8592826b2cec5b88b4f128e2d9a021c01f16d6010c3c68ba9001a007c05481b3175a2e245a2878d1752003402180a9008e0a2c597813516f6011c0b386790c5641a44b98971139633ac4aa85bf0b7a063418a860f020a129c0aa872d0df21c0c1028af901d6034a09ac28b00861e345d4800d003e02a40d98047026a13241678b2716522acc385855e859f2ea414580430152011c00f878d001a06cc1678135971e2d2c2db8ac909c204d2167c0a9008e2dec0548047171219e431582008517007c0548047118e2daa0d9c04702ce1f446138d930cb220cc33b83f7038a1f6426d8341014a156c077872d0e0a001411882451fba180408c81b30f9a0cdc47a894505160ae62c3829596762ae41988b24851736dc55d8331164d06ce08c860116d60a2c0d98db70dca2c9a145cab3155e0bf477589a88367117457686e515dd04665b28b7515ee22a455e4043808633bc054404385ca003200fc01b003e0a2c006801f02320ddc38a81d106ea0dac00d878d03662ebc021877f265a0d741c44119803e006c08c428b987620ec5d741d18df2003208cc119175d007e00686f9003d072e4dd8945165e2d145c488631585007e00f87dd0bca0ee2054c01b175d013e64088f712e226e43fa89908093176c70f87990b5d011662a8e150cbe1b5c2eb40439b2620cc613865910e234dc2e386ac803f00345d4801b02ce2ebc597804700f22dec5c4801f06f20dc42f48ae115fa364c5d68ecd008a519c226401f9752006c5d7807917122cbc006878d02ce2b0c0218afd00922eb432c895b003e0fdc04a838880932b0c5c480471d9a0122021cac31752006c5d780791712011c597800d0f1a0dbc57082e7003e0a2c1fb86590df22eb434286af1689007e00d8baf00f22e240238b7b001a2ea4485890f19d6251400f8bad062a0ae200fc01b175e01e43c68833184e334c33b8db8801b2ea400d878d109e01e40068bad1066309c32c87d907ee2e7c00f80431876165c1ec8389083a2cbc464836f08b1010e00f801b109e1e340068bad0cb20fdc41987d900f22e240238b6b0086168c1ba88b08087007c00d884f008e2dec3c6800d175a309c33b88330fae01e45c48b2f008617c45ac86270401010e00d884f00f2007c3fe804716f6161c561878d001a2eb4613867717123cb4280401f973e006c5d4884f001a2eb441987d700f22e2402385e90bea007a006cb9f0036213c00680431842006c5d4884f008e01e45c4800d008602a40e59167009e2d120e5c00d28a102a66d98ec106f25132006cba90036213c03c8b89008e3b343c681670efe00340248ac3015236cc1bc81e28153059c3c6801b1752213c3bf80791712011c766800d00922b0c0f180a922ce2d12054c78d00362ea4427877f008e00340f1816700f22e2476680491586013ea89889e801b006c5d4884f00f22e24023800d15860dc40318db30fba007e44f8c0e801b1e3400d8ba9109e1dfc597804716f601e45c48ecd02ce04940068863168a013c2f887ff0fba015c41a8b6b08fe1a4c00f8295097e437400c404f83ae011c3c686d30d9a1efc3db86771f3e20c44de83f710d60d3421e404397522b0c00d884f008e01e4766800d1712010c5978863168a059c1c48e2f009e2bf4054908523b902a63ff85ca809f2b0c02183890036213c023807917122cbc5bd835928ce33a2021c01b109e011c5bd807917123b343c681670efe20ec66b8389270e2bf48458e01068e0f8c4dc80e113961e0a006c01b109e01e40238ecd0f1a25c4675800d0efe335c907400d8036213c03c8b8912f221ac5618b2f001a39741c4400d9752006c42780791712011c766879312e625c46758b7b062a2e545978167031a2bf405487710ede255447b8a9914161e441bf81cb16d6010c5ac85811976013c2cd8bf110ee19fc00641cb808e2dec33c82008153059c3fa401f803e17943ee8ba9008e01e43c6859710662eb47668b89173e078c3c6877f02ce544c1b780491585007e359878d0b2e209433b8ba9008e01e44198bad1d9a1dfc597847f02ce02a46318ce10bb6174400f8295173e078ca89865c831b3b3468b401f808e0e7c4a0801f254e11cc52f40a9968a2ea403c8b89165e011c0b38c771b961d144b88b9519d62e7c68b87f903c62bf41d3948a808b059c57e862b1a2e02a43c68703031a1cb410281cb07b201120e5c9bb128a) (ReplayFast.packedGroup 6 0x2362e588fb10aa33ac3f383b50fde0bfc02380cb1c8e1fe428e848306b6315c61a83190c520a5c42f887f1166236c28485d5057a02fc046847f02b9023604683fd204a4e32284cceb0fce0ed406587f910aa120c1ad86290b960bfc62b8e470a3a30d414b887f11b623ec28482bd8fce0ed417f838d24a20af481245098fce33ac0658e4710aa0e04241835b186a0a5c1da87f90c520bfc62b851d0b961644361864508ff18244ac435b9c8e0d6c23f8b30890733ac1bb8e47176210763b58b9881970ddc0658381107a10743508bab105e142220ec04706ee032c5bf8b6f0b0e1562065c3810906032c41e841d26961e8c00c4509907a405c9a5801881970e0442a83b505fe1f9c6758349063203540238ba923561fe437785090195120e42a83b505fe1f9c6758349186a315c02385cb11f6120c5d48b7b14aa391c3fc86c10a3a18a443d84c189822562241c381107a120a2c7c76b16a913265aa862f16ed1076415841d0f011306304858f03e649421c0c3b519d61f9c3fc80470702299c37d8ecc8703011c67583b506fe391c3b584c086ef13240cb8ceb1c8e0d5c03c83770ed62e141c08b768a9b0d5c0d38ceb076a15345c1807716c115361ab8ceb0fde01e42f54357832e069c02383568993065c0d38357973a33ac9318bb4832f069c2648ceb1c0215341da81a706ae065c03c8b750fa21fbc2b985db0bea36dc3d08abb0dbe2c9c41d8ce715b21d0437c8b788a9b0ed43f381a706ae065c03c87ef05fe32742b9862b0bb62d942c38958832f33ac64087ef1706065c2f685e10bf62d8431788c089832e2c52b8b7c86ef2e2c1c08b7c86af215467587e7076a0bfc3ee83410ff20c6431280d50df21bec2d680150ddd069e1bb81a71d520d5c6758b311c8e11fe3b5823c85db0c3c3f8904284db0d1c96d8f08834f172c47d885519d61f9c1da837f1c8e1fe428e81a724c62a8c5c5852d141e295c31f887f10be236c4598d51081a0d1c9c68c3501ae4094046815c834f0d5c0d3823d85122caa0d3c2ed08fe069c37d837719d61f9c1da87ef10221fe4312837f14ae010c2a682ff10aa391c3b485c70b6223ec6a8815522a9069e67587e7076a20443fc863f06fe295c2e588fb1726280c5cb94af0d823d9460d88d3076a0dfc9368d51081a27140d3938d1b8242a411d823d04d911fe3f7881106ee0c3c32d86f9081a0144474811b14221ca45b3437799d611fc00a8377098219040ef865b8df22e12320c37719d6498c3f792f71c01130623f8ceb09823a5400a4633868e039a1bbc47f002a0ddc74a837719d613069318b5a86ef190423f801510aa13041da82ff06820dd41bb83190c66038437c8abe8c8311fc1ab8ceb0c82498c598464191aa0052319c3b505fe0c6461a830f148e3d0c885447f86ae2154675847f16a22c9c3198f41109a2aea319c7ef0bd715cc700447f86ae33ac3f383b5061e0dfc23f8b2310221fbc3fc920b218e15ca23fcceb076a01da1c1c7dd0b5a0d0473a435799d6416447d83ff070605ec757851d271a0bfc7c085cb10aa1f9c1da8357005602fc43f887b10ee230c46d8895183611fc3038bdd0bd635a41ac852701cd17ae0f985eb0429181e5ad82e30a5917ae82c817b07fe0c3c1bf824925523c548128909011a1e5c63a815d0c0e206a23fcceb1d5e416428e88fb07fe0e0c0bd82ff1f02172c1da87e710aa4e341ab802b10f6225443f88c310ee02fc06a86250b22387c0738359186a07cc03982150ed629643a78b6c86af0c6418e835706b200b40f9852d10fe2f7423f45dd81aa109a2e5ca9d19d6391c3b58a990df62a422e3c0d5063a082438e85b78df64b622acc2ff0fce2562293c59512b1142624d85eb0b5d14168809361053e27f461744f3892238942d744e182de0e8a264c0471ecd12f637c8034894b159c33d86ca823b385462a81c30239124e6408ceb19661f249eb447f9186085222ecbb9176a3d9c3a18b9c88b34fe4404428390be21ec459885708ca29ea0cbd0d50f521fe45dd41618336065c0b0850501a509c632587ce83ff05bc31093dd0d29050600d866e8247048c22c942f0d0a05040ff814504e1050622c814105060c8e380801a85071164175942f0d0a048c03a814108ba0c8c167828315aa1d1c5aa412d964a04b498a42cf902a0b3c40b4283938a270c4e58ceb08be1dac3a3828288bf13cc55f8d8716cd0c8e0a0845d093e01d40a283890e921aec4e189c919d621ac19183eb075e084a22ec075166a2b242848b71102e04344e2897f1b822e046ad836488b30bac21ec43d087f3e64571443d85d60b5e16b82eb0e5e1cec56e43b989e61cbc3cd412382460ee21f8c72f0ed6311c51143e3aa6e1de41d0867d02a50ee617585a306d6373c1dc87dd0bfa0f8c00a926f1ed2135477f856f2a6e36144a78c81097a1c2443a43e386d6373c38083b880eb43540a280748773050400d82eb0b460ee40a2838907c645dc1f890aa87c7050400d816707c6270c5d683f199d6467c0b3943a87c720540a043b982820bac8cf801b02ce3bfc2b98de917590e865be867d171501a60348b8a86bb14b45ad8b7d0a4e2db219bd08b25bd0cc6847843886473bec00a4303958a2cc46ad8b6c85d71bec37c867517510b3e19186ec83ff43d40ff422595a22cb47f58f3c82e7050411281730df6)) (q (ReplayFast.packedGroup 6 0x2b4058908709ca25cc53e88f7139617f402a810709ba164a080ca6903762a040458aa504de2a8406e8015151218bc0618a6d06f2020c042805f010e01740308f6301922a1405680b100f22a340f4908709ca25cc53e821d139617f463f883b020103de041808500be021c02e806101ba3d8c1378aa10e72341c53e408b81ba09bc55080c314da04cc0ef8a8901e6034432a808b14d21a6c2fa82631a3603dc0f9c70901d9022e0648a8504de2a840ef8a8902660344045883f151a03cc53c82a90621077e09980c9150a020c042805f010e017403080dd1ec609bc55081df155201e44198a8d189a29f435f81f283bf077c534813304de2a8454e80c9150a020c042805f010e017403080dd1ec6030c53687e912da1a2c53e85f11a4231fc0868a79066a29c20efc133037709bc55080c31d8a29b2099c26f15422a74041808500be021c02e806101ba3d8c061813314f221040dd8739043906ee1378aa1026629e406e80151512032426a8a9d150a02b4058818503532a340f48500830b03245428083010a017c043805d00c203747b1826f1542030c53680790a862aa44b68a7c826709bc5508083010a017c043805d00c204cc538818503522a320c2ca8101922a140c2826f1542037400a8a890c4e20d20c2c26f154204cc5388005085e037400a8a8915022a740648a850106021402f808700ba01847b180c3015a061454686270c1a1a5c0ef821c826710bc1378aa101ba00545448a81153a020c042805f010e01740308f6301922a140618a6d01620c3c09980e114d206141bc8a8d03d2421c306897314fa272c080c70f020104ce1378aa101ba005454480c909aa2a0454e8a85016204cc0c28a8d0c4e0f94843418584de2a8406e801515122a040648a850106021402f808700ba01847b180c300f220fc554821d080a1092099c26f1542037400a8a8901922a14041808500be021c02e80611ec602ac0568359037604cc54688a100f231d42cc8aa88193020c042805f010e017403080dd04de2a840618a6d015a0af453c829706820dbc1bc8a7114d2032455280db150200540708a89084e06ec53a8a8d004a2fc2064c0c314da09bc550829706de29c417e837914d20d0415e8a79077e0614486890b11ce33ac18c82e301aa2a0470f86250ff241640644313918a1cbc54e42bd818629b41378aa106ea0a5e54e826f1542020c042805f010e017403080dd1ec6373c39c8a7c84df017c0308083010a021c02e826f010e0214041806100ba017c54e86f90e6e3d8a146c007180909be4628743153907ce5468679250907a633c86830621077e4198aa8837702ac0568a810b02189c0dd41a988ae2fc20c2c3bf1a5d05ee2c083ba81bb021c042808300c2017402f870117e1032e24885aa81931f9418840c384922a743a382eb1521023652285471481022e14e8d0480e73d9c5ce8bb5175e1c04642400b8bbe1a62003c08d000e002c5da4007890633ac3f383b500e6002c42a82ff061e2964061808b17160324659800706263d4a064c00b061e33ac72387e7076a1fe428e8073052e00b42e5885505fe19140c28f528117002c1878ceb1c8e1f9c1da87f90a3a01cc14b808b024a00b42e588fb10aa0bfc0ef8e8b10be21fc44b88db04de3d4a045c00b06ee21541da82ff1762296456280c306c2022c06b8ceb1c8e1f9c1da87f90a3a01cc14b802d0016172c47d885505fe0d8406e885f10fe19140ab88b311b637d41068d111342057463a8e84800f1f9c17f85cb00e600b467583b50ff2391c28e8959052e21fc46d86c311f6215418c85950c8a030c30480071a21030e0398ceb1c8e0a5c3f383b50ff2147401685cb019610ca039c85505fe0ed418e802b0016172c67587e71c8e1fe428e818500e61c340ab8855076a35a41a48ceb06ee0bfc47d8f81011a10345dc407390aa0bfc1da831d19d61f9c3fc8185005635a42ac8595018618cc67587e7076a1fe4723851d011a172c47d82ff1122225c60d885f15460a347c08b9d07221044304815c80170ddc2e588fb10aa33ac3f383b505fe391c3fc86c10a3a1dac005859100e618d40648d69063a00ac42f887f112e236c13783611731032603988fb19d60ed43f386c10ff2391c28e85cb0c6a00b443f88db057a182479140738016164467587e7076a02343fc8e470a3a1b042e58855061e01cc1fe802d019209241af879d0c521b0c32240c980e60ff46758e470ed61f9c1da87f90d8223ec0bd407399d60ddc20e8e46801733ac1bb800b011a2d743f38cb317720d6c1da87f910aa0bfc03980c90a4e0c72005c35b19d60234723876b0fce1b041da87f911f60ff40058b6100e605ee064817b24a20af40f984b711ad03260168ceb1c8e1dac3f383b50ff2147436085cb11f60bfc42f887f1166230c46d8959042a0af406481a880170ff40168ceb1c8e1dac3f383b50ff2147436085cb11f6215417f8cb303d221fc60d88d311860af423f831906be085400581a983e606a223fcceb0fce0ed43fc82ff0a4d0ff667587e7076a1fe4723851d0d82172c47d885505fe35a418e83610056061442f887f112e236c293826e86b733ac3f383b506ee1fe4723851d0d82172c47d885505fe181403b86350e3627cc51e885f10fe21ec44b88db019635a418e836104dd032e67587e7076a1fe447d82ff0981) (ReplayFast.packedGroup 6 0x2b320e2c49b0a6614ac12c901a82db4ee458241618e0200345d540a1a5e63f7a011c0a102da058401182510b76071423c862283a71aa40e9912084a31c1c0b0424d8be2319a103cdbb0fe905860b681610c3a09c49bf829f0832011c12682070382145438480d30e02169407685cf05c61172126c16d02c2187432a937f008e0a7c20c820704e2070438480d30b4a1f120b0c207038a070c9b081610499081e05182b1038a05b41d2820704a1145628a86fd0a4d05860b6839f053e13fc97a81610101149e37f86fb04a1146637d91548a2b071405186fb0dfa0ac2270c6fd0dfe1382284c16f0c41140659582a9170900762fa8abd05fa18ac00e44ed85fa00762c38a1d12b2222c20a894f12e2270c705801c88d3255467585730fea1fe4307860b0ee21dbc0bc84690a8201b404344e78dee2da2110c22116750d861b088b2877b0ef43d744e595e6161c57a4337866e0e22192cb69064a2cea23fc95d13722714307860b1e1211fa26ec54302451366202810d194616cc57a442580e610143c289a71576109455a41bb83762e4a264cad712522b345568ad31c6236ac9db44c193ee2dc42488af287732da45bc8ac1021a25fa0abc56f0d160ee45be405580aa055a141c0551e6d00ee01d80550505061e01d8186830701540c143e9807601541f441cd807601540e643ad80aa0eb225bc03b0d71024e01d80550125124601d805511fd120e01d805509d911fe02a851888bf015401d894882eb00ec02a817488af00ec6ae445580aa26d2219c03b126d004601d8010884f00ec02a8f7c883b00ec02a8720882300ec02a891087fb00ec02a8e9687cb015401d8db4877701544814391807601542a2417f807605fa057c03b015d0df602a8f6486ef00ec4234159807605621b2c03b00aa3caa1b0c03b10b10d7e01d885686b700ec02a8bce8693015442f431d80aa21fa036c05500d90c5e02a887a8627015443c431180aa21da171d5370b9215bc1548f68858f0aa455742bd95be0a6e8268adc852f2ca42738b2484df1454001422196420aa455a421d86d61e720f4c4ad1279077e02a803b13ee2bcc56b8b25133a2dc20dfc05500762be43238a0316562b7418b8b9a83772bec56f82211749053e0a787f4835320642028ad0830b436c2eb41338a5a2b8c5be81318b0e1a2c353412b8a5a2db422a8b8a820306fc23840f78fd64a7a075cb0b0efa3c2206ec7030e0a42b2061c0eb27fe0532046c2c70535007601d82c51c260072020cb7d0c5e2d6a01dc03b14a21c0452a403f822e0dea01ec7110e2900ee0208a410186023461d8a3d007e00ec01e8cd30fb21f5c51c83410bd21d045128a291ae628b417e8dc481930f340ec915f07b1023604680c28163176450c40ad893617042d7408d811a29343978a58811b03740208a410e3e02340ce8a2c811b0104520897d14c2023453287e30e3e02b451e8015148a18bc0588a3519ca0dd45248a591b9e19f46988a38816325f453087e3007a1d8a056c97d14c21f8c01e85db19c234841a0837d146a0bf43b188f1077e189442a8382811b01045209513144a25f4530871f007600f40238cc9107629145248a350fca18ac0eb819d145a345c1ac8130808300f402080ad148a161c0468a65018602c403c85c51492272c4b980c9106620ec5308a59146a18ac6e5873b147228a48b38d89144903260568a450b0e00f402080c3016217144ab8ddf01920376514873b14b103263ec83411ae60df451640c394ba1cdc52c408d808202b45228587007a1a2c2e289cb138a16d4046878f14b102ce02a87e50c56398c3fc860b0c1e0a64288817902ad02c6345867900e601e452440ad94b202b439b8a5c815b1c7c00a80ad0bda192c0588a58815300542f6883f015102c63978739149a404451c40ad808e29940568953130a296401f80410f1e1c9a056c04714ca2924341803d0082170a055c6ab15ed022e18a845e810f24e427b406180c2270c675837706ca021604185d517ba1322041c6f11445018616781450d75017e2de81b3129e272c0598ceb12e6372c59e805d862a2d02029c6c90ffe19aa014c05500523b84029405580be01740308083010a021c1378aa101ba3d8c0618a89002a022c02a8a7d1f260c4a02ac0c3151209bc55080dd002a022ca4f847b10ba035402a80c9150a020c042805f010e01740308f63015602b405884ad09b224bc455810d0255022e06e80c301162a9418880c9150a020c042805f010e01740308f63151a07a4942896f18ea29dc3c78a9c818701540648a85015a02c42c381a900aa04940458aa50106021402f808700ba018406e8f6301922a141378aa1018629b403c8aa90d1603dc2f685f7150229f402c862f095a368449e8a9101c20f9c53840f784de2a8403c8aa901162a940648a850106021402f808700ba018406e8f6301ee18943178a81153a1cbc4b68a91202229f207bc10115022a741378aa100f22aa40458aa50fca03245428083010a017c043805d00c203747b180c314da166407b818513860dbc53c8ceb1a2e29c2080c05501922a141378aa100f22aa4086844f0b6629c4202905114f101561378aa1018629b4534837900aa40b4546405581922a141378aa101ba29a40dd801515120404554868b1502022c552862f0106021402f808700ba01847b180c314da))) (q (q (ReplayFast.packedGroup 6 0x1fbc0a0408b833204ac039859101ee05140a9867d011604f43f780750c72061c21784ed0add061e0cc808b22ce061a0ccc12b0b2203dc0a28153011604f40cc82af138a23dc6fc91671ed10abe0cc812b00e6164407b814502a619f43f78c8306ea373a0ccc7ef0d5d03de045813d025601cc3f78591071215344e182af01ee19f40cc815281ef0e2403986af01ed0abe04580730b2215344e181af8cea3c22045c13d0b22022c0ccc6d90029022e8b3813d025601cc3f7859100ea054c33e819906ea373c045881907ee0abc0d7930f155e2bcc1528af8855f01cc33e8f09071106be5f083cd2a2a48c2045c591138a270c4e58ceb011651ba0ccc15322ce04ac03986390fde1dcc0c8c67d155e06bc5764187861e1fbc2c8807500e604ac31c8675030d04f68b387ef0b2201d4039812b0c7204f44258cd31ae619d4163818788ee345c52d89b3137e2ae209ec4d1025601cc3f7859100ea1a5c1ba85e50cea1be400a84d5027a18e43f786fb0c360cf457e413d8b22005438680730fde01d431c835d0df6186c0c38b6a82573e1406bc2552a6d01ae1fc862700b20d34674868301ae01ac41a81ad0dfe25f431a8af281af0d341fc8ce90d060c14313842f0b022d1c095897d172e121c3a68073106635cc57f945301c2298a035c34d0b220fe4674868303ae189c0d680d700d635cc41980730ef61db2035c34d0b220fe467486830c4e1604431897312de23dc63a859b11ca0bec03540df81be036431381d7069a16043f28e6318ca368c28d803b060e223a06bcaf715fe2abc5778af115f2189c1e58e2081532ad455b8abf119e2af431394da80cf06440f640258d060aec01280a9274e01e421782b501ae2bc40338af30afe04f43c2413f882210e209ec2b5155e0e2441f864f055e227206bc83f027a0ad4561807900e60e2441f813d001a3ac44e2830501a210bc30480d68153009415d8683015201e4039838907520bfc21782b5274e04fc37d800d122a27144738dc1266a513a09fc07900e60e244be80b481530aec01286830d664e9c1c483a905fe0c3c21782b501522d5428b88e317ce019c09f40a9871202a403c80d102a601cc17f83ff085e0ad406b8149138a182456140d780ce2daa054c38900ce035c1c483a9061e10bc15a807903322ae42bf87010152109456040d780ce01e403983a905fe0ffc3f5842f056a2adc5a78359289e23c447a8dc1021a215447d8d19121a16cc6a980d722dd0b4e5ad86070b022f42012c2bb0d061acc15a807900e620fc002802505a626b49d38167001a054c57e8405102e271447b8b95168a2b0c5ac848701c23102097c3391aaa04ba15dc6830d661ae415d869108ea1a0a15dc2bb168a20fc67382bb263d1ae641f86b9027a2cba35cc2b5165e2bb455993a70df62c8c0cc8b2a8d67317c34146af807a212c66946ad8e020032355c9c312aa271447b86310b3a05dc30746a9920e385436d8dd08d430dac670469b879a05aa34cc7291e2d002e00580148d2f348417546839e721a0a34ac5070ecd1a0e5cd87171259123e2618079224245244838821091e015a061c707018507ce024870703e50e065628b8b16da2bfc7058381129d19e6673879c8ceb19cc301c05b0cee107c03986fb22d2204438091750e5e45c202dc05b0c0624d437d86728c07180c160805b02a619d433c93d48ceb2db4301872f0581180e380867280b7016c3f78583808e212a160cb870cde2da202dc6770ce61a0c02d86031dfd016e3418673058219bc02d86750712160c14b804700e61be48b483ff075e1f9c3ec834121da00dc55c8fdd15ad1a0e33982c10cde365a160c2970cea0e241d787e70b0619dc5b28b8b0d0601cc023860302a62e1c2c38889060a2b6c6b98ffd05811a0e33a8583052e0e2484b87011efd19d633a8047028a01cc8b887d70be24eec33986fb0e8a45a233ac6771dfe20b441484230ab21e8c339cb890cde2daa2c1c583198a2e2a2c1c05b0ed6160c337c6830cf219a60398665808e054a32ec34f1dfd196e1a5803684cb3dfc1d0878f04c919164e884da89af202c72284d6820309dc1b940c986d620ec03c8ccd03b20324080877e8c83520c72e463f8422266201bc76b05ce00da239c9f91c3e198c2399278870f27e41c38e1e82a73ddc5bb8b7d02a61c045bd436d85c205620a1c6ff044631fc31a805902860db20c6c0790df6063231ac22306de1be416441cd934a0732319cf0100e518a655a8b3b167e1b7c590461f8cee187c77f462390823c62310cdc1018d18260868dc11396326c0d28b26840b176c67082050fad0e1e1c386628bd710341c4454f9e121cc478b44ef80da2472275c49b09d613bc2a78c2481f317d41b880f88bbf2cf433c8b3e8bb3036c62f857b003e015a2ebc07909e220cc2ac900910e1175635990b684a308dc12845cb80fe214a2e3c7531681171604d85ac8b7b30ec06d8ce10b7721041bd405b80b62db21efc3df16ed0b1e57682c715e5165655e8b65021a14f22acc4db00324834416455595fe49fc465401f803e15ea1d6c3ad06b5151641c85419d6e2b8a293cab50e8a14b228ac2a91b222c14315804715e911e676283751a0e117602c86f907cd0ac659d875316d90a7e5628b6d0aaa2df2138cb3b0e822da212ccb3f15b61d4c5c5425191ca370c82f42438486) (ReplayFast.packedGroup 6 0x16040958b9317420c543a289b9168623dc78d895e8117013c3644011809e01540238153025619d40088125011a02ec2b784b90fca160431c80e3137226cc4dd88f71396244c4a28ca50b3a041c5ff81390c1e1b3445b81a111161204045830106c1038e3f286391a2e0c545c98a030c1a038a05dc003002102367a7870d0022013c33a8055008e054c3f28581025618e42c887ef1ef20234503800301762cb43888b431b9625cc4b889cb08d2164a046cf7902560044092867500aa011c0a98639030607a4015808c8307000c386812500aa011c0a9812b0176038c4f5871113dd038e3f285810c72038c6408ceb12aa124c2cd86c102f30d4c305846509de1232071c7e50b0218e44a7897101c6167447b89b91c261b046de40e38c7225c44a780e31b7a0f140ad40bb877e056a046c20f0306253a008c04f0cea015402381530fca160409586390176023457d89e315e61f7c6c3810d08ee253c4ab8c8112aa377c2ce859b0c160364232850f02f21c346778acd0e820d4411b8011060e0cea0bcc055008e054c0958675017602345798d87129e164467587ef02f22be2046c0bb0b2219d402a804702a61f9409586391bf2250c4a588f710ce23b44dc8d17262a20ec10d82ed14de0e243bf81d908e23c9c1d38f13011a415a10dc055008e054c05d812b1bf2250c43386750b2218e43f288f71372345c677931483970f7c5b340bb8cea015402381530fca160409585910fde2abc17e80bb157e222c4dc8179862a4c3a05dc0bb155e19d402a804702a61f94095863919de11dc68b86fb02f102ee027805f95822ab439a8fb0809f1be402a870100be16440278675008e054c3f2812b0c7202ec66b8207137226ec4e5894502834c5410086b0817701543808dbb00be011c0a987e5025616440a08f9e809f02ec02f812b00aa066438086f91b76011c0a987e50fde18e4677804f040e072c242419999a6179426185cd10420bda05dc05f00ae0b942f284c30d25017e02f81170cea04ac02a805f0bfa1c0402381530fca160431c87050e061be45b58207137226cc4dd88f7122625146b881070c1e421c06a847b02aa158c22480d280bf0154001804702a604ac17295130e0a1c0433a85910e3e1f942c086390fde1c0c37c80bb040e36ec09a89b91376094c84088f7128a017c1838ca51b963b620bcc5910281059631c89931b95056e3f285810c7201dc4dc89b3137623dc48989450b36182c25285131b9604f6232891681ef14b46c48b3081cb0efc2e440b38fca398c3fc8d1702ca469a02ec581137226cc4dd88f7122625142ce860f1b12265c05f80e480ab164402a805d00db0b6c0a9405d825618e403980b3138633ac51187ef0b2201d433e858112aa182c28887f90532183c0bc89c7128a015438680f7005e1194036891d00ba123207bc0b3138a23dc095858122fd02ce09580730cfa01543f780b300e61bec30d40b38df20152045c0bf02ee056a02ecdcb0165015604580f7027a054c02e812b00e619f42c0842f0fde164403a8639033227144e189c711ee33ac4aa894514461fe4305860f0a2205e414c80551c4227bc18e890511162b3c17e83c8833304ac039867d0b021fbc2c880750c72206478483f7071206644a188f7122626e410d860e833301cc095867d0fde164403a88150c72066210dc7f902aa38120ccc67d0a761e3c242405d825604f40a980f70116066438f80730cfa16043f7859100ea18e402e8815058a086c157848512863a1c1c842af8c721fe451182990f2a0c541a98af91d0e3a2c462421b80e619f43f7859100ea18e40cc8581137226ec47b8945090a372c5a08aef033f1dac22d419980e619f42c0842f0fde164403a8639061e0dac02e881907ee067c0cc89b31226183c0aa8be10bd5066618a8198833f19f42c08639090a283c47b847e833301cc31c87ef0b2201d43fc8a2305322d04501817b096d017631c89c51386271c47b8ceb128a12146e5805c82ff00346f38206827b01cc2c88145071204f41b3800d1d6104f62c8812b0fde01d431c89c319d60d9c10340f7811604ac03987ef0b2201d431c80f702fe054c0a2813d07121d244de8ceb1a7221ac0cf819916562d9c1828e5d157e17a4602834b06862b743b98af8833f05143a4838900e61fbc03a8b2116760c1472e8ab50bd230141a5834315a61dcc5774199825618e4039808b02fe054c09e89bb128a26cc47c89b911ee16440a28749071203dc3f780750e8a121c2a586bb1d0a166c2d087cd0b0a2cc41d7838d071605dc15f818782ba343c1ad417f81ee01cc3f7859100ea18e42c0867d262e061c7108943190223dc48989711372183c3668a230ff2067c14c8819058a10c44f5817e830f239459040f78c72270c675813d01ee054a09ec7ef0b2201d40a2943e81ef1fbc2c880750c7201cc4e18ceb0ff2288c14c89c7128a25544e288f70b0219f4305860f0a2205e402a8e21062a2d1a02acb411406372c02a408b8256022c07b813c82b30d4431f413d80e6164400a81530cfa1fbc03a863905d6048c36482fd027a049400180f5068a086c397878f046e09448518a0311a2205424487710ede0f1c4e38413082a0a0c0ac8f5a827b0bf42c086391f7e3da207bc7ef0d5e04f407b8072828325a44dc413d85d6022e045819900e604f407bc7010b22)) (q (ReplayFast.packedGroup 6 0x19c008804f001e00ec0ce85f3025615b4033812b00aa011c0a9804f0022003c01d819d06de1f9402e8445047201bc2f485810c721fbc0bd86d30392030c10b80fd074e035468e87f880df18e43f7810902f6218c2f9403b80ce015402e8445001e04ac008804f008e054c3f286390df608e4031849f0212075c251838903160e9c3fc803b137a21ac0a5405d801e019c008804f168a1d145ca819d1345003e0338011009e01542f294a3011a004402a80670bca528c63f812b008e054c3f28639001e1fe44de886b00ba50bc24f86fb18f9017600880670bca31fc02782d6807718e43f287f9137a21ac3979290801f004403385e518fe013c2a280550022019c02e8677075e0e241d390dd0076280c007403b8bca31fca1786fd00ae1a4c25f80190dfe42b47af400f801e004403385e518fe013ca1788fd1581003e1e083c30022015403385e52946017463f812b008e054c33f8639024a075c24f800f1296320401d400f80ce17940088c7f00aa528c092849f0256075c1e083c3075e1344023815300ba19fc33d85810c7216742cd80d9001e25844aa803b90d625c41b686d2801f1f942c08639001e26ec4a286d30ad60d2409e8656801f1f942c0863906a60d24188803b116633e400784f714f501760958055008e054c3f285810c7201bc04384d100ba36240eb897312e2378c47b8ceb12aa0f0c1e08ca50b360c540bc405d8022015402e80c9009e0236596872f0479021e008805d00aa032404382890471021e095806f00aa011c0a985810c7236244b9897112f2251447b8ceb12aa21ac652859d01be166a037c06f009e019c0088ac10e5e2afc0ce88fc80df0044031806680bb004402a8cd702560044187804f00aa011c0a987e50b0218e40378dcb0d9612942b5808d137226cc47b89130b36182c09e87e50b0218e44d989130c1626e447b859b08ca021c38686390fca226402e85c8811b04ac02a804702a61f9431c87c10fe901be3f2897119d6099a033c12b00aa011c0a9867500ce0e2431c80bb01c601bc59286b11bc20ba2037c0e301761fbc0958055008e054c3f280110cea019c03783890b020234048946d01fd0246008836f0fde04ac02a804702a619d4033806f0e1a31cc1d3815a811b038c05d87ef025601540238153009e0044033806f0712024437d808c81c7038c05d87ef025601540238153009e004433a806700de0e2418780e50286114407b8b43165a0ebc0b240f78c7236b41858b2081cb1f942c086390b221fbc11c830b026902ee0088cd700a902463f2809115820a945c94091860a420c55f8add085a0f7a037c00319ae1922033c067009e3f4c03387ef00220154064804f0cea011c0a9812b0c720dbc0a1817b0a7603dc6e5872f1681019e008805501920dfc33a830f008e054c3f28581025618e42c8806700de50bc0488ca50b3a166c06a847b017603944a789cb19d625cc70991dd0fea1ac42898201077503962c887e50b0218e43f79315053e03944b8846903ed02ee02b8a0121cd01be33a801100aa011c0a987e50b0204ac31c8207137226ec47b89cb128a01bc2fe837116d604e42ce86cd020a03540e4814c80df1f9431c8207137625144dc89cb0b220502033c067002201540648675008e054c2c0812b0c72164438486fb01c6041c05d859d01aa0c9c1b9832b140201fc13b82ab0ece42fc03740bb8cea01540238153025618e44a18c8111ee219c4b889b903960c5407b406781761bec02a80bb0f4a1e8c00c84230b22011c0088709019219d40a9812b01c6041c749839d00ce0402083c59106fe1f942c08639074e0f5c3fc850b137226cc4dd88f71396244c4a2859d0b364c54305860f0d6238f481184650a71019e0339515038e047c93b40e3a85e004205dc011285e004402a80c90cea013c02381530fca160409586390122167406a80bb06de1e9c19483a70446378ca2c85c88177015402381530b0204ac31c8011019202442ce80d50b3611ec027867500ae02ec411931901c61bfc71d8725129e25c4072c6cb0d62158c6bb859281c7013c02a804702a61f940958639040e26e44e58545039502eea2584cf0ab230a42a984e88123164433a812b0c72250c640886712e243cc98a408d8c7252344dc809081172ab42518ad0802300447bc808a8023004402a804702a604ac31c808d1076284c2228cef19a60bb45618a6f1bf20e24640841b12e22ea487c92ce811b004402780e3011a17a417a408d81c602340458055008e054c09580e5017626e2072c7e50c72345ca4840e3811a022c02a804702a61f942c0812b0c7202cc17e80bb1372345c7df8ab2817701540238153025623dc6fc847c8167000c8b386fb03c502360278055008e054c3f28581025618e404682fd05e22cb2046c011009e01542228b9e811704ac02a804702a6022c046883b01660bf402a804702a61f942c0812b0c723efc83f876b0a5902ce3f285810c72191c5958ffd01650236045801100aa011c0a9812b011a038c0728b95088a411405d40e58fca160431c80e513720c545a382fd29b503962c093a881c7334c00840bb85862caa046c08d0022022c027805501762b745cb8b95088a405c0728b2b11120e242cb87a509c502ee02a804702a6160409586390176000c5718159158902ee3f2819e811b013c02a804702a6) (ReplayFast.packedGroup 6 0x242c47388fb06320e2c8e482bf035602fc0bb8186815b002c34140a1937226cc6e08c751032259a04ec0b5159902462d585ad092e2214040408d8caa1c1c0ff40878b62127424a9111273e1bfc8f1408581de175a041cd070be21a5c056837a80ef341c2dd8c4c80eb1d5c5c98079170e011c5bc8b5700ea189c00582c1174a14ec4198eb30a8901d65ab800b174a20cc3ab8b93208a1512037c227203500be33085ad005e16ba036c015156e1df4772405d80321af42e790df13fa16b42d7859f22c900be2978671031e304a007c00f00370a242e4400f801e17b403c8073061e00bc00d8b93140e12445d080d50ed607ec6188151020a19dc617879a8037017403c8073005e003c2f6806f0686006c325806c80df01e403985ed0fc60d0c17e8405003630143128ceb20b1017603c8073005e0efc00785ed0fc60c3c02e91671ed209fc17e8405185a205c3c78a0f08be07342b7405d801e0174017803300f201cc2f6830f00da192c60c801100061cbc501406d80e615bc3f187d102a6055c2c3833500ca107202ec02f00f201cc3f18dbb1d5e26cc63a80791b1601ca017c3bf00f201cc00787e3005e3b1437d92f3158630b49c0404f832e2652017c00f00f201cc05a8389005e01062f6864b293e146480086ff02dd00be03c8073001e0efc2f687e3061e1fbc7bb802f0c4a41643218ceb0d16019c0ef402f80e60d0c00dc3bf05fa1014008802d141e534c4ef4011892203542d6400f80f201cc0058b2313e600545ab800f00224d0420283e8802301e403980410f1e002c4f987e3061e1fbc202841d102e1354a89886e801f002c591807900e641644d98c7500162d5c3f18b5b0f1e0cba005c05d001e01e4039802f0e02006c0278011001616446338c7f013a17840a9806f172900be0278011001601b4017836f18cd01b60278591002a054c3178581001619ac4dc88f700da2e5c39c8b92805f003c03c8073009e002c3f78591002a054c2c080110c5e01d418689c300ee081c1d387090e0e0c9c06a951524ee1cac4a1893b060a0e241cf83f7029215bc2f0802e809f1be4027406f8c5e164426a806f21761dac5a38b6d090e32d42a3406f937226cc47b8c7522a6151c3ba406d980e19aa030cb2516ce2b5c1d7865a80bb003c2fd8ea70021013e008800b02863f4a017c5d10b9e1a7c6314011801e00bc4228ce70022002c633402f80ba013c008800b0fde1644007807900ea01cc27e802f0bf61004030814502a63ae40374061801e0044027805d005e17ec03c8eb900a900be3f7800f00f2164427e836700161fbc2c8800f00f201d40398153010a18bc01789b919d6178447b80671fd1017602780110e021b22027cafd009e004400587ef0b22003c03c807500e6100427e801b00c1013e008800f00f201cc2c8804f0c5e054c0a2809d071202d405b404f801e01e4039801b1b760282008c7ef0b22003c03c807500e600440a9862f009e431c37c86fb1f05013e37c800b1fa500462c882da80171644005806d0fde003c2fb807900161a5c2c880110c5e013c37d933e809f003c03c87ef0b2201d400585f700223de42c084b0805f18140178aed15e61364557402f805e2ae41168ab2805f18bc07082b3089e2c92005c00f15ca003c03c804f071201cc04180b5009e020c0078591005e002c0a987ef00f217dc00892b500ee26cc63a89b911ce01d402e807900e62f6408b86771e4e3b52041c00f0b2200bc00581530fde01e42fb8011009e4ad4039807719d60e2403a810b15da544c1ff827f2a5900be3f78591001e01e42fb8011009e0e240398083005e1b2457c8aff15da1dac1919096805f1fbc2c8800f00f217dc008804f01064ad41c480551d72021c2c8854d1386242c007807900e61fbc03a86c3005e2afc559876b07fe09fc20781e11a2a05d489c402f810e0bfc007807900e60384017800f00f21fbc2c8807516561dac13f8bd2805f0bfc1fe8359005e33d44fb4087801e01e40398a0f00062b141fe8b3081072b940074055871202d4039404f801e2b943f78591001e01e42fb804f002205140a9862f00ea01cc02a8087010626e44d988e7139631d40488eb9001e01e403981530b220234096409182a618bc043800f00f2164457c876b048d02361df808d1e4e2ae2046c7ef0b22003c03c807500e61a2c6224087801e01e40398b6d15fe000c5628b311a4a34f482c4055801e01e403987ef0b22013c2fb8011028a054c3178075010e01bc57f80551661021e007807900e61fbc2c8804f0bee00440a2815300ea000c037c62f010626cc63a87ef03be06fc345874703510156007807900e641644dc88f711ce0154692832116ce084456b40558dea14b2027c7ef0b22003c01d814502a618bc03c8073009e150c02a86c90b9241641df89b911ce0172033c2fd080a546a02ed51303b901562a1803b0bee334c26181170ba22f644fe86e10d3e1a8c7518019158e22348b2404f8fde1644007803b028a054c317858100f201d40278dbb0276116c364404f8e021fbc2c8800f007601e4364814502a6160403a8073009e03d439d8b9303760fc4108884513723ed4473887d1ed1013e17e8003158a2e5c571821117a221f201dc5f700f2004663f8122801f013c0088067001e00ec2f28c7f242a10fa01dc00f242a003c0279496801f)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec0a1815304f6176c2f685f100b203b40028659053a228c25489cd00e6187c3ea87e904ba18ec6ec807d138a271c17e8dc11116251415c859481db17b42ed86830c06012438481350286054c3808707014604ac00c86fb01da034c3738615085e1dfc03981150ade047e3f285ed021a007455741158bda176c341860302a61f9408a40ed8bda176c341860300921c2409a814302a61f9438085f10e0e028c09580190df609dc0828121038620c40768be1022b056c31587a115ee0bf40af40ed80e61a0c3f280ed0b6610147ac92f881db2c943cf8b6502463112051c04900320e7c1d387090e021bec38381350286054c13d82770c4a066c39f90db01021a0c3f280a3007203b4069814b020a04541798603106201cc0ad811f0ff1056e03986830c06054c024842f17c2056a0afc58728fe16fa0adc7e52a6e15bc27686c881db04d402487090286054c13b873f0d061f9400c839f0c4a0e9c38086fb0e0e03b20a8c44b08a61f6a051c0490e1204d40a1815304ee1cfc34187e500320e7c0cd80810c4a0e9c38086fb0e0e028c0a880ed81aa1b9c07686c91ed20bf41664151829a034a00cc13500921c2438082030eca1bec383814302a609ec13b8163019e0e640b4808106e600640a589cd02b61cfc86d852f0a561a0c30185af0fca17c42fa8059099a05420adc0490e121c0438380cf026a09dc0b1808102961bec1cc8373139a09ec0b4801904061d943ad814302a604ac2d6880f0b6217b42f886830a52180c02c84cd0fca05462b086b70efe20ac3ea82f909be09741f780b70b0e33c4263414384f609dc01193a5220200642ab87070a1104d60248709026a0506383816f074904d60248709026a04ee38380cf074904d609d81350a6614943b34135809204ec2bb815f026904ee2d685b10be21bec30941358092020498c87010df6447c0a0805d82ae19c2024c05d073606f4383870902de033c0b186fb009204ec0a0813502b6178c33388490d2904d602e839b0e121c1c06786fb037a012409d814102c605bc09a884900f219c427d90f70ecd05062d685b10be2184a09ac04900ba0e6c383870902de033c0b181bd02761a0c38086fb072e023403981350ece1da487b808105560cac0ab86c907c6054209ac507095614942d8404980ba1c24380870702de054c37d8163254e033c1cb83f71146030c20d9231009204b603986c901fa15ba024c5db1c3e01240a5855d0ce10176384805c82330ab4a9b405d8e0e0172046c423084200e202ec141026a02340a983f70df61c0409687650746050c0bb868300ba22343f280790a0e155c0b286250c5604ac08c4177874e1c040a993a7053a056c886880500e6148c09587e9223616c413f8119138a035416388e71b05050e09687650746050c14e910d100a148c4fc41438bb604b43b283a3028204d4046805d111a10841ec90bf0b9904b638086fb028204d4046815307ee04b403c8423084200640ad86830fca050c41281650c4a18ac09581190baa11ca0b2c1530d061f9403c816501aa49dc0768177185e04645768af30156139428a8aae82cb054c34187e500f2034c082816509be12e40bace19003505962ea8048828704b421184210032050c2cb88290aa205941d182770eb605d40bc80d3130604820bcc5a50fad05de159801a82eb04ac09080d3110a020429a85a70fad0596096815b0846050c0a08135072a1d9c2be89f5110a04ac09080d282b720cc14e412d82860504424805d27821cfc09680190382210c44285e327b60e543b3412d85a2459415b876680bb050442487010df604d404683f70d06055c096815b0bb610a402e415b82a601cc3f486030232028431582c71a2e006a096c0ed0256034c2e581c1025a0f420abc13d0d05050e38081410276108c3d94141826a02340a983f71146106420d90d50e0e1bec0a187010886110482087db19ba04842f686b70281050e20d8073011a228c86a8419018604d41fb86fb07461c0413b875b0eca050c069810511d204840c286c91ed20f8c17e83471be505360a581210bea0a14095414b8bb623620a1d0d502a60fdc442927701da02040a085510ab6050c86d85a5249e1ada0a1c5350b4e493c35b88452359050661786c91ed222a42b741358e0e04d41e686e7246104d638387090df61b9c06981c1026a04ec0a08277072a0dca0a0c3a30ece43dc1eb413b931617e209ac76507460f5c29285230b6102360238023026a10ac04682d107460f5c27f90d8826b030c71b8653220244449df408d8e1202343418023008e0fdc424842b026a187437d8701027604f600786c882771c240468023008e179c26d4135808e01cc384808d0d061f8c312864b22ca0e9c3fc89b318ea20642f38674825b066c1fa412b8bea0742091c9c5138e272c4a281390d61047e4dc89bb139625140d286b08217398c3fb8af7077e2ca2084c547138633ac75790a4820f1a0c080c00b16b101a60348b5a81ff1c1c3ad8163074500b60e78409087500ae015802d063d03f617e8a1c81ef0fe46a081ef239103060608f1e815f0ffc05784371a1e0c4c1438e8081cb27941ec40e3906e279469a875c81bf0f34195832706d208a2065c457117d02fe05f81da8123032c04840d981961712018c3bf07d20bf401840c3882e1d7a05fc349117102ee1d482ff121a) (ReplayFast.packedGroup 6 0x39e03680e701db1be401940e78bce01b2048c06d008230ec03886831d8a09fc00c8167008e054c03c848f0df236ec08589b91376239c4a2809101be03540738d0b1651039e31582b30471037e2ed814b0b5e128423781e4817f1b2c366856d02e1024657b862b12410106038868300da3b1400c80410fae17b402d86f901e202fc04840418df2037c03c8073003201b4006816700820b3c4e18ceb02a617b403886831d8a081c31285ad01aa026430a803907ee03f457e404180da006402080f081bf01c42c1806d1d8a01c4341801902ce054c37c8dbb021626e44e580bf15ee2bcc7058aae817f01c4341801902ce054c6dd810b13720bf46ba801916d502460a98aed09ca2bdc579828f155d01c60368ec5274e036c0388075906601cc00c800d01a2059c16789c51b8216544e5815316d6382c5614071803203440a9806d01b64e9c7628c4d00d201c45b5858700ea2bb457f8aef0dca2aba03ac06d1d8a0bf400c80d102a6059c561810d02bd01c633b865c80db00b40058683004a0014036853f12b620cc1a7867700e2012c7ee880d074e01d457b8bf516c901d60058683000a05140a980190c4e11dc0a986270b0208042b4407180da00b4005868310660d3c33b802512b61c14052853f003200140a28153048a1be4259800318162d145c4807101aa2dac03a84a70e5a186423840758c4e06cc2c98487139625cc04840718b02189c038406d805a002c3418025028a0064036884107a61be426b406d80322cbc016800b0d0601cc00c8005028a054c2c0806d0cfa1ad457e406d805a002c012806980322e22016cb5900331bec016802500160064380926e805b00b4341800b003201a43808b5680d30064016868300162d6c37d895080bb2c8c57883431dde0ef40608e5101ce224c08940498346100c3c5402d803205140a9807500ba01cc3f480491ce2001405f802d101e012c06f89c51b82054c3f4870100fa0bf4445858109f24394475402d817e00640a2815300ea017403987e9005a1c240248e71000a0e9c1ee80690e0e1c04a89863b138625544e2814502a61fa40768155070a2bc40368b2281db370447b81450206034c082853d01da13e44288aec81db05140a987e9080a0cd419f8eee80d30e9c05f8019028a054c03a805d00e61fa40248e71000a037c37d8145138a272447b88e710d601a40768aed15a22cac17e8345146503b60a984051a8e10e41738acd11be1ad202ec8330b2e0174105882c817f19dc05f80ed00e502fe0248019028a054c1d0867d017e203c0258adb0e76401205fc0491ce200640a281530cfa2ca4202800515ee0d0c17e89ff0d1e1a341d0877d0fd20e9c886850b017e205c4e289c911ce21ac6b0813e817f00640a280be805b01d42da80491ce2001400c814502a6189405b880f08b20e9c88688330a1601cc3f48405005a206440b80bf8e020992016c0b7080a27144e488e71b8221ac0168b5315ee27fc29e8f270c620bf41a180a7017e10ea016c9c910d627146e088e7080a18b431389f315e23bbc17e8343014e30b418c802d0626226c6a14075809239c40028019028a054c07f80750c4a203c22c83a7106601cc3f480b7080a311445a89c910d603ec6a3843905ce2b6c3138ad481f701cc0a987e9016e31144e4886b138a3704473840501f62bdc2ca85d31bb60d0c1bc823104120456824843881f7054c26a8073016e189c35a8af0816f2c8c3138b2880eb03fc00c8145009239c4002815300ea012c22c883300e61fa405b80df8e0218ea05bc14509aa054c4e289c711ee251403480b70d6a2bdc0c88dcb22ce2bba05bcb23165211dc6e59167164101d607f80050032037c05b870100e902de05b80ff0032051426a815300e61ad406f80491ce23fba05bc0ff0032051426a80491ce200140a9837f15e22bb45798af715fe02dc5668115106601cc07d87e91102027c2d9874d1386271c355810f08c625544a283aa822b001457f8c0b1d0503fe00c81450cee3bfc076cc271066017441640df8e3e1bec21e407596ae2da457d80751b1a2b0202ec7a30119012638482b701fe178a00cc05d00321e34024870901da1c1c37d8163019e05bc0b487010ec2262c1ce80df022a4e9c86d83cf2632055a08ac625074e01cc77f81150cce23443414115a21a19c206fc0190e1203b43838169131601cc38080cf0df6017409585b10b5a17b42f884a100fe045406f82e2822b1c24383812b01da033c2d685f100b201740b7801902d2262c2f68eff02a601cc3f480490ec20e7438086fb0f1a43fc08a829d0faa0ee4164929c822b01cc3f48683025a15bc20280a281db00640248dd68147047c4bf409196ce41a45a0405d80320124384805d0e0e058c6eb405d8e120064024805d0102052c6eb8707019d0176384804904ee017409d8e1e80bb012474783cf07b60f5413b807f0e121bec0a0870100b90026299800880731304592401980921c2409a814304f609dc38386fb0e021d9400c839f014604ac07685c50b5616b40488a8b0a5249dc1c384cd022a22343bf815100721adc4229156822b0124384870101461c1c095813504ee03b40488387099a16b493b88850df616ac545852900321d940a1827b274e196445186b703da00e62b081c7007103b602487090e0e028c0958019073e04d438082030eca)) (q (ReplayFast.packedGroup 6 0x94007873300a501be008802f0e1a006401880f10e5e002401f801916da2e2c2968003053e0aa43418073000a13c41fb88b4806300fc2a28010805f00fc00c8b9e802300fc017800900322dac0088073008e054c2178079006201fc34180090cea00645c4862b106a14b40f5806f01b902062f884ea80df01bc00c80b3168901fe00c8833135e2e52018c01100e601e40238009007e00640b3802f005a002c341800509e20fdc0188a0316ce2be449a864706860f92018c00b0d060014004804700f2006401f84f107ee22d4419842f03f200c414086a5096500c600c8ae0805f1d5c5c94011801200645b580110d0600940178009003203444088eff02a6161c35a402f800a01d2008c4050032059c03f89c5138627244738dc119d621ac034802f00ea0bf468b8343077e39f44d48c571f2e029c0188625185a08ec20e82150022032c80e402f805e01a400c8dbb01f202043ff8082810300bc03480191b7603e401f805907ce3f4a017c405005e01fe01f801902ce4e02017c00b00322d644e18ceb1cf2288c1d386250032059c5ed89c50fde2044217800900ea3e3c01785ed0be219d4a9c8009007e0d041b783251396370420284c70f121f345568c01158100be3ee803f06de01bc2868fd2801300640048b95003200fc5cf802f003248e2037c019172901b600c8ba88083006400686831b7600fc0b38073014654da017c02f00da00642ed8c7f15f900be03680db0d0600fc004806f003236ec2ed800d01e2054c0178375154e0464039402f80120064078806d01b61a0c17e830f007e36ec0b3801b06860efc0208bd301aa00bc13780de805f00fc004806d00de036c2ed85d522ce0234017406f81b61a0c01984d10a86003c029406d805a05140a9801902ce16040058683004a001457e8b8905fa189c7df951315850026004806f00da23cc4be80ac80db01fc037806d001205140a9801902ce0034040800b0d0600141508807171201cc1fb867d12d6207a040c009005901fe004807b80320404012406f80fe01bc03d407f8012006403f406f80120064037807f92fa041a037cdcf00da002400c837b000a041a036c06d0bd23ae4004806f00f700fc7e9406f8d4a05ca036c0090032041a034c00b0059002637e86ff0011010601f80730bb6006457e86d50035002602085db0032002493b85ad00d201ec0cd935880d3002493b814b01024d8c00492770296020403493ff00da01ba03ac01915f901be2ed8ce10b7a0dec754886480db176c01f801901b634843418865001e2bf2034c00927fe49dc05880590bb616b42d7814b008200fc00c87dd0a0a074c1208c3b2966111c165871904c20dea004c0410bb600fc61785d101a6156c04d888509963134683849b0bb2451400480470085002680885cb0ce20714004806e8083176c01f86ff019e4a9c0588564807f1be4020803f0ed201a400c8dbb0d0600940688e7110162bf40a98833171201cc33e806d01922daa036c06d003200fc6dd80ed0d05010600c803f0df236ec341876900da44343338809106601cc0b3800d01a2054c012804100d239c45c4867d102a272443589c511ce2bf41d3807f00ea000c6d98b2f06821014198407f85fa176c1c1403f8df20104036807f007e20cc03bcc4d18cd00fe00c807f01a2054c07d803f00d2010403680731dfe319c03b88e900062dac85280c98b0e1ad4597407f81f600fc034804100da00640b386830cea03242f880ff008e079c03981370e0a01fc03d817f00ae22f4279862523c503fe03680c9189a03ec01f86830cea00640b380ff107601cc766817e81ff054c07d803f0d0601a400c804102ce137c5b5810b0b0e2ff44dc40998132191207dc06d008203ec1488c6701fb045c24740fb807e010407d86af18cd03ee03680ed80d20104064811700ed03260208c66807f1be4036804100d203240198d07007a00fa073c019165d0326064815300f201cc00c806d001a00942f6806900821f74754837b16d6000c0848b2e819301b400c864b293e1c1438191e280d301b403485ed0192054c28181fa81931be40208c6700320014036806900f201cc0b380c90bda1a0c13a817f0c4a1c1406c40c980d201e4039806d12ca00643458219008203241588ad6819301b4076806980da01a41e6836b02d5028e33e912b1ead01a6002806d12ca0064034884b1712028c0a980230e0a30ec281870302421e1a051c60500da0014034868312ca081406e406980da25940028683008e054c03480c90146037631580190cea2cbc1008b6a819301a40028019008e054c341804100da259437c86851b7644ac4a781cb014a03245928e0b156503263a3829e814b2ab47058ad681471be428180de812319d47018b64808301b400c81671d8a01040028c7f0df20dbc3ff86830bb617b46dd80f100b219d4048807301920294151816b047208c41d380a316ca2af43fb834d0b71028e0a9912b0c560a7c4b880be812301b4020800518fe17b46b9836f10221a6c42540418df20102038c0190d0619d4006815316d600640b380a2808301b4020837519c233bc039801902ce1a743418ea90cea003440a89c319d61f742178ec501e2081c0a980a30f4101060368ec5003201c40208c3b0122039c08e86f91c2a315425d80dd01e2197c953814d0dc6387c8b286d70a41) (ReplayFast.packedGroup 6 0xe2403c8073034e242c47883af07fe0d6421d83591e2e049c248402380020e2403c8073004a002c0078b2315aa008c57881a712163cc45ad4023801e00940058ad50fde00ec59c875316b500760008389060a249478b851f25150066256809e801f003c00c8023004a00041c4807900e61f9c2f6801d21161d24762827f005a30140d38f78803b003c00c80230bda000403c801d0fba3b143a483410fae00b40228032805b009400092b50fde01e40398389164a27dc5798ab90072069c213812711dd008e2f68c7e803317b40078c7f001e17b403c8073004a00041c48019003a1f74762874921160d0436c80228033003c03c8073004a00041c48ec50e92422c13f80190047054c0a489c5138637040d38c09155d00662f6800103f616dca4f400f80f201cc0008389001e02d4121801900020e2403c8073005e0ffc016800f1f0e00c42968b4700460134296807900e617b40008389060a04cc08681fb01aa04ba018c0f90b6a00041c48025075e01e403983ff093e0c1481a890d1b821be44924019806200bc2f68001071200943f3807900e64aa400c8ad7159a069c033401980020e24012802f00f201cc016800f009e2bcc00c8afc806300b407c8001071201e4039802f07fe003c01287e7093e0c140188ae316da006400684890df204a2018c00f00622b5c00c8ae0806300041c4807900e60c1401680f9093e009401783af0fce40d444486810df22da2017c031005e054a018c02d0bda01e40398001071207ec05a85c115d900be007802d00020e2401287e700f201cc0178b2508021d2424f86f9044900be568800107121a2c2c387ab01f21a9c559402d801e01e40398001071200cc0168b2515a21eac4b28ab3026217b400083ed02a500b6017802d001e00cc0008389004a1f9c03c807307fe0ebc0188153007e2b5c01b8b66807f0ebc1ff868b0292424c4e4876b10d6084a018c001001e17b41f6402f805a003c0198ae3000600c2016c001071201e4039802f005a1eaa017c07900e600041c4834b013a00b64b2849e801f003c1a08d06804714b41b18ae2801f17b43ee8023001e17b40008389004a1f9c03c807306e21d2401f802f005a01841d78ab3044a031c59788f11b8233ac4e2943f04f23c2431281530cee1baa01fc02314020dc40078ae3172e00c43548540806300041c4802516620ebc507807900e61d243f38b6d060623c46e08ceb11f624344e28c9f287e28bc21d866d029214740c080ae805b01e400080230e920dc40078389004a1f9c039802f005a0182017c0010712008c1828a01001e00943f3807900e61aa434085c91e4a03d2016c02f005a2ab456e80c715260faa017cab31656031c3b588f119d639e2016c7e7006e3c9455f86211219008e007802500f201cc0008389256a4aa4683834100aa1f9c5668aed15f20ffc01b401d827a0092007c5ed004a09d437c800f00f9006637d8032800b00148c98011888a176c00c8ec5070e1bec06f85a90022185a002c00516d62d142ed801d154e0dd4570401d803a036c570401d80f2011c0a98b2f17121a0c00083890fda18ac341800107122b8401185ef137a1ce4435801c804700041c483f90d06176c8cf819d1d8a185c57e94690cc5007672e852c801300044198084800b09240008389000a002400c8b2516da222422883a710660a4a00cc6fb19c207cc06f837b00231c1c3734009800a11141384005800a1a0c6ee8b6a800b001403c8b88800b2dac002800915863b04597400980020e241d788890a5900162ed823700020e2409283510c822cbca518afd0c2e001c33188f1081500060048031003201b45b58b890062012c341802f005a00640b38009007e01cc33a9303138633ac0028e8b00d22714360801d0c4a18f4008862b02a6008c021808701aa00044748ac28003272c6e088e7114a0bf4092810d068e000477484c706760c6c18b846b0b1607c41af402380961a0c00c8167001200fc018802f005a01cc33a9303138633ac00286c100d227146e088e700460bf407a888b11d20d142c585891ed2315c0868317067608cc1af4011803a1894018804b0d0600640b38009007e00bc01680730cea4c0c03489c51b8200141fb80c31c6200440a989d107360e5c27088e91ed10076018804b0d0600640b38009007e00bc01680730cea4c0c03489c7128a05fc6e5804316890046018804b0d0600640b38009005e00b4039867500d200140088041003a1a5a025c02f004600c400282fd001200640b380d10a7e201c006815300e63bfc1fb8b6b0b0e08ba011c01100322cbc0188023009623cc32680ac804700c4002830f002200fc004801900a617d42f8805900ea006c1ba802d00e601c401180f115061bfc88091e5220216c404c939080eb014c2fa8031002200645978375108219340db8e7080df0dd46464053802200fc690801a806300fc0128005001e3aa403d4005800a00640178afd004a002c3f78079007e21844798b5709ba51ca017c01101cd00160088019165e0064017800515f900be016801900ea322c0178223008203c40a9402f86d61f74341800b007e0bac126926e805b002401f80191076106c2674011805e0064016800b004a00c4029814502a600440048b6b171219cc3998627168a459c100402d805a014e01780110e1a10bc01f803100de))) (q (q (ReplayFast.packedGroup 6 0xd406880730ffe341c1a0804f060a0062021c01100761ffc5ac403b806210f2008c031005e00041c4804d002200540a987ed060a010c01d805516ae2c8c55b8b5b24ea0fcc5a785e518fe2b54912942a80ab00c4008801502a6013402086fb00aa35cc21e40558b0200bc0008389106601cc33e8ace807700c40088015008601340208153001e00041c4834120aa127c2c08dcf1ae620cc01d807280871bec0188011002a054c0218581005e189c0008389060a1fb402a80639642536c5954055801e00c40268011002a00041c481530fda0c14030805500850186054815280ab00041c4802f001e01ac7e94043802200c423040418d06010c0059054807f00540a9802f001e00041c48073008219f43f68627016e2adc5ad83ff03ae08fc01f4041805e00540a980730cfa003c00083890fda010429889c5138e23dc4a280bf090901065918b5b26921ba200ec00f0d0615cc6e7800f001600041c48b2318ca26ec4a2802f156e075c33a86cc802300c4008804d0ffe015c0208081009e013400887ff093e0104018800f00020e24203883300e61d243f5801d2235013e017800f00020e2434187e7009e011c0a9862b0c92114402a89b9287d01560178001071237044e584e7014a382ca67404f801e19d400083890fce013a020c6fb002217c438480d9009a1ffc24f800f0e0e1b9c02a80610b96011c0204061800243bc1b9405580020e24182804d00221ffc24f8031005e003c20386551066054c31980730e9209cc11282510535004602680110df61c2406f870701350046008840710660134029c001071201cc3f58031005e003c3a48221223627146e083030e72139a008c055002201340298d730d0600bc02381530c56003c33a803100020e247dc86290c9207ac002405380aa00446b9805280ab30ec008c00f0022212a029c683001e19d4018800107121f9c026804f80e600043a4849f009d00766e1801c809f45b400e40118d060134018802f001e00041c4804702a6013c1b780110c52192422886750abe161c2578972809f1f742ed804702a6013401886fb0d06003c33a802f0c5600041c487e70b9250fc1d789bb1bc625140eb80bf0a5901361b88db306e2395c026804f106615c2027c0010712011c0a98031005e003c341857300162d5c5918b3918ca26e44e5820f00c62d3a026c0010062018c1c48073001e259400a84d500773bfc56740318d5a1be40a3803100c600c43428701135600ec38080d102a600c4342804d005e003c00083891ae620cc59780731d6219f44e38945007e02fc0eb8627156d013601d803101b625943428c6680631c040188b6a80970d340eb8c45138a271c4e48dc1128a21ac23386d109a60b8416f8567075900ee018802f001e00041c48683001600ec0258b4f164a19d44b28b6d052a25c467583eb06a9012e341800b005e003c000838900c6012c1b78d7319c2212c5918ab724ea41540238ce902a5012e031849f0082011c0a98efb008b1a0c017862b093e003c000838908da022c1778c6480871a0c005800f00020e2493a83e080831a0c005802f001e00041c4807310961f5c61d86c716463c0c55b403ba85e1a14a178683001600c4017800f00020e245a78b251572341c6268341109600e602384a302a500c6017800f00020e242da80310076054c01c86830ae6002c5918b5b18ca26e44dd8dc1128a41a459c942f289d00e601d8153005e010400083890cde1c0401c404180821be47ee8003285e00c401d8153005e1c045ac8b450ada1d4c0628adc808300c42da803b09aa00bc3378001071220cc5678072807f1b443668627269100ee01880470076000c039800107121fac007802f0cde3c244e18ceb0dba1a0c005814f0df2163a01dc04700e600bc337800107123c244e28dc10b6a00c40238073005e19bc000838917ca513a018c6f900621c04007804701e20344425807680631c044b2803080732b0c2c3838f165d00c67768153005e19bc0078139139625cc01887ff1b7100c60a9802f0272255c6ef80010712127c6b18b2e805f003c5c5800f006203a400780d7007200bc0078b2900020e244be86830fce002c1d78b530bb6338463f834102fa4ef457b800711e2242c6028d4100e6011c0c689b911ce0c640938d58807300e40078b65005e0494000838902fa1f4c6e089c5007601cc3f5911a807700041c4804702a61fb40078b29005e0d34182817d07e62d9201cc00f04a900de3568914805f003c12a802e8063003c7c2402f801e2af4017916717121bec806402f801e2af401c802f0bd200da017c03b0062003c01790068077003c01c80218002008201cc00f157a50bc12c4037801e00c400083891b261e72018c00f16521a0c01b803112162b6c00083891e4a2e2a01bc00f157a1a0c0058ec516a500c60078abd00162d4c2fa80010712001c7538af6805f003c55e871f000220cc01788f11fba092a017c83310aa3f74419871f001e2ca4000838915b6002437d8571170a28dc57b402d801e0004308402380020e241d482ff0fda0b4a00cc6812561003e012800b00f201cc00083890fa2003c59183ff004600b457880190df22d6c5aa876b02c2425a00cc025001601e4039801516ae054c63f85e10bee2d3c00c8b38805b008c012800b001e27cc591802d1f762ada016c0250002) (ReplayFast.packedGroup 6 0xde412f82091ad1007600d8019002200bc007800107122bfc055802306820fec00e916715f22bbc3ec8ec50ada2bc4005868310661bec03980d10dd2189c0a940238022006400780ab00020e241fc801b005e008c57c802d00e605b416389c51d8a459c4e58af11176383a016c01100322bcc00d8001211600bc02382a71d8a3f7457888330159009e00083890fda1fac334401d80222bfc00d801d07f5008e0088aff00322bcc000838907f2006c845802f004601cc0238153054e459c577856d018a3b1457840238022006457f801b005e0b1c00ed1672135006e00d801c803f1154049401b80361be400d8efb003600443e58011003200041c4800f008e15541d4801f206a1ddc00d401f803600041c48047002200640078555003e00bc485890f000e251434188330e0231345b580b90cde1894967401b8036004400c80010712003c023855515f62cb49668adf1e2a1d5c196401b802200640008389001e011c2aa8153003e1644017871f00461a0c9118451256a19d4315800700361b7c0f5890b008a0124059843480471c7c011401f804e007c00e4027805a1a0c37c8026805b0074023803902a5009e00e80470022003c0008833005a1c04443401f803e008e004843c803f007402381530d06013c00d400980321bec0044019803e008c00c80270e3e00544be8040803f009c38f801f1fa5008e008803f009620cc01187d906f617a46c94023809600fc00c80270e3e00540a980110086014c598802315fd014e00083890032009c38f801502a61fb400f80112116003c0298b2309f202dc0314053801e0044000908b07120064013871f002a054c3f6801f00c200bc0358eaa809700041c48019004e1c7c00a81530fda16d4008802f001e1a0c2b9800b256a131493a8af1164626e44de83430566370443588e100b9010e4199044807f00041c48019004e1c7c00f8011001e00fca89879c804f006400f8011001e009c00a8fd32a262602013c6f9004e007c63340398016013c59140279df600040078011003e006401c80430d06544ca73897d29ca426c0008389001e00bc008908b003e006401c80730e92010c341951329ce09fc013897d29ca06b429340278fd62bc459189f3167206e455b83a9121e075c0258027185a25146ab804d81762452021c07300020e243f58749003216d4008908b005e002c95a8af1164627cc1a18007090623c448589c31536017201cc019008e1c0401c8041aa26010201cc04700320044007800112fa20cc4c4401980323fc400c871f0035006600f85b5001e00e438f80050032036c2f3401980020e2401c801f0b6a1c7c0028018807300041c483f90bb6007c01c8fd31d72010a01cc6f9002200bc00780010712013402980db2a261a0c199827f00722aba029c011003e090a026c01f009a014c3bb8fd280a700bc1a1800107120fe42ed801f0022422c06d86830fce001c6028073008e054c31582b301aa3b1406f404d803e00bc0008389009a000c29680df03ae1772026c00107120fe400f8f15121a239c51b85c6803f014c00f8c3a809300bc0088d4700020e241fc87ed21161f4495a862b14ae248c0ba878b11120acc4dc8065017a075456e88e70af21634219401f80220124026805300ae0154000838907f2011c0a987ed005e003c4198683008a488c3158003003e113415e405781fa313202ac04909322b42029c04d0bca0154591800b00a50156024804d008e054c2f2804f00a7364c341404f80020e241fc87ed002200bc005862b16b62bc42268ad4809300041c4804d008e054c3f688110b6a0044845802f12f61a0c00592b50c56295c4dc89bd11ce3704435804f24ea2bc459183430632012402e404f805e0004026881112f6004434192b5008e054c52b89bd10d626e46e088e70332179484583891a0e3b141a09063186a006c18c820907f226a46ac8ef701aa08c408282dd0b5e064c61f404d8022003c00083890f3a01340078332809b0004007801107121e74a89804d0022003c000838900e61e74a89827f0fd61d242f2908b09861c042e885cd180a25640828677009e0344357404f89f20cd4456404d8002003c00894e700e60e243f58749211600bc00a81530cfa413c4e4886b04b606e43c78581045d010e0088afb001e00041c4918d121a242c47380070d06036c02b8fd30af62fda01dcb23169e2adc1d480358fd60ffc7b6403180020e24023815310661524341401d80020e2400cc00f0f3a0046026801d06de00d4670801116b20074008803b01e2003c0188019009e19dc1b780350086002c3418833184e43e426b944b05b235fa027c01d006200641b780350076010c00880f105f6054c017800f0d06467c2b9800b225625c490e404399c200fa01dc01d0032117201ac019002200c401a86830012014a01ac031003a006402c83e7002200bc00780010712002c33a8dbb006a00ec5a78b25000a424c039403b80020e240178031006a004400e801900b20f9c6dd800f0c5219d40b384ad165e1fbc18283f9075e1b7c6d288010b0e199201acb2d15821b7c5b4401d803200c47e94019806a0064018836f0ffe35cc6398223002a3a6c00e403585d60066008801902a6010c0058683001a16040b3800107120c1444589c5007635cc4198eb100e5006600881670062003c0008389008e)) (q (ReplayFast.packedGroup 6 0x1a0c0128009108203cc59d86010bbe344c4578aee803330840044013803a004c00780188037000400d86828033002441d8c0b19a6006200dc00b05a9006600480190cee107c00f4019805220443aa800919ae20ec03c804700361a0c00c84d7074e4c2200cc00900f220443aa8cd700361a0c80c8375005220ec38087bd003218940158b671572056456b402b801220ec689805e805320443aa800919ae01e4013800107122bcc0558c211d422aba00ec009002620ec007871119a6335c37d801f003a2bf200fc0790ce500765b580790012335c408875500361a0c5ac883b1a262b0a00dc0010712002c33a8b4f156e2bc400f8d848027003c039801305d600041c4840d00122b9438883750d3a373c341800b169e0c242d984bd02a5004e00780130012000400d868300162d5400e854309ba482a00ec00f001627cc5a7807300020e242068305001219d45a98869138a270c04b8dc1139633ac47d8f2f1f024ed418b83110e22246455b830916b6170c6c290a90ed611ac22b848b03e21c4a00dc00900020e2462f869d0b461e7200cc01509aa009c0008389169e3a8455b4013801200f42f280010712004c03780cd0515004e341800b24dd003e0098009001e2cec00c8445168900660078b3b001201cc350800f16763384000838915de002400c88410d06001c4e188f1001e2cec1a0854e803300041c48aef0032003c59d800919ba0dd40284019801e2cec2ed8009004e00041c4802520a609ac8458aef156a10341a3828c801f00240008389001e004c59f8079004a211413588610bda01cc3ed8ab521162bbc2068341000e294a009c5f100121f741ba836b00261f5a00bc8a31711004e00480010712211441d879c801f003c008c8e90011003e008800f0d8600240008389189a341c41d821c801f00440008389060a19bc0048ad3156a04341a8800f02a6161c09c86a712ae01cc6ef883b18120cec1fb8237168608d45a2400f8002003c1c4401180020e24182866f0012009c1ba8d07156a2d1c4f7810d0022054c02380f300e61a0c20688190bfe27144e18dc1139633ac47d90a90b7e162c2c4837d1e5e306c48f8457047607d425a8393011e0572008c001071204e44e589c5002221a4039401199de0022007c0470d3201ca004c0010712003c01780110032006c124800915da2c9414b801d04fe2acc08680131642005c5918c4d04da01cc0238153106604e4341801f800e253a00bc10d0f5a3634070863707620ecc014887280270024598802f0ada134400c8b25003a2acc086801104fe003c14b8aed00360924000838904da01cc02381530062005c09c894f12a6255c4e580ef10aa263c6ef89730ab2390405f88710c4a1e344068809074e1da43e38739002635a200ec009003600747628b22803b00bc00c8009164a00041c4800f003a01cc43489c7128a2cc400d801115da270c8b38b210ada0a5c3688a8711f627144e58749024a27ac84580270afe267c0c4808905060ddc1d882690715007600d8379001200745908eb31a0e20cc0568b22803b011c00d801f002f00bc00c8009166215b4007829700222bb400083890d06216c29b40098036006400b807300120074092802b0d06002c7628b4e804700145b4401d801200bc008801900020e24007801700e6011c2aa8153003a0ea41fc8027157231e472881d71216243c07b8007128a1a0c4198c4d167613d414a40098002002400b8073008e054c2c380112116009c4454009805e00041c4800f002e01cc0238153003a0ea400d890d1372350452b8683106600243808fdd0ff9002600b8073000200bc00e83890752011c0a980110032003c2aa89b914ae1a0c1fc890d012a00240118abf0e5e096a011c01700e60004017801d07120ea402381531372295c01186828057006455c80238036007e4198fdc802f00041c483f90032003c0138017138a00dc88d4017803a00bc1a1800107120ea41fc8019004e005c00f867d0d0e008c55c8e51185a0132011c0190036003c00f805b0d06204477f802f0d121a1c33e801700020e241fc8dc1003a0d0c008908b0752239c18c80c11e2e049413183651a862d3c65f889b1ac24e3a00fc019002e00741a180110002422c6e0905f04620e241d488e71ad208241fc801b001e009c784865113920de44358114802f007400b834300020e241d488e71ad208341fc8dc10022422c18c80c120be00ac017801b04920064337803510d2270c4e4886b077a007c0168591086616249f3401f803a0d0c000838907f200bc1d48869139221ac21c82dd11ce35a46e080112116417c118820900360de412f4017803e00bc00e834300020e241d483f90036092400c80112116003c0138b67172e45a4501850110d21a646e38abf138a270c4e48111021e272c47d886b0716005c0fa916716821ce4049401f80020e240118f09003e2712011c0191022003c02d8eff043e1a0a00fc01d06860044000908b1b82417c11888e7003e0e241d483f90036006400780271e1219444e4802310d606c200fc02f003a0d0c000838907520fe400d82490022422c01387d10cde21a434c89c5138627240328111021e371c47d800710d6005c1c5868303ea087c0a985871396007a016c869139221ac1a183a9002e27144e58699021e04441fc803b0afe007a011c0010712) (q (ReplayFast.packedGroup 6 0xa000c0011781000e5d58001801200140008cd700e500060048003000e228c341801102a600140008965003a002c43080270712103440c89c51396005400680270012000c00388a3001600041c4840d1032271c4a289c513961a0c0088153001e18ac7058dcb0a59003601380090006001c451800510c2002c0008389081a20644e389450d0600440a9801d001e2d943e18b6c800f00140068d73000e008a006c0070026003400881530012009c420883b0d06467c0518072800f1be40034013800a000c004886117110046008800700060024002836b0df203c411540118e02001e003801102a5001e0048003000e00640038013172600745b48ba1001200140018861170e003c315827d0629004e00480050006003c26884791fa50046003801d16d20024002800310c22e1c0008389008e25940398ac1002211e40098ade8023001c00781951741002e0018009000a0dac6708677000e0024002800310c219d416080110012001400188610cea006c77f4007800e002c2968739001d002e007931d002e1c7c0048005000611e4005856f003b0024002836b19c2000a005c71f000a00240018479003a01cc430800f004e00041c484ad2a6e1034005401d80120014001836b008e054c41d858719ba15ba00bc0170e3e0024002800306d63384001800500122b5c23c856e802f00041c4801d00e6103400b401d800a335c0044017801e16d40048005000621840138017171625b470481530cea006e0798682802f003c01389d480270d4439e400b821a17fa003c741001d000e00480050b46001c00186830026002c5aa8745001d004e003800300261a0c005800f0e721be45ab40138012168c00240078012001400f8007000a003c2688009002601cca5180310c01004e0028009003a001c408800f09a20004009882712de31d4075401386ce2d62003c009285200160008005004a004c00580790012211401540058012001c002869d0041001e0028073002600041c4868300162bc400389c3035e00041c486830026002c578800712e223c417f8b53001e1344127800500e6005ca898759156e1b4c1a38f17024e095a00bc0130d06002c0168005802600140048cef002e1a0c0058af115aa0d1437c801a802f00143808009000a005c009800f008e1be426a80012116054c0138b8916b2189c3f9401581222af2009c01500260014004802700020e240148ec519de1a74754807321161a0c20686750142206438091ab1386256407883b509c900a60098023801e134463340158026001400784d1001200041c48033002a1a0c06d879d002f039407140158026003c2688009002a33bc633401580261fbc00784d1006600041c4811b0f39004e37c80048023038c3414005800a011c0398015002e008c0098010802f005c0024023800a00240798683001e19d401190c115f5008e023800901e61a0c039802700020e241ab89c3253d005e00a8ea90011004e002804700e600243618015000223a41998336800b054c00980170d8600145788023005219f40398031001100a600980170d8600145788023001200bc0148031888a2d62014c013000a2bc43418029002d00be361802316ae003c004802710822d6c5ac84450f7a01cc3128d30805b0004905402980020e2400389710d86003c2688826804700041c482ff16ae003c01384d5169e3b74a3f8d22800b005c361800f0012001401480730046228c27883f7116a1ce401480730012005c0028ec10d86054c013800107120b045b48ac10b0e3a82011c02900e6001400784d1004600140a980170d0618ac3618675001200a40398ec1001e134400083890b0e131c4e5897320d20e02014c005002e054c007802700020e2420680290d061b145798afb09ca2752014c001071210340028153002e1b0c0078009004e228c31188b5001a0ee44b68b6a800b005c361800500e6176c0a9800900020e2401486230d061b1469090a08053000400b86c3000a01cc0a9867d0bb6003c26880090712185c33181051a4200a434186c5214100a60008389081a002401388a3191a00341a0857480331a0c4518b9e800b16d400784d1001211140028b9e802f004c00784d1003216d40148b53170e00440028072802300440008389081a176c9de8af7001e13440048abd0c2e0d1c3318105067223c400380170d0500a6009802900f2002442280010057339c90540298012211461d401982a600ac00c802d00522bf2016c153005600645c4402b801200041c48841108a20ec3418af7170e2d945c58073000e270c2cc40198026054c00784d1001200041c4801900f201cc0148af315e22bec2728f410d1617b45578d21081a1a9c264402980f201cc012801302a6003c268800900020e24003894f0052161c345802b16ae3c64263402b82a601e40398013005200041c48025000e253c65e800e805300041c48025000e23c403c807300122d3c78c85ed15721f6c206834706ea246a00cc01302a6003c004800107122d4c57b8b8716ca228c2c386830cea001c4a78d22802700240098cef001e13447e940138012002c3418841004a000433c8388801f00240008389001e004c59c800b0d06009400c80290d3a1e72014c009001e004c59c801f801600762d186828033002400c844500262d1200cc01300322ad40078b390016) (ReplayFast.packedGroup 1 0xa001c0018000800f000400387010369001e0a38000800b1bec00240038e02000a002c3b703fa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2022970 : (runProg 6 (evenMask 217) (s2022970,get4 s2022970 0) p2022970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h27 h44 h52 h53 h58 h59 h64 h91 h113 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2022970 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3198,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z828 65) 113),Z3924,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u27 Z1539 27),Z2271⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z3993,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,Z2387⟩,⟨⟨Z472,Z3598,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4060,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u6 Z648 6),Z3780,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1431,Z4138,Z1431,Z1431⟩,(R u57 Z2070 57),Z2797⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3941,Z884,Z884⟩,Z1575,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4009,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1742,Z2414⟩,⟨⟨(R Z525 u91 91),Z3645,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1307,Z4090,Z1307,Z1307⟩,(R u70 Z1935 70),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z691 7),Z3858,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1478 u125 125),(R Z4154 u120 120),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3303,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3959,Z928,Z928⟩,Z1614,Z2346⟩,⟨⟨(R u1 Z376 1),Z3491,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z4026,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,Z2434⟩,⟨⟨Z567,Z3696,Z567,Z567⟩,⟨Z1375,Z4106,Z1375,Z1375⟩,(R u7 Z1971 7),(R u52 Z2657 52)⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,(R (R Z2194 u44 44) u59 59),(R u52 Z2871 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1000 u116 116),Z3975,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1639,Z2368⟩,⟨⟨Z437,Z3548,Z437,Z437⟩,⟨Z1172,(R Z4043 u53 53),Z1172,Z1172⟩,Z1840,Z2469⟩,⟨⟨Z610,Z3741,Z610,Z610⟩,⟨Z1391,Z4122,Z1391,Z1391⟩,Z2005,(R u113 Z2739 113)⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,Z1519,Z2255,(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3205 u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3928,Z845,Z845⟩,Z1544,Z2283⟩,⟨⟨(R u7 Z293 7),Z3386,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2392⟩,⟨⟨(R u27 Z480 27),Z3614,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4078,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1901 u69 69),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u70 Z661 70),Z3823,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1449,(R Z4142 u53 53),Z1449,Z1449⟩,(R u57 Z2078 57),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3945,Z894,Z894⟩,(R Z1583 u91 91),Z2331⟩,⟨⟨Z315,Z3437,Z315,Z315⟩,⟨(R u70 Z1100 70),Z4013,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,Z2419⟩,⟨⟨Z533,Z3653,Z533,Z533⟩,⟨(R (R Z1319 u89 89) u122 122),Z4094,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),(R u113 Z2632 113)⟩,⟨⟨(R u7 Z700 7),Z3862,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1482,(R (R Z4158 u53 53) u120 120),Z1482,Z1482⟩,Z2161,Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3313,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3963,Z951,Z951⟩,Z1622,Z2354⟩,⟨⟨(R u1 Z386 1),Z3501,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1142 71),Z4030,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,Z2444⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨(R u27 Z1379 27),Z4110,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1977 7),(R u52 Z2661 52)⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,Z1502,Z2203,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3337,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1006,Z3979,Z1006,Z1006⟩,(R u1 Z1653 1),Z2374⟩,⟨⟨Z446,Z3568,Z446,Z446⟩,⟨Z1184,Z4047,Z1184,Z1184⟩,(R Z1848 u116 116),Z2477⟩,⟨⟨Z618,Z3754,Z618,Z618⟩,⟨Z1412,Z4126,Z1412,Z1412⟩,Z2022,Z2753⟩,⟨⟨Z789,Z3912,Z789,Z789⟩,Z1525,Z2259,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,(R Z3932 u120 120),Z860,Z860⟩,Z1550,Z2301⟩,⟨⟨(R u7 Z297 7),Z3412,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),Z4001,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1721,Z2399⟩,⟨⟨(R u27 Z493 27),Z3619,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1275,Z4082,Z1275,Z1275⟩,(R u6 Z1915 6),(R u52 Z2554 52)⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1453,Z4146,Z1453,Z1453⟩,Z2117,Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3951,Z898,Z898⟩,Z1590,Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3445,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4018,Z1110,Z1110⟩,Z1760,Z2424⟩,⟨⟨(R Z552 u44 44),Z3661,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u27 Z1334 27),(R Z4098 u120 120),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1950 70),(R u52 Z2649 52)⟩,⟨⟨(R u7 Z706 7),Z3868,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1486,(R Z4162 u120 120),Z1486,Z1486⟩,(R (R Z2168 u105 105) u122 122),(R Z2856 u120 120)⟩⟩,⟨⟨⟨Z163,Z3318,Z163,Z163⟩,⟨(R u52 Z964 52),Z3967,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1628,Z2359⟩,⟨⟨(R u65 Z405 65),Z3512,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z4035,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z578,Z3719,Z578,Z578⟩,⟨(R u27 Z1383 27),Z4114,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1993 71),(R u52 Z2665 52)⟩,⟨⟨Z751,Z3898,Z751,Z751⟩,Z1510,(R (R Z2220 u105 105) u123 123),Z3052⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z3983,Z1032,Z1032⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨Z454,Z3574,Z454,Z454⟩,⟨Z1194,Z4052,Z1194,Z1194⟩,Z1852,Z2484⟩,⟨⟨(R Z627 u69 69),Z3759,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1417,Z4130,Z1417,Z1417⟩,Z2035,Z2768⟩,⟨⟨(R u1 Z795 1),Z3916,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1530,Z2263,Z3168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3234 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3936,Z875,Z875⟩,Z1563,Z2317⟩,⟨⟨(R u71 Z303 71),Z3420,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),(R Z4005 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2410⟩,⟨⟨Z507,Z3635,Z507,Z507⟩,⟨(R Z1292 u58 58),(R Z4086 u120 120),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1923 6),(R u113 Z2577 113)⟩,⟨⟨(R u70 Z677 70),Z3839,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1462,Z4150,Z1462,Z1462⟩,Z2135,Z2823⟩⟩,⟨⟨⟨Z88,Z3296,Z88,Z88⟩,⟨(R u27 Z909 27),Z3955,(R u27 Z909 27),(R u27 Z909 27)⟩,(R Z1609 u64 64),Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3472,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4022,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,Z2430⟩,⟨⟨Z559,Z3670,Z559,Z559⟩,⟨(R (R u27 Z1345 27) u59 59),Z4102,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1962 7),(R u52 Z2653 52)⟩,⟨⟨(R u71 Z721 71),Z3876,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1491,Z4166,Z1491,Z1491⟩,Z2185,Z2863⟩⟩,⟨⟨⟨Z189,Z3323,Z189,Z189⟩,⟨Z991,(R Z3971 u120 120),Z991,Z991⟩,Z1635,Z2363⟩,⟨⟨Z425,Z3522,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4039,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1821 u44 44),Z2465⟩,⟨⟨Z599,Z3733,Z599,Z599⟩,⟨Z1387,(R Z4118 u53 53),Z1387,Z1387⟩,(R u71 Z2000 71),Z2730⟩,⟨⟨Z760,Z3902,Z760,Z760⟩,Z1514,Z2251,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3373,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z3989,Z1041,Z1041⟩,(R u113 (R u65 Z1685 65) 113),Z2383⟩,⟨⟨Z463,Z3589,Z463,Z463⟩,⟨(R Z1213 u120 120),Z4056,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1880,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R u6 Z641 6),Z3764,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1421,Z4134,Z1421,Z1421⟩,(R Z2060 u120 120),Z2784⟩,⟨⟨(R u1 Z809 1),Z3920,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1535 27),Z2267,(R (R Z3181 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3199,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3925,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1540 27),Z2274⟩,⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),Z3994,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1701,Z2388⟩,⟨⟨Z473,Z3602,Z473,Z473⟩,⟨(R u57 Z1226 57),Z4061,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1892,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u6 Z650 6),Z3787,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1438,Z4139,Z1438,Z1438⟩,(R u57 Z2072 57),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3942,Z886,Z886⟩,Z1576,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1743,Z2415⟩,⟨⟨(R Z526 u91 91),Z3647,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1312,Z4091,Z1312,Z1312⟩,(R u70 Z1938 70),(R u52 Z2604 52)⟩,⟨⟨(R u7 Z694 7),Z3859,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4155,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2154,Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3306,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3960,Z931,Z931⟩,Z1617,Z2348⟩,⟨⟨(R u1 Z377 1),Z3495,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),(R Z4027 u53 53),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,Z2435⟩,⟨⟨Z568,Z3707,Z568,Z568⟩,⟨(R u27 Z1376 27),Z4107,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1973 7),(R u52 Z2658 52)⟩,⟨⟨(R u71 Z730 71),Z3882,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,(R (R Z2195 u44 44) u59 59),(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3331,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1001 u116 116),Z3976,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨Z440,Z3563,Z440,Z440⟩,⟨Z1174,(R Z4044 u120 120),Z1174,Z1174⟩,Z1843,Z2471⟩,⟨⟨Z612,Z3746,Z612,Z612⟩,⟨Z1392,Z4123,Z1392,Z1392⟩,Z2011,Z2742⟩,⟨⟨Z784,Z3907,Z784,Z784⟩,Z1520,Z2256,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3206 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,(R Z3929 u53 53),Z847,Z847⟩,(R u27 Z1545 27),Z2297⟩,⟨⟨(R u7 Z294 7),Z3388,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1715,Z2394⟩,⟨⟨Z481,Z3615,Z481,Z481⟩,⟨(R u57 Z1234 57),Z4079,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R u113 Z2537 113)⟩,⟨⟨(R u70 Z664 70),Z3824,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1450,(R Z4143 u120 120),Z1450,Z1450⟩,(R u57 Z2080 57),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3946,Z895,Z895⟩,(R Z1585 u91 91),Z2332⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3439,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z4014,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2420⟩,⟨⟨(R Z549 u44 44),Z3654,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4095,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),(R u113 Z2636 113)⟩,⟨⟨(R u7 Z701 7),Z3863,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1483,(R Z4159 u53 53),Z1483,Z1483⟩,(R (R Z2164 u105 105) u122 122),(R Z2853 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z3314 u120 120),Z141,Z141⟩,⟨Z952,Z3964,Z952,Z952⟩,Z1625,Z2356⟩,⟨⟨Z391,Z3505,Z391,Z391⟩,⟨(R u71 Z1144 71),Z4031,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,⟨(R u27 Z1380 27),Z4111,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1978 7),(R u52 Z2662 52)⟩,⟨⟨Z745,Z3895,Z745,Z745⟩,Z1506,Z2214,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1009,Z3980,Z1009,Z1009⟩,(R u1 Z1655 1),Z2376⟩,⟨⟨Z450,Z3569,Z450,Z450⟩,⟨Z1186,Z4049,Z1186,Z1186⟩,(R Z1849 u116 116),Z2481⟩,⟨⟨Z619,Z3756,Z619,Z619⟩,⟨Z1414,(R Z4127 u53 53),Z1414,Z1414⟩,Z2025,Z2764⟩,⟨⟨Z790,Z3913,Z790,Z790⟩,Z1526,Z2260,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3933,Z863,Z863⟩,(R u27 Z1552 27),Z2304⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4002,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2401⟩,⟨⟨Z496,Z3620,Z496,Z496⟩,⟨Z1283,Z4083,Z1283,Z1283⟩,(R u6 Z1918 6),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u70 Z673 70),Z3833,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1454,Z4147,Z1454,Z1454⟩,Z2122,Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3291,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),Z3952,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1593,Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3446,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z4019,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,Z2425⟩,⟨⟨(R Z553 u44 44),Z3663,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u27 Z1336 27),Z4099,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1951 70),(R u52 Z2650 52)⟩,⟨⟨(R u71 Z714 71),Z3873,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1487,(R Z4163 u120 120),Z1487,Z1487⟩,(R Z2169 u122 122),(R Z2857 u120 120)⟩⟩,⟨⟨⟨Z164,Z3319,Z164,Z164⟩,⟨Z972,Z3968,Z972,Z972⟩,Z1629,Z2360⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3517,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1152 71),Z4036,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z579,Z3721,Z579,Z579⟩,⟨(R u27 Z1384 27),Z4115,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1994 71),(R u52 Z2666 52)⟩,⟨⟨Z752,Z3899,Z752,Z752⟩,Z1511,(R Z2221 u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z3984,Z1034,Z1034⟩,(R u113 (R u65 Z1676 65) 113),Z2380⟩,⟨⟨Z457,Z3575,Z457,Z457⟩,⟨Z1200,Z4053,Z1200,Z1200⟩,Z1853,Z2485⟩,⟨⟨(R Z628 u69 69),Z3760,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1418,Z4131,Z1418,Z1418⟩,Z2042,Z2770⟩,⟨⟨(R u1 Z798 1),Z3917,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1531,Z2264,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3235 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3937,Z876,Z876⟩,Z1564,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),(R Z4006 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1733,Z2411⟩,⟨⟨Z513,Z3637,Z513,Z513⟩,⟨(R Z1293 u58 58),Z4087,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1924 6),Z2586⟩,⟨⟨(R u70 Z679 70),Z3840,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1468,Z4151,Z1468,Z1468⟩,(R (R Z2138 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3297,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z3956,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1610 u64 64),Z2342⟩,⟨⟨Z368,Z3483,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4023,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1774,Z2431⟩,⟨⟨Z561,Z3672,Z561,Z561⟩,⟨(R (R u27 Z1346 27) u59 59),Z4103,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1965 7),(R u52 Z2654 52)⟩,⟨⟨(R u71 Z723 71),Z3878,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1492,Z4167,Z1492,Z1492⟩,Z2188,(R u52 Z2865 52)⟩⟩,⟨⟨⟨Z190,Z3324,Z190,Z190⟩,⟨Z994,(R Z3972 u120 120),Z994,Z994⟩,Z1636,Z2365⟩,⟨⟨Z431,Z3524,Z431,Z431⟩,⟨Z1158,Z4040,Z1158,Z1158⟩,Z1827,Z2466⟩,⟨⟨(R Z601 u5 5),Z3735,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1388,(R Z4119 u120 120),Z1388,Z1388⟩,(R u71 Z2002 71),(R u113 Z2733 113)⟩,⟨⟨Z761,Z3903,Z761,Z761⟩,Z1516,Z2252,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3990,Z1045,Z1045⟩,Z1693,Z2384⟩,⟨⟨Z466,Z3591,Z466,Z466⟩,⟨(R Z1214 u120 120),Z4057,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1881,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨(R u6 Z642 6),Z3775,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1422 u91 91),(R Z4135 u53 53),(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R Z2061 u120 120),Z2787⟩,⟨⟨(R Z814 u49 49),Z3921,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1536,Z2268,(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3200,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z834 65) 113),Z3926,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R u27 Z1541 27),Z2276⟩,⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z3995,Z1057,Z1057⟩,Z1704,Z2389⟩,⟨⟨Z474,Z3603,Z474,Z474⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4062,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1895,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R u6 Z651 6),Z3789,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1440,Z4140,Z1440,Z1440⟩,(R u57 Z2074 57),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3247,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3943,Z889,Z889⟩,(R Z1581 u91 91),Z2329⟩,⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,Z2416⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,⟨(R (R Z1317 u89 89) u122 122),Z4092,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2613⟩,⟨⟨(R u7 Z695 7),Z3860,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4156,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2156,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3309,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z3961,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1619,Z2351⟩,⟨⟨(R u1 Z379 1),Z3498,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),(R Z4028 u120 120),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2437⟩,⟨⟨Z569,Z3708,Z569,Z569⟩,⟨(R u27 Z1377 27),(R Z4108 u53 53),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1974 7),(R u52 Z2659 52)⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R Z2196 u59 59),(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3333,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1002 u116 116),Z3977,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨Z442,Z3564,Z442,Z442⟩,⟨Z1178,Z4045,Z1178,Z1178⟩,(R Z1846 u116 116),Z2473⟩,⟨⟨Z613,Z3749,Z613,Z613⟩,⟨Z1393,Z4124,Z1393,Z1393⟩,Z2016,(R u113 Z2745 113)⟩,⟨⟨Z786,Z3908,Z786,Z786⟩,Z1522,Z2257,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3207 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,(R Z3930 u53 53),Z854,Z854⟩,(R u27 Z1547 27),Z2298⟩,⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z3999,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1716,Z2396⟩,⟨⟨(R u27 Z484 27),Z3616,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 Z1235 57),Z4080,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),Z2541⟩,⟨⟨(R u70 Z667 70),Z3825,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1451,Z4144,Z1451,Z1451⟩,(R u57 Z2081 57),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3947,Z896,Z896⟩,(R Z1586 u91 91),Z2333⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3441,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z4015,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,Z2421⟩,⟨⟨(R Z550 u44 44),Z3656,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u27 Z1328 27),Z4096,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1947 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3864,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1484,(R Z4160 u53 53),Z1484,Z1484⟩,(R (R Z2166 u105 105) u122 122),(R Z2854 u120 120)⟩⟩,⟨⟨⟨Z161,(R Z3316 u120 120),Z161,Z161⟩,⟨(R u52 Z955 52),Z3965,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1626,Z2357⟩,⟨⟨(R u65 Z396 65),Z3508,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4032,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1796,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z576,Z3716,Z576,Z576⟩,⟨(R u27 Z1381 27),Z4112,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1988 71),(R u52 Z2663 52)⟩,⟨⟨Z746,Z3896,Z746,Z746⟩,Z1508,(R (R Z2217 u105 105) u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3981,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1661 u49 49),Z2377⟩,⟨⟨Z451,Z3570,Z451,Z451⟩,⟨Z1187,Z4050,Z1187,Z1187⟩,(R Z1850 u116 116),Z2482⟩,⟨⟨Z622,Z3757,Z622,Z622⟩,⟨Z1415,(R Z4128 u120 120),Z1415,Z1415⟩,Z2028,Z2765⟩,⟨⟨Z791,Z3914,Z791,Z791⟩,Z1528,Z2261,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3232 u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3934,Z868,Z868⟩,(R u27 Z1553 27),Z2306⟩,⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4003,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2404⟩,⟨⟨Z501,Z3621,Z501,Z501⟩,⟨Z1286,Z4084,Z1286,Z1286⟩,(R u6 Z1920 6),(R u113 Z2573 113)⟩,⟨⟨(R u70 Z674 70),Z3835,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1456,(R Z4148 u53 53),Z1456,Z1456⟩,Z2124,Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3293,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z3953,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1595,Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3469,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4020,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,Z2427⟩,⟨⟨Z554,Z3665,Z554,Z554⟩,⟨(R u27 Z1339 27),Z4100,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z1952,(R u52 Z2651 52)⟩,⟨⟨(R u71 Z717 71),Z3874,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1488,(R Z4164 u120 120),Z1488,Z1488⟩,Z2170,(R u52 Z2860 52)⟩⟩,⟨⟨⟨Z187,Z3320,Z187,Z187⟩,⟨Z980,(R Z3969 u53 53),Z980,Z980⟩,Z1633,Z2361⟩,⟨⟨Z421,Z3519,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4037,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2462⟩,⟨⟨Z580,Z3722,Z580,Z580⟩,⟨(R u27 Z1385 27),Z4116,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1997 71),(R u52 Z2667 52)⟩,⟨⟨Z755,Z3900,Z755,Z755⟩,Z1512,(R (R Z2222 u105 105) u123 123),Z3097⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3355,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,(R u65 Z1679 65),Z2381⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨Z1210,Z4054,Z1210,Z1210⟩,Z1857,Z2486⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1419,Z4132,Z1419,Z1419⟩,Z2048,Z2771⟩,⟨⟨(R u1 Z804 1),Z3918,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1533,Z2265,(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3236 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3938,Z880,Z880⟩,Z1569,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),(R Z4007 u120 120),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,Z2412⟩,⟨⟨(R Z521 u91 91),Z3641,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1294 u58 58),Z4088,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z686,Z3841,Z686,Z686⟩,⟨(R (R Z1476 u89 89) u125 125),Z4152,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2140 u44 44) u58 58),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3300,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z3957,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1612 u64 64),Z2343⟩,⟨⟨(R u1 Z370 1),Z3486,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4024,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,Z2432⟩,⟨⟨Z563,Z3690,Z563,Z563⟩,⟨(R (R u27 Z1347 27) u59 59),Z4104,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1967 7),(R u52 Z2655 52)⟩,⟨⟨(R u71 Z726 71),Z3879,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R (R Z2191 u44 44) u59 59),(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3325,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3973,Z998,Z998⟩,Z1637,Z2366⟩,⟨⟨Z433,Z3545,Z433,Z433⟩,⟨Z1163,Z4041,Z1163,Z1163⟩,Z1829,Z2467⟩,⟨⟨(R Z602 u5 5),Z3737,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1389,Z4120,Z1389,Z1389⟩,(R u71 Z2003 71),Z2736⟩,⟨⟨Z763,Z3904,Z763,Z763⟩,Z1517,Z2253,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z3991,Z1048,Z1048⟩,Z1695,Z2385⟩,⟨⟨Z468,Z3593,Z468,Z468⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4058 u53 53),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1883,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1423 u91 91),(R Z4136 u120 120),(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R Z2062 u120 120),Z2788⟩,⟨⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1537,Z2269,(R Z3183 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3204,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z837 65) 113),Z3927,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1543,Z2280⟩,⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z3996,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,Z2390⟩,⟨⟨(R u27 Z477 27),Z3613,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4077,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1900 u69 69),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u6 Z653 6),Z3816,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1444,Z4141,Z1444,Z1444⟩,(R u57 Z2076 57),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z35,Z3257,Z35,Z35⟩,⟨Z892,Z3944,Z892,Z892⟩,(R Z1582 u91 91),Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3436,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4012,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2418⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,⟨(R (R Z1318 u89 89) u122 122),Z4093,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3861,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1481,Z4157,Z1481,Z1481⟩,Z2158,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3311 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u91 91),Z3962,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1620,Z2353⟩,⟨⟨(R u1 Z383 1),Z3500,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1139 71),Z4029,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2439⟩,⟨⟨Z572,Z3710,Z572,Z572⟩,⟨(R u27 Z1378 27),(R Z4109 u120 120),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1976 7),(R u52 Z2660 52)⟩,⟨⟨Z735,Z3885,Z735,Z735⟩,Z1500,Z2201,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3335,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1003 u116 116),Z3978,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1649 1),Z2372⟩,⟨⟨Z443,Z3566,Z443,Z443⟩,⟨Z1181,Z4046,Z1181,Z1181⟩,Z1847,Z2475⟩,⟨⟨Z616,Z3750,Z616,Z616⟩,⟨Z1394,Z4125,Z1394,Z1394⟩,Z2019,(R Z2750 u125 125)⟩,⟨⟨Z787,Z3911,Z787,Z787⟩,Z1523,Z2258,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3209 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,(R Z3931 u120 120),Z856,Z856⟩,Z1549,Z2299⟩,⟨⟨(R u7 Z296 7),Z3410,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z4000,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1718,Z2398⟩,⟨⟨(R u27 Z490 27),Z3618,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1269,Z4081,Z1269,Z1269⟩,(R u6 Z1912 6),(R u52 Z2553 52)⟩,⟨⟨(R u70 Z668 70),Z3829,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1452,Z4145,Z1452,Z1452⟩,(R u57 Z2083 57),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3261 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3948,Z897,Z897⟩,Z1587,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3443,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z4016,Z1105,Z1105⟩,Z1757,Z2422⟩,⟨⟨(R Z551 u44 44),Z3660,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u27 Z1330 27),(R Z4097 u53 53),(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1949 70),(R u52 Z2648 52)⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1485,(R Z4161 u53 53),Z1485,Z1485⟩,(R (R Z2167 u105 105) u122 122),(R Z2855 u120 120)⟩⟩,⟨⟨⟨Z162,Z3317,Z162,Z162⟩,⟨(R u52 Z958 52),Z3966,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1627,Z2358⟩,⟨⟨(R u65 Z399 65),Z3509,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,(R Z2459 u64 64)⟩,⟨⟨Z577,Z3718,Z577,Z577⟩,⟨(R u27 Z1382 27),Z4113,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1991 71),(R u52 Z2664 52)⟩,⟨⟨Z749,Z3897,Z749,Z749⟩,Z1509,(R (R Z2219 u105 105) u123 123),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3982,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1670 65),Z2378⟩,⟨⟨Z453,Z3572,Z453,Z453⟩,⟨Z1191,Z4051,Z1191,Z1191⟩,(R Z1851 u116 116),Z2483⟩,⟨⟨Z625,Z3758,Z625,Z625⟩,⟨Z1416,Z4129,Z1416,Z1416⟩,Z2034,Z2767⟩,⟨⟨Z792,Z3915,Z792,Z792⟩,Z1529,Z2262,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3233 u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3935,Z873,Z873⟩,Z1562,Z2311⟩,⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z4004,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2409⟩,⟨⟨Z504,Z3632,Z504,Z504⟩,⟨(R Z1291 u58 58),(R Z4085 u53 53),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1921 6),(R u113 Z2574 113)⟩,⟨⟨(R u70 Z676 70),Z3837,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1457,(R Z4149 u120 120),Z1457,Z1457⟩,Z2126,Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3294,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z907 27),Z3954,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1601,Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3470,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4021,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1772,Z2429⟩,⟨⟨Z556,Z3666,Z556,Z556⟩,⟨(R (R u27 Z1344 27) u59 59),Z4101,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z1958,(R u52 Z2652 52)⟩,⟨⟨(R u71 Z720 71),Z3875,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1490,Z4165,Z1490,Z1490⟩,Z2183,Z2862⟩⟩,⟨⟨⟨Z188,Z3321,Z188,Z188⟩,⟨Z985,(R Z3970 u53 53),Z985,Z985⟩,Z1634,Z2362⟩,⟨⟨Z424,Z3521,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4038,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u52 Z1809 52),Z2464⟩,⟨⟨Z590,Z3724,Z590,Z590⟩,⟨Z1386,Z4117,Z1386,Z1386⟩,(R u71 Z1999 71),Z2729⟩,⟨⟨Z758,Z3901,Z758,Z758⟩,Z1513,Z2250,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,(R u113 (R u65 Z1682 65) 113),Z2382⟩,⟨⟨Z460,Z3579,Z460,Z460⟩,⟨(R Z1212 u120 120),Z4055,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R (R Z1875 u5 5) u53 53),Z2487⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1420,Z4133,Z1420,Z1420⟩,Z2059,(R Z2776 u53 53)⟩,⟨⟨(R u1 Z806 1),Z3919,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2266,(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3237 u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3940,Z882,Z882⟩,Z1570,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3427,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),(R Z4008 u120 120),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1741,Z2413⟩,⟨⟨(R Z524 u91 91),Z3642,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1295 u58 58),Z4089,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1926,Z2594⟩,⟨⟨(R u7 Z688 7),Z3854,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4153 u53 53),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2141 u44 44) u58 58),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3302,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3958,Z921,Z921⟩,(R Z1613 u64 64),Z2345⟩,⟨⟨(R u1 Z373 1),Z3488,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4025,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,Z2433⟩,⟨⟨Z564,Z3692,Z564,Z564⟩,⟨(R (R u27 Z1348 27) u59 59),Z4105,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1968 7),(R u52 Z2656 52)⟩,⟨⟨(R u71 Z727 71),Z3880,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R (R Z2193 u44 44) u59 59),Z2869⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z999 u116 116),Z3974,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1638,Z2367⟩,⟨⟨Z434,Z3547,Z434,Z434⟩,⟨Z1168,Z4042,Z1168,Z1168⟩,Z1834,Z2468⟩,⟨⟨(R Z604 u5 5),Z3739,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1390,Z4121,Z1390,Z1390⟩,(R u71 Z2004 71),(R u113 Z2738 113)⟩,⟨⟨Z772,Z3905,Z772,Z772⟩,Z1518,Z2254,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z3992,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2386⟩,⟨⟨Z469,Z3596,Z469,Z469⟩,⟨(R u57 Z1223 57),(R Z4059 u120 120),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1428,Z4137,Z1428,Z1428⟩,(R u57 Z2067 57),Z2796⟩,⟨⟨(R u65 Z824 65),Z3923,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1538,Z2270,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2022970 ok2022970)
