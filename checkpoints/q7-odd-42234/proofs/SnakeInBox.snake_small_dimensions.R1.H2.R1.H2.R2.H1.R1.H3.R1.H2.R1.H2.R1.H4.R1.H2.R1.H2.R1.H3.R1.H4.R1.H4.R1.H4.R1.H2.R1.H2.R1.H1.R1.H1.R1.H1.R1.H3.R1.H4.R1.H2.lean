import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7315726417) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 16912621692) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311901) (lf 122060287819926)) (node (node (lf 385031) (lf 3178765) (lf 385031) (lf 385031)) (node (lf 10994736881380318609451) (lf 138551351017536) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866543) (lf 140202833862815)) (node (node (lf 3246879172297385738248) (lf 3162439) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 91880723694654925561987088) (lf 1630279) (lf 61029808365639)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 35737953558569) (lf 14832771277) (lf 1941613))) (node (node (node (lf 303109) (lf 68726725247036) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 98967321215016) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 123159866572952)) (node (node (lf 1187857) (lf 3162391) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 126458870415456) (lf 3288703013) (lf 3288703013)) (lf 292768064666468384) (lf 123710025212121)) (node (node (lf 1269787) (lf 3195229) (lf 1269787) (lf 1269787)) (lf 33538930286643) (lf 44535120453641) (lf 1908841)) (node (node (lf 53330676293661) (lf 12080701492) (lf 53330676293661) (lf 53330676293661)) (lf 101717107974313) (lf 14027448523) (lf 68726792429613))) (node (node (node (lf 40134926082057) (lf 69826371108926) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 12080332852) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244527) (lf 6241869853)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 141300197695649) (lf 9445746396616225063072)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 101716973625493) (lf 8560262138234951729288) (lf 57731139051561)) (node (node (lf 8265006124671624741008) (lf 15436144742) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064487979) (lf 6510223439) (lf 7449960551))) (node (node (node (lf 630829) (lf 141304291655872) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 139650191573046) (lf 128104984289447) (lf 128104984289447)) (lf 96114251527134608856891422) (lf 138553297830044)) (node (node (lf 30238650343447) (lf 3277107) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 42336097181763) (lf 59930162274341)) (node (node (lf 14832607389) (lf 12080685108) (lf 14832607389) (lf 14832607389)) (lf 279253966913847318) (lf 5436448843) (lf 61030211084331)) (node (node (lf 93469629776035) (lf 12483436602) (lf 93469629776035) (lf 93469629776035)) (lf 103366643761306) (lf 6241689621) (lf 110621361574202983892762670)))) (node (node (node (node (lf 286727) (lf 495455339618631728) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 98966247473176) (lf 125906229469349) (lf 125906229469349)) (lf 95509714830349899919687724) (lf 6510288921)) (node (node (lf 647215) (lf 3293453) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 125357748158536) (lf 102816082649251) (lf 102816082649251)) (lf 7084410014100092207262) (lf 1843297)) (node (node (lf 84122774184073) (lf 3293511) (lf 84122774184073) (lf 84122774184073)) (lf 864788446912544912) (lf 12027628456416746422278) (lf 495453140528414790)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 3825655833) (lf 15906611405) (lf 7315742765))) (node (node (node (lf 1351813) (lf 141304224522429) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 109962437656616) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472877) (lf 51683221266506)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 106115691421857) (lf 123710025179345)) (node (node (lf 10404224882845128286226) (lf 3244383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 3837319124235667931144) (lf 57731273498665)) (node (node (lf 87046201075363972919820304) (lf 12483354682) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 101717107875993) (lf 13893198023) (lf 130307900350637))) (node (node (node (lf 110512261243017) (lf 140203773386943) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 128654940913716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356211743) (lf 8389402717)) (node (node (lf 3556941843) (lf 3326247) (lf 3556941843) (lf 3556941843)) (lf 4228259887) (lf 9445602264933595545760) (lf 6778806307)) (node (node (lf 6241361941) (lf 1105925) (lf 6241361941) (lf 6241361941)) (lf 103366442524820) (lf 50033081294923) (lf 7047028777)) (node (node (lf 2885984291) (lf 16912539772) (lf 2885984291) (lf 2885984291)) (lf 34638576115739) (lf 6510223433) (lf 8523735143))) (node (node (node (lf 1679505) (lf 3195139) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405495) (lf 53332690034719)) (node (node (lf 10256632915856606773254) (lf 3309885) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819226791) (lf 55530505150531) (lf 486445941139210276)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 101717107859607) (lf 5436448837) (lf 61030076801067)) (node (node (lf 55528357404707) (lf 13422960712) (lf 55528357404707) (lf 55528357404707)) (lf 35738222026797) (lf 6174572564) (lf 140203773485263)))) (node (node (node (node (lf 548899) (lf 811059) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187765) (lf 6510288969)) (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 139651399532616) (lf 837765199746654370) (lf 837765199746654370)) (lf 1581121) (lf 53332690018337)) (node (node (lf 101715631349909) (lf 3244363) (lf 101715631349909) (lf 101715631349909)) (lf 3557187603) (lf 13893181639) (lf 131407277777095)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339638497305) (lf 6376005711) (lf 68726792478797))) (node (node (node (lf 188423) (lf 140754468700348) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 126455112319016) (lf 96218610196643) (lf 96218610196643)) (lf 7084401006900703232156) (lf 51683154018330)) (node (node (lf 1712273) (lf 3178785) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 141300197744817) (lf 141302345474265)) (node (node (lf 10604478619) (lf 3195235) (lf 10604478619) (lf 10604478619)) (lf 33538661720085) (lf 110514274869385) (lf 7047274569)) (node (node (lf 123708011454623) (lf 13422878792) (lf 123708011454623) (lf 123708011454623)) (lf 106115288604825) (lf 16040714439) (lf 139104127590573))) (node (node (node (lf 237585) (lf 1153061708313116862) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148527) (lf 8389369933)) (node (node (lf 3557007381) (lf 3260715) (lf 3557007381) (lf 3557007381)) (lf 7449468971) (lf 4765294659) (lf 7181459523)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 1499191) (lf 58829979639883) (lf 128108474212521)) (node (node (lf 3422871587) (lf 10201735192) (lf 3422871587) (lf 3422871587)) (lf 279256166205636634) (lf 123709085573321) (lf 8523735087))) (node (node (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 138550948364346) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372719) (lf 69825364451359)) (node (node (lf 12282224791) (lf 3277119) (lf 12282224791) (lf 12282224791)) (lf 1450033) (lf 6778593349) (lf 129757943210148)) (node (node (lf 4228112411) (lf 13422862408) (lf 4228112411) (lf 4228112411)) (lf 101167352037526) (lf 7315497029) (lf 486447590205374506)) (node (node (lf 55528894308389) (lf 15033573472) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 1777815) (lf 1144045712696983758)))) (node (node (node (node (lf 10872733828) (lf 68726792364093) (lf 10872733828) (lf 10872733828)) (node (lf 30239321546787) (lf 126454038577176) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 15101272265)) (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 15704342618) (lf 3288703019) (lf 3288703019)) (lf 35738222010417) (lf 436900847076180000)) (node (node (lf 7969822190145161576596) (lf 3178833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 1035941177416278150) (lf 130857454854310)) (node (node (lf 53328528793625) (lf 10201653272) (lf 53328528793625) (lf 53328528793625)) (lf 4362543145) (lf 7449731147) (lf 7315693613))) (node (node (node (lf 1237127) (lf 69826438225983) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 100067638165556) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 68725987057755)) (node (node (lf 1812127763) (lf 3178789) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 139653681234026) (lf 12685025453) (lf 12685025453)) (lf 141300197728441) (lf 8302034753247350751392)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 270245118056103956) (lf 128107668906181) (lf 7047258185)) (node (node (lf 123708011454617) (lf 15033491552) (lf 123708011454617) (lf 123708011454617)) (lf 864792845361676440) (lf 53331750412365) (lf 1135037413930401964))) (node (node (node (lf 368645) (lf 141304358772929) (lf 368645) (lf 368645)) (node (lf 3837174991453258285064) (lf 125356540198966) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 69823216705567) (lf 139103322218653)) (node (node (lf 98966248267908) (lf 3244337) (lf 98966248267908) (lf 98966248267908)) (lf 4058562945784431853606) (lf 6644359235) (lf 59930162520133)) (node (node (lf 12684894365) (lf 10201636888) (lf 12684894365) (lf 12684894365)) (lf 34638307581975) (lf 129206509478091) (lf 128108407095464)) (node (node (lf 3615787041520735256611) (lf 12080783412) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399583387) (lf 1008921229322190992) (lf 69826438324303))) (node (node (node (lf 253969) (lf 3211529) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 123158187999296) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117023) (lf 15101321423)) (node (node (lf 18143619768329) (lf 3178821) (lf 18143619768329) (lf 18143619768329)) (lf 35737416605737) (lf 112163609419908) (lf 1062977070777794724)) (node (node (lf 6375858207) (lf 15033475168) (lf 6375858207) (lf 6375858207)) (lf 35737953558581) (lf 13758980293) (lf 130857723322538)) (node (node (lf 88255274414894044026257412) (lf 15436226662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738221977645) (lf 1827015) (lf 1144045712428351662))))) (node (node (node (node (node (lf 286725) (lf 7315529777) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 17046683665) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 1777753)) (node (node (lf 647175) (lf 3195149) (lf 647175) (lf 647175)) (node (lf 102815948431523) (lf 139650862661696) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866527) (lf 17114587343)) (node (node (lf 3246879176145877778440) (lf 3211591) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106114751783081) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 35737953558553) (lf 15906513101) (lf 7315742821))) (node (node (node (lf 565253) (lf 68726725247036) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 100066832859176) (lf 30239724199971) (lf 30239724199971)) (lf 106115557138605) (lf 52233044189259)) (node (node (lf 139273) (lf 3211543) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 128657893703776) (lf 4094042157) (lf 4094042157)) (lf 292768064398032928) (lf 123710025212113)) (node (node (lf 50031738724379) (lf 3342685) (lf 50031738724379) (lf 50031738724379)) (lf 31339638579237) (lf 44535120437257) (lf 7047274597)) (node (node (lf 53330676293657) (lf 12214255623) (lf 53330676293657) (lf 53330676293657)) (lf 101717107974297) (lf 14027448519) (lf 110016824868412175078228012))) (node (node (node (lf 79790579942186610048679940) (lf 141304358887647) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 123157382692916) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244511) (lf 68725718605901)) (node (node (lf 29138736029715) (lf 3211559) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 141300197630113) (lf 6913040483)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 103915996881045) (lf 8560262142083443769480) (lf 860233)) (node (node (lf 8265006124671490523280) (lf 15704342535) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064487963) (lf 53331750395977) (lf 8523735147))) (node (node (node (lf 9887797121271134814212) (lf 141304157438144) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 105565599039546) (lf 101716168335497) (lf 101716168335497)) (lf 96114251527134608856825886) (lf 1826911)) (node (node (lf 30238650327059) (lf 3178813) (lf 30238650327059) (lf 30238650327059)) (lf 11745452199) (lf 4899512387) (lf 486445941139456068)) (node (node (lf 8117414157133615939732) (lf 12214255621) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279253416822489110) (lf 5167996997) (lf 59930565173323)) (node (node (lf 1351717) (lf 12885426193) (lf 1351717) (lf 1351717)) (lf 104466155389082) (lf 6174736452) (lf 140203773485287)))) (node (node (node (node (lf 548871) (lf 60480387940400) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 100065759117336) (lf 125906229502117) (lf 125906229502117)) (lf 95509714830349899919687708) (lf 729161)) (node (node (lf 9961593105864873607174) (lf 3326221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 126457259802696) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751483038) (lf 53332690051153)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (lf 3691421747) (lf 98531217785703672605851654) (lf 495453140528414758)) (node (node (lf 12819095703) (lf 17046683653) (lf 12819095703) (lf 12819095703)) (lf 35737953542185) (lf 1695823) (lf 68726792478821))) (node (node (node (lf 1613957) (lf 139104127525053) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 11275026472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472861) (lf 51683221266458)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 141300197744829) (lf 141302345490641)) (node (node (lf 10404368998033204142098) (lf 3277151) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538930286629) (lf 3837319128084159971336) (lf 860263)) (node (node (lf 123705863954589) (lf 12885426183) (lf 123705863954589) (lf 123705863954589)) (lf 106115288703145) (lf 14966972619) (lf 139104127639757))) (node (node (node (lf 6198790635083801870468) (lf 140754603065566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707362447494) (lf 138550545711156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956087) (lf 6510321693)) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 9445602264933595480224) (lf 7181492323)) (node (node (lf 6241624093) (lf 1089543) (lf 6241624093) (lf 6241624093)) (lf 101167217803412) (lf 50032947060803) (lf 128108608659657)) (node (node (lf 3422855203) (lf 17046683655) (lf 3422855203) (lf 3422855203)) (lf 32439015923739) (lf 101553310987325458780586000) (lf 7449927759))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 125356808634426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 69825498701903)) (node (node (lf 100615985504407) (lf 3162431) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 6778560579) (lf 130307766132901)) (node (node (lf 4228128799) (lf 12885426181) (lf 4228128799) (lf 4228128799)) (lf 105015642742935) (lf 6241787981) (lf 495455339820105802)) (node (node (lf 55528894275619) (lf 737297) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 50583441014804) (lf 140203773485231)))) (node (node (node (node (lf 9518817198302440767492) (lf 802866) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 10201284632) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187757) (lf 53332287234073)) (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 15033172058) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356260913) (lf 53332689952801)) (node (node (lf 119307817394325) (lf 3260747) (lf 119307817394325) (lf 119307817394325)) (lf 3959873587) (lf 127007486189767) (lf 131407277777063)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 3825639465) (lf 7449747535) (lf 68726792478765))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 128654135607336) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 1810525)) (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 138553901154406) (lf 12684992683) (lf 12684992683)) (lf 141300197744801) (lf 141302345474257)) (node (node (lf 12483526811) (lf 3309923) (lf 12483526811) (lf 12483526811)) (lf 270246767524986916) (lf 128107132035271) (lf 7047274537)) (node (node (lf 106113677893785) (lf 737287) (lf 106113677893785) (lf 106113677893785)) (lf 864792845495992488) (lf 16040845519) (lf 1135037413930598604))) (node (node (node (lf 368657) (lf 140203706269886) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 109963377180726) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148511) (lf 8389369885)) (node (node (lf 83417800140907063963435012) (lf 3309867) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243495) (lf 5033730115) (lf 7181459491)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 34638441930791) (lf 58829979607107) (lf 128108541542600)) (node (node (lf 6644097059) (lf 11274616849) (lf 6644097059) (lf 6644097059)) (lf 279256166205571098) (lf 123709085556937) (lf 69826438324327))) (node (node (node (lf 1679517) (lf 3326211) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372703) (lf 12913153249393756454942)) (node (node (lf 819742003801809030) (lf 3309887) (lf 819742003801809030) (lf 819742003801809030)) (lf 35737416622121) (lf 6778626117) (lf 1062977070777794724)) (node (node (lf 6375596059) (lf 737285) (lf 6375596059) (lf 6375596059)) (lf 855785096552431766) (lf 7315628109) (lf 495454789460115498)) (node (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 14967054535) (lf 1144045712696983726)))) (node (node (node (node (lf 1089541) (lf 8389492828) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 128653061865496) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 15101272217)) (node (node (lf 1695903) (lf 3195157) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 16912449626) (lf 3020251173) (lf 3020251173)) (lf 35738221944865) (lf 436900847076114464)) (node (node (lf 7969822186296669536392) (lf 3211601) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840787) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 53330676293663) (lf 11274616839) (lf 53330676293663) (lf 53330676293663)) (lf 4362543129) (lf 6375989319) (lf 8389501005))) (node (node (node (lf 1368199) (lf 8523726942) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 102266661453876) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808193998979228) (lf 53332555816989)) (node (node (lf 3422740499) (lf 3195173) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 139654889193596) (lf 15906250925) (lf 15906250925)) (lf 141300197728433) (lf 9445746397716005191840)) (node (node (lf 1946378261) (lf 3211631) (lf 1946378261) (lf 1946378261)) (lf 270246767524872212) (lf 8560262142083443769540) (lf 7047258153)) (node (node (lf 7084274890716363292816) (lf 15301640199) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1531963) (lf 5436465229) (lf 9298226494919463764140))) (node (node (node (lf 630789) (lf 141304224555201) (lf 630789) (lf 630789)) (node (lf 3837174995301750325256) (lf 126456051843126) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823216672815) (lf 138553499295948)) (node (node (lf 98966516703364) (lf 3260721) (lf 98966516703364) (lf 98966516703364)) (lf 11879702699) (lf 6644392003) (lf 59930162520101)) (node (node (lf 14832378013) (lf 11274616837) (lf 14832378013) (lf 14832378013)) (lf 279253966913945638) (lf 13826097355) (lf 1925227)) (node (node (lf 11208532131) (lf 12214255633) (lf 11208532131) (lf 11208532131)) (lf 104466222637226) (lf 6241853509) (lf 69826438324271))) (node (node (node (lf 385041) (lf 3227913) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 125357211287616) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309487) (lf 17114603743)) (node (node (lf 48930482233367) (lf 3195205) (lf 48930482233367) (lf 48930482233367)) (lf 3288703017) (lf 125357748953220) (lf 1892455)) (node (node (lf 3468267126628559306774) (lf 15301640197) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 31339772813353) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 88255274414894044227608580) (lf 15704342545) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 35738221977629) (lf 1826967) (lf 7449976913))))) (node (node (node (node (node (lf 548869) (lf 60480388137040) (lf 548869) (lf 548869)) (node (lf 99517413531813) (lf 17046839422) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 6510288969)) (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 13422510152) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833775) (lf 17114587295)) (node (node (lf 3246879176145877762056) (lf 3227975) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 106114751766697) (lf 56630151028807) (lf 56631493189671)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 4362543159) (lf 14832738501) (lf 8389501035))) (node (node (node (lf 1122437) (lf 141304224653533) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 102265856147496) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138589) (lf 52233044189211)) (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 138553498501216) (lf 7315267629) (lf 7315267629)) (lf 292766964886405152) (lf 141302345490653)) (node (node (lf 50031738740763) (lf 3162463) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834789) (lf 3837319128084159971396) (lf 7047274597)) (node (node (lf 87045020344130017658339344) (lf 12214919222) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288719529) (lf 14966989007) (lf 139104127639781))) (node (node (node (lf 79791760533807327459983364) (lf 141304358887615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 125356405981236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956091) (lf 68725718605853)) (node (node (lf 1677893651) (lf 3227943) (lf 1677893651) (lf 1677893651)) (lf 3288719403) (lf 7121298999747529801888) (lf 7181475939)) (node (node (lf 6241394717) (lf 3219847) (lf 6241394717) (lf 6241394717)) (lf 846777897163456660) (lf 8560262142083443753096) (lf 860201)) (node (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (lf 33539064422427) (lf 5436448841) (lf 7449960527))) (node (node (node (lf 1286289) (lf 3162371) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 109963645616186) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608588390430) (lf 53332690034767)) (node (node (lf 10256524826167014998022) (lf 3195197) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819226795) (lf 55530236715075) (lf 486445941139456036)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 105015777091751) (lf 6241755211) (lf 59930565173291)) (node (node (lf 29139809902627) (lf 12886089792) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 6174736404) (lf 131407411994831)))) (node (node (node (node (lf 286739) (lf 60480119504944) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 102264782405656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95509714830349899919622172) (lf 5973286937)) (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 128656283091016) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588483047582) (lf 53332690051105)) (node (node (lf 101715631349911) (lf 3162443) (lf 101715631349911) (lf 101715631349911)) (lf 3959857203) (lf 12027736546106405347334) (lf 468430992672604198)) (node (node (lf 14966579351) (lf 17046741118) (lf 14966579351) (lf 14966579351)) (lf 35737953542169) (lf 5436465227) (lf 59930565189709))) (node (node (node (lf 1105927) (lf 140754468831452) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 123156577386536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971885) (lf 423388948615217178)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 3984766962290204688420) (lf 138553766936676) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 141300197744825) (lf 123710025113761)) (node (node (lf 10404369013426501148690) (lf 3318163) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538930286613) (lf 3837319128084159954952) (lf 7047274569)) (node (node (lf 106113677910169) (lf 12886007872) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703129) (lf 16040714443) (lf 139104127639725))) (node (node (node (lf 7379382255801213173892) (lf 140754603065534) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956079) (lf 68725987057741)) (node (node (lf 1946361877) (lf 3195179) (lf 1946361877) (lf 1946361877)) (lf 3154468903) (lf 9445602264933327044768) (lf 6913024067)) (node (node (lf 3394471143134332141588) (lf 1106053) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 103366241058964) (lf 58829979623499) (lf 128108608659625)) (node (node (lf 6644080675) (lf 17046757502) (lf 6644080675) (lf 6644080675)) (lf 2287666513556575436826) (lf 114912858317001) (lf 7449927727))) (node (node (node (lf 1417349) (lf 3227907) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 126456320278586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 69825498701855)) (node (node (lf 10671562903) (lf 3211583) (lf 10671562903) (lf 10671562903)) (lf 16040583343) (lf 5167980613) (lf 128108474179749)) (node (node (lf 6375612447) (lf 12885991488) (lf 6375612447) (lf 6375612447)) (lf 104465954168998) (lf 7315529805) (lf 495455339820105770)) (node (node (lf 29140078370853) (lf 1187930) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 1827033) (lf 140203773452495)))) (node (node (node (node (lf 1335429) (lf 7047159865) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 123155503644696) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 6510288921)) (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 15301640282) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738356260897) (lf 53332555735073)) (node (node (lf 6789122479188201341064) (lf 3293515) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 15503794375) (lf 131407143297191)) (node (node (lf 35736342749213) (lf 1187975) (lf 35736342749213) (lf 35736342749213)) (lf 3825639449) (lf 5302214727) (lf 8389501029))) (node (node (node (lf 581639) (lf 139104060407996) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 138549740404776) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697948) (lf 6510321755)) (node (node (lf 1812111379) (lf 3244321) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 139653412798566) (lf 15906218155) (lf 15906218155)) (lf 106115557171377) (lf 123709890896033)) (node (node (lf 12483543195) (lf 3342691) (lf 12483543195) (lf 12483543195)) (lf 270246767524986900) (lf 128106595147913) (lf 57731273269289)) (node (node (lf 123705863938201) (lf 1106010) (lf 123705863938201) (lf 123705863938201)) (lf 833265998702641304) (lf 8781650092566125297862) (lf 1135037413930598572))) (node (node (node (lf 630801) (lf 141304359002337) (lf 630801) (lf 630801)) (node (lf 2066251531580122365960) (lf 12214550582) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823216705591) (lf 105181121531399715726917660)) (node (node (lf 99516339658901) (lf 3178801) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 6644342851) (lf 106993846205060452603936802)) (node (node (lf 14832345243) (lf 1187973) (lf 14832345243) (lf 14832345243)) (lf 34638307680295) (lf 12175256455500821782594) (lf 128108541542568)) (node (node (lf 3422904355) (lf 11275477032) (lf 3422904355) (lf 3422904355)) (lf 270248416591036442) (lf 8265082710607389065360) (lf 61030076833871))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 109964048269376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117047) (lf 12913288357932668928030)) (node (node (lf 1253401) (lf 3326271) (lf 1253401) (lf 1253401)) (lf 3288719401) (lf 97926681079912863791333380) (lf 127558718357668)) (node (node (lf 4228112407) (lf 1089626) (lf 4228112407) (lf 4228112407)) (lf 104465886920854) (lf 3984911095072614334532) (lf 131407546245291)) (node (node (lf 88253503491431971867082756) (lf 15302008932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860077) (lf 14967054487) (lf 1076488969238724782)))) (node (node (node (node (lf 73733) (lf 8389492796) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 138548666662936) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 14564270233)) (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 17046683738) (lf 4094009387) (lf 4094009387)) (lf 292768064666533936) (lf 436900846807679008)) (node (node (lf 7969822190145161576584) (lf 3244369) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 92484965266054652776169490) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 35736342732825) (lf 11275395112) (lf 35736342732825) (lf 35736342732825)) (lf 3825541145) (lf 7449731143) (lf 8389500973))) (node (node (node (lf 1630343) (lf 8523726910) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 105565196386356) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 6241869901)) (node (node (lf 3422773267) (lf 3227941) (lf 3422773267) (lf 3422773267)) (lf 12684992677) (lf 141300197728417) (lf 9445746397716005126304)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 103916265447589) (lf 7969930299079227113608) (lf 7047258185)) (node (node (lf 8264866511433774596240) (lf 15301927012) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399027) (lf 53331750412361) (lf 1135037413527748780))) (node (node (node (lf 368669) (lf 141304291885280) (lf 368669) (lf 368669)) (node (lf 3837174995301750308872) (lf 128655075131446) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823216672799) (lf 123160135041180)) (node (node (lf 1237015) (lf 3309873) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 441393450110713923) (lf 55531981545509)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 279253966913945622) (lf 15705145547) (lf 61030211084387)) (node (node (lf 11476967587) (lf 12215001142) (lf 11476967587) (lf 11476967587)) (lf 104466222637210) (lf 6241853461) (lf 69826438291535))) (node (node (node (lf 647185) (lf 3260681) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 126456722931776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309471) (lf 15101321375)) (node (node (lf 18143619751945) (lf 3227973) (lf 18143619751945) (lf 18143619751945)) (lf 4362477613) (lf 125358017388676) (lf 57731273482279)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 31339772813337) (lf 15906480331) (lf 129758144315562)) (node (node (lf 99517145063587) (lf 15704662122) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311925) (lf 1630359) (lf 7449976881))))) (node (node (node (node (node (lf 155655) (lf 60480388137008) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 92369177608216) (lf 125905692598437) (lf 125905692598437)) (lf 95507501207548606221221916) (lf 794713)) (node (node (lf 647199) (lf 3260685) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (lf 140200551833759) (lf 1144037465621381278)) (node (node (lf 88520954929301) (lf 3260743) (lf 88520954929301) (lf 88520954929301)) (lf 797232803100295312) (lf 56630151012419) (lf 61029808136231)) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (lf 3825655849) (lf 15906480325) (lf 7315742797))) (node (node (node (lf 1220741) (lf 141304224653501) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 105564391079976) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472885) (lf 51133398212635)) (node (node (lf 401425) (lf 3277079) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (lf 106115691421881) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3211615) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834773) (lf 3246987285079943315464) (lf 57731273498697)) (node (node (lf 87046200935750735069642768) (lf 12482723847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288719513) (lf 16040730831) (lf 130307900350669))) (node (node (node (lf 79791760605864921497911300) (lf 141304358756543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 126455917625396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356211759) (lf 6510321741)) (node (node (lf 1946329107) (lf 3309863) (lf 1946329107) (lf 1946329107)) (lf 3288719399) (lf 9445602264933595545776) (lf 6778806339)) (node (node (lf 4093878293) (lf 57349) (lf 4093878293) (lf 4093878293)) (lf 103366442524836) (lf 1663051) (lf 7047028777)) (node (node (lf 2617548835) (lf 16912449543) (lf 2617548835) (lf 2617548835)) (lf 34638576115755) (lf 6510223437) (lf 7449960495))) (node (node (node (lf 1417361) (lf 3187075) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 12482986042) (lf 128104984289445) (lf 128104984289445)) (lf 96114251522628260181950494) (lf 69825498701915)) (node (node (lf 10256632915856673923078) (lf 3277117) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 16040452267) (lf 5167947843) (lf 468429893160960036)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 105015777091735) (lf 7315497035) (lf 61030076801099)) (node (node (lf 55528088969251) (lf 13422362641) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026805) (lf 5906137108) (lf 131407411994799)))) (node (node (node (node (lf 548883) (lf 59380607877168) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 105563317338136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714816837451367415836) (lf 729113)) (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 138551887888456) (lf 129205167022243) (lf 129205167022243)) (lf 9371806279240076607646) (lf 53332690018385)) (node (node (lf 88520954912905) (lf 3195211) (lf 88520954912905) (lf 88520954912905)) (lf 3557187619) (lf 12027736546106338197510) (lf 495453140528185382)) (node (node (lf 14966841503) (lf 139271) (lf 14966841503) (lf 14966841503)) (lf 4362543157) (lf 5436465223) (lf 59930565189677))) (node (node (node (lf 73735) (lf 140754468831420) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 125355600674856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971869) (lf 50583642390554)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 139653278580836) (lf 11879686315) (lf 11879686315)) (lf 106115691323553) (lf 141302345490593)) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (lf 31339638464533) (lf 128106595147973) (lf 7047274537)) (node (node (lf 123705863954585) (lf 13422362631) (lf 123705863954585) (lf 123705863954585)) (lf 101716973658265) (lf 14966972615) (lf 139104127590605))) (node (node (node (lf 7379454313395251101828) (lf 140754602934462) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (lf 69823350956063) (lf 68725987057693)) (node (node (lf 3556974613) (lf 3244331) (lf 3556974613) (lf 3556974613)) (lf 4228243499) (lf 9445602263833815416992) (lf 6913024035)) (node (node (lf 10805813403) (lf 139269) (lf 10805813403) (lf 10805813403)) (lf 846777897163456660) (lf 50033081278531) (lf 128108608430249)) (node (node (lf 2886000675) (lf 10200743953) (lf 2886000675) (lf 2886000675)) (lf 279256166205636650) (lf 123709085573325) (lf 8523735119))) (node (node (node (lf 1679493) (lf 3260675) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 128655343566906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117051) (lf 69825364451407)) (node (node (lf 12282175639) (lf 3244351) (lf 12282175639) (lf 12282175639)) (lf 8781505959783715651750) (lf 55530505183301) (lf 129757943210180)) (node (node (lf 2080595991) (lf 13422362629) (lf 2080595991) (lf 2080595991)) (lf 104465954168982) (lf 6241755205) (lf 495455339819909162)) (node (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 1777863) (lf 140203773452463)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 25841275035683) (lf 125354526933016) (lf 25841275035683) (lf 25841275035683)) (lf 139101174472891) (lf 5973286937)) (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 15435874394) (lf 1417261) (lf 1417261)) (lf 35738356162593) (lf 436900847076180048)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405331) (lf 15503843527) (lf 130857454854342)) (node (node (lf 35736342749209) (lf 10200743943) (lf 35736342749209) (lf 35736342749209)) (lf 35737953443865) (lf 6375989323) (lf 7315693645))) (node (node (node (lf 1122439) (lf 2089087) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 139649252048936) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401632412) (lf 53332555817037)) (node (node (lf 3422724115) (lf 3277089) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 138554169589866) (lf 11879686309) (lf 11879686309)) (lf 106115557171361) (lf 9445746397716005191888)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 252230719546621972) (lf 128107132035269) (lf 860261)) (node (node (lf 123708011454621) (lf 15033171975) (lf 123708011454621) (lf 123708011454621)) (lf 864792845495894168) (lf 1712209) (lf 1067481769849749676))) (node (node (node (lf 237573) (lf 141304359002305) (lf 237573) (lf 237573)) (node (lf 3837174995301750325284) (lf 123157516910646) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823216705583) (lf 139103322218701)) (node (node (lf 85772108734596) (lf 3211569) (lf 85772108734596) (lf 85772108734596)) (lf 7449600047) (lf 5033746499) (lf 1876069)) (node (node (lf 10805813397) (lf 10200743941) (lf 10805813397) (lf 10805813397)) (lf 30239992635415) (lf 12175328513094859710530) (lf 128108541313192)) (node (node (lf 6644129827) (lf 12080021521) (lf 6644129827) (lf 6644129827)) (lf 279255615845777434) (lf 941365585509941392) (lf 61030076833839))) (node (node (node (lf 918828892453732484) (lf 3178761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 12885639232) (lf 1400875) (lf 1400875)) (lf 140200686117039) (lf 12913288357382577569822)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (lf 4362477615) (lf 125907840344261) (lf 129757741613220)) (node (node (lf 6375596055) (lf 15033171973) (lf 6375596055) (lf 6375596055)) (lf 1515577) (lf 14027432139) (lf 130857723322570)) (node (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860061) (lf 14564253847) (lf 1144045712696787118)))) (node (node (node (node (lf 172037) (lf 8389361724) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 139648178307096) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 123709622395033)) (node (node (lf 927837191354318982) (lf 3277077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 125359358771296) (lf 7315234859) (lf 7315234859)) (lf 292768064666533920) (lf 436899747296051232)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482805) (lf 48933703852103) (lf 130857387475110)) (node (node (lf 53328528777241) (lf 12080021511) (lf 53328528777241) (lf 53328528777241)) (lf 106115288719541) (lf 7449862223) (lf 68726792429645))) (node (node (node (lf 1122313) (lf 8523595838) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 109963242962996) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244535) (lf 8389369947)) (node (node (lf 225194276496244755) (lf 3309861) (lf 225194276496244755) (lf 225194276496244755)) (lf 15906218149) (lf 141300197695665) (lf 9445746397715736690848)) (node (node (lf 6241361947) (lf 3342703) (lf 6241361947) (lf 6241361947)) (lf 103916265447573) (lf 8560226109437932765320) (lf 7047258153)) (node (node (lf 8265006124671624773776) (lf 15435874311) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638710399003) (lf 5436465225) (lf 1957999))) (node (node (node (lf 630813) (lf 141304291885248) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 138550679928886) (lf 128104447402149) (lf 128104447402149)) (lf 96111964126363120197550110) (lf 138553499295900)) (node (node (lf 30238247673875) (lf 3227955) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 1613893) (lf 59930430971973)) (node (node (lf 14832345237) (lf 12080021509) (lf 14832345237) (lf 14832345237)) (lf 252231819058266134) (lf 1679437) (lf 61030211084363)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 5973254165) (lf 69826438291503))) (node (node (node (lf 253959) (lf 3293449) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 128655746220096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866551) (lf 140202833862863)) (node (node (lf 3246879176145877778452) (lf 3342661) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4362477609) (lf 1026932878649892996) (lf 57731273252903)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 3825655861) (lf 14027432133) (lf 130857655943338)) (node (node (lf 125905424130211) (lf 16912449553) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311917) (lf 14966907031) (lf 7449747505))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x38456c4c31842a1c2a617c38f061a0f9c1994c2d8f022c82615c783182530a628a853e984f27b44f88c258c6a178a611c74f0e2d308611d8374910322040314c1f815e02b41bb837f098a11a44ee4c1d87ca207a60dc3f3103d306623784ca982f27c460ac6491035304e39e8bfe982320f4607c43d07b52bb64338aec981b1e2c40d4c0b980e2772604c0cf0bc9301e23a84cc980b0ff440f4c03819e0cd2600c78510352ffe27886e2921b250c48644358af213f2219c43500e210ca5fec3a5047609ca5a9c42b16a52fee11f871c97f30e941b64bf397e62fde32b87af10592fce5b28bf297eb06dc32c86ba97e720b4417865916a52fc6588855a8f77162403b86590f752fbe2c284f897db161427e4beb8dea25f25f4c391008204125edc17f0316132a5ecc475109d2f361d881b902392f1621383488d5f144c38b4003965e2f6c3018bc512d62f344ad80dd12a2252400183870726258c4af8b5908e611c404f85110c0219e4303897680072f643018bc512d62f344ad86af112e255c0118021003e00743038977037217a412c825d0c660b1c35d86630cf6262c41d883f0f921f3c0ba835900052f6e305896e978b2f344ad839917892f665e6874512b52f365e6896f0c162cba5b0cb6112c52f365e6889712ae012406e801b0c3a2f645ed4be786fe2d825ecc89712ae2f344af8021003e0ddc5ec4bcf8c0e179a5e6cbcd12ee181c5974bcd912e255c06e8049075e187408e81af179e1c845e64bcf979e150c3568600979f25444a4801b179d2f96118827097c708cc1b84be184760dc2357c6af165d2f0e3df883c8d5f2f0c06e89511292180c303860b12ee25bc357895b070e0e4c1cc896312be25ac5ac847308e2027c5efc67917a7144430046af8c1625bc30389770c062f0c1bb889712ae03744a889490036012408e8bdb0d5e06bc0dc860112d600642888385013e258c11e8b4c97872cbc3018bc312be225c4ab80dd0036182c4b78bd317b601244ad874501ba008400f801d066e0964185821506e2258a5edc11d0236055c06d4bd39786257c5ed895b112e255c010801f066e0c2c4b183a717a52f763df883a97b72f0c4af889712ae008400f8bd987522d7c4b14bd5842a1c7a5e1cbc3165e181c305897712de2f544b94bd784820dc25eac7210046007c2f4863f130e216c4b58bc512b62f363a8874f175d2f0e5e68bc297a308541ad4bc397862cba5e3c2bd00ed2f0e5e38bd112b6181c4bb89731786261c42d8bd3978a25aa5e8c89712ae03744a889490036181c305897712de012408e86af035e18045e7c0190a2207f404f827505ba09c25e6c603165d2f2e225883c9793085438c4bc7912e255c1d6896b075e256c5e2c021003a1d145df4bc38046007c31f85e89783112c41f4bbf85fe09725d7cbaf12fd2ef6045845f11e3224c49e88f09777085438748e5928a23925dccb5112cd2ede222883e970b16445c24925928624925dac30309892ece011801d0e862ea25d8c411068d2ebe5a1897a912f183c5974875811621d444b4bad87e60f425d5c5c90d392ea62e4852c974f105c4184ba58fba20ea5d1c66b10812e8637b878110392e7e23a8b58973b1f245cdc6c30e112e66361870c972f11a41b74b9584761c625c9c47f07b92e463418b8f8fda212a5c6c5150e2d2e2e3ef883c97130ba404f4b878cd61a745c2c59310752e0e189835a9153250c4544b818cc620fa5bfc18f09192df641f859f10792dee045812b111e22ae4a288aa96f3105c1ee4b77887a20fa5bac42710612dce3e7883a96e3109c1cf84c896df10741ee4b6d84121d443784b6b8e562da6365870a96cf0fb440f4b658f6201da5b1c66310752d86010801f16bf0c2c19b4b5d88de2b8a5adc667107d2d661cf836e96af2d3c4af4b558042007c19d4b53885201da5a8c30d169f008400f8336969b0e841b84b4b8f9220f25a4c3ab08222d1a5a1c6c316852d1e1048346968b1e544bd4b43804600843734b418c72207a59fc5050e11000e4a78003128e022c1178891118b25044624b3d90ae20b259dc7a5105d2ce628a871c966f008400e825c920b25044824b358d96204a599c7d310792cc61cf8b2a965f008c00f85e6965b216430c867b0d7d2cae21384ce9653109c41748d1915e24f44684b27861a0fcc1994b258b0a01da591c4f10dcd2c8636186e4962315ec5884b1f858a09f258ec6f50de2161c27c4b158b622c5258dc7ef0b62027a58cc28f0efd2c5e36287830ed92c56176809e96271f045504b118afa20b2587c7830dc52c3650a80cf14852c2e3e08804961303042f24b0783c60cca582c1e30ded2c0e241868510a52c06110835a95ff21a40094afd81921792574c01303e62ba257dc42115c92be63bc877f058215f403b4af7911e2bd60318af390d6220a578c7c10e152bbe43380c915db21940094aeb80262ba6031886512862202573c7370dc92b963d687ab00ed2b8e20883dc95c3115441e4adf8f2a2b761fe881c95b713c45434ad9844e08a456bc013011621a44a2888e95ab223c0454ad38626204a568c3a902392b3e11a871c959b08ec38e4acb84121bd2564c72b148d2b0e55f8ac115860824563ca51158b0e645114ac395820e1c1c28209144d2b061bb8347157f2afc528838f14712afe1bf838514792af639b872b1551) (ReplayFast.packedGroup 6 0x215c1bb8b2b180e2772693c47f06e934963c08d2385fe203a690c7230dc5347e1f288209a3b10f46644d1b8d961f4c64f4d1986160dfc1ae4d1793a203bc4ee4cc78d42331c4274cd188aa334421f8a0510ae279268ac0cf0bd5344e27885249a231f8c4254d0f8d861e545ff4d0d989e1792685c7bf0ef1342627885ea9a0f1314682c43d1079340e21e84a298fb1f044fe46b18d4202c4056806500d21ac432e86610d7e31f442d8829104a28144f28cef107a02440348ca18ab63282680c1f1066d33fe20e848899431efc6504cfd8f921c2267dc04104b133d60208528995b10f42228cac99df10f40468065088a332c4f04ced8f92265266fc5c90a49336630585e298fb215435f4b318ab61df24cac66710751ac64f6806500d218cc3018cd90d62186430d866113d233b44fa8cef0d6218cc301861913d2186c4e886a119be33b44fa8cf5109e1d0c0478091132a20ac3d289fd0fea32944ec85e30bca137c27684e3018233e44ea8b31008209740f1834c96630bfc17d89e5189e2cc423786d318f933e61048cf78e9a1bd24cac61b13a2265465289d8932b180c4ca4cf5811e02443fb87a5194a27644cac99519e7137c2f14cf1888a20f2677c9e90e861a8442589d10c66179406689e90bc613b426f8ca513b228144c880af015a02844a8809119de27f44ca878110561f0c6418807107a19bc0bc82c9087a022c265888f13ca251417e888300c526564aa89950dee080c00c4cef8f4a2fc43bb4ced8c063212675c30d0669219e4fe878310ce33a636286e499cf1d343774ce58e1a20441ad4b2b86ee302c59589d8912322440454ce3879233863b3881299bf0e6c1c4839513ca277459889d899bb030406e811499b71b4c4094cd980ca01a432e4cd78fa620ea66ac455107d334e42b8bd899a302bc056843d087e13344f24ccf86920d34666c209076d331e663808d00ca332e09883dc999303741ae4cc7905228041f28cc58c66207a661c9d517fa27e2660c3e5098932fe3ca881a997b11a44f04c07815e02b442b8c0699771f04365870899730c2c1994cb787ca1e044174cb3887a32cc4034cb5887a32ce3df884c996307c45904caf89be14f2350c06900ca1a8433d865c8d4301a403286a10cb932b61ee89e099571f2441d4c938c12324a651c0cf066d327e110870a993318142e4869696e307c419946a1940a1a845b889d91946279465589dd061627b43528c990cc618cc05780ad193e20ac5bb84ca995718cc6548ca513a132a605680ab194f03bc1d3811c994b183c6044c9f8cc618a4409883b0a8e1d9c3df8c9e994727b464c86630c6618ac314883b107e04842a387bf087a11144f083dd105632863e18c9f8eee27f25b8c9ed0d4a32643198a050cc62dc44ee8663015e02b45e0883f13ca10f421384ca965702bc0568377070a2cac4f24c9d81de04725b8c62b107e048421e8b70993701944aa80ef01ad2cc605780ad16612dc60568b7113ca20fc2228b6f13c1326603480650cc1325e1f383d0992b02b40558377073604744e84c9383461a62648c1f10675323e1108c8d85fe096a615c6c51855322e046806502613226032895501b5321e17f8806990b13c42f14c838f8620ea640c6c50f061b9263fc73d164531f64f08ad313b931ee26f85e698f30f9441a4c7784821c7a63ac2410e3931ce31a85e498e318cc2f24c6f8fa61c225d4c4f1175131b6189835c98d717244024c698b92203a62bc0af015608ec1354c538fa61c2a60bc4ef0dc52bfe18d881290cf219c4ea81f113b227f4362860318ae305c1d18aff13ba1e043c586e11402178c3198835083a2b4c4f04c1793fa1b146298a010f16304c4f48619182d314e032895501ae314a632c6331069314e4fe886713aa27443018c6513e21cfc3c681f113b2079c0f781e3069a27b46298635189e319e27585e298cb27f43628619185627a2631c781106931863c5881c98bf08843864c5790ce27540f889d903c627f43628c5714021e2c1a38c1307ca27a4410861918bb19244f84aff8c3a2bfa62bc86713aa07c44ec81e30c06315c4e8861d13d213c41a58c5b8182179a62cc43f06b9315e4338c5713a9314e1f2842718a6279262bc1f113b2078c1a383e5084e27946288c568f1b1b143c684f30dc5315e3018c5313e218644f48c5589e2179a629c39d03461294129810498a303041a54c4f9322254405080c5019a2baa626c3e5068d219e4338c2913f9312e185881298531b143c187370dc5219e4338c2913f931260ce80cb01fd311e21e837498531b8426f89f90d8a30a457f4869928a21a2614c0b101561d3c6144aff982627a2435c86b09d62bfa622c1a115ef2bdc0454c43932a255400c4c41854e0a84252486793fa1b143c187c110cd30ce186881290cf1c8c12781e30c0626444a880af01560284371870b0e1220144038215038e134428e858f054209ac620837713b207d41d783a1117222ec4e889dd10ce21ac619886510f2004c02380c5020131064c88951015e02ac050870b0e12201410a84d10ad214742c7826b06ee310443588691106004c0318311018e0cd40a585e4988326444818508987f0c2c1ae4c3d8622204a61dc7730eda159c2aa4c39833611242514c0b815e02b41c7837f1816279261bc0cb066930d61f3849e986726444a880a101be)) (q (ReplayFast.packedGroup 6 0x12924dec2b1041926e6189843f07022c024daca690c72299a4d8c1ef164126b61858dfa9353216c5f948678e6e219a4cec723173926663928b42803325b400c499392ca26724c4c989133125d64bc8992929326344a44945930a25124a1c971128525064b08940927b256449e4935930224d2499c97d126524c64ae8930925b25a4496492192ea24824d2c46916f1027e4aa809e922b254c48a4037804a00da016c94b005923de00d88f6934300a46cc494d85b637e2027c025009d012e012804a809b0094026404581460112021c0a30085011e0518046808b00bc0224043805e010a023c02f008d027e4a6809e802f005c04f4019935a00624cec9a5003126664e48018932726e400c4949939a00624a2c9c50031250e4d880189283268400c493d9332006249ac9c1003124ce4de80189263267400c492d93520062490c9b5003124564c98018812b025400c40938126006201ec03d003100ee01d8018806f00dc00c402d805a006247bc9490031025e04b8018807300e400c406391ee018a009c8f7002523d647b88f4919323dc464408b925a022a438c92d10e1244e4968914921324b4484487f925a21fa443c93d110d21ce49e887290df24f4437490f927a244a483c93d120d236e49e88da90fb24f443e488b9282222a436c94110d922f64a088bc914b2504452489d9282227243dc94110f51b564a286d491d7251449048e1928a243a466c945119922ee4a288ba9137251444d48df928623aa465c943119523064a188c09143250c45046d592621b5244ac9350da9224e49986d4863b238418e488b91be0c72045c8950115221e449808a80c7222c0314885910a018a439c88700c5004e439801290e321c4009486f90de004a436c86d002537f6362881291e31f244784ad980662b62687c72d1a1d219601088649a871b0c6a14d6982ba35a2624c38d189135963918d649a9b00f46a64d558e96355269fc3a71a7d32c63948cb097eb216c5fa4c0b86ee302a5d9c61117652c6e01e8b1a81cb00c407241a5814a06920d4c0a50351069e05281a68603029c18041f9804207e20fac02103e907ee01081fa83ef00840fb40e9806203a2073c03101cd08b6019822c845700cc115422f806608ba284c0350a11143e01a850e8a1b00d4286450b806a142a27ac02309e9172e05485ca808b00740224043803a010a023c01d008d034e00f80d29b330ac46cc4df9815e37e25f7c02b17dd2fb60158bec8a3300f428c44fb805613ea027c037009d175605885d48bb302c42ec45d78162175a06cc02701b1035e01380d681b7009c06d4307815e0c1a0ddc0ad0375070605681c0809700dc02541c3815a070a026c03700992c7e14c8b1e837b02b40de4b15807a2c52079c03901e5092e01d824a848b00ec12244f9805613e2184c0af0611084e0148212837f02b40df424980760922126c03b0499091e01d824689fb00ac27e44ff805613fa108c0290421083e014820e841b00a41064d7b815a35ea6cdc0271b3510d6015843490cb1b0c36686cf002607dc4328943117137ee408831503ea1b926fcc2af061137de0d1838d093d37d6024811c9be71f0c41e4df18a2e1c7a6f7c1b3099d37b628a86190a75374622d883c911f012408f48839baa1f64045888f128a220c6e887930f22018a6f5c7a70eee15e43774de983120f726f3cae5105d379614383da9bc7145c2da488d911a022a6f0c57b0cb9377e2ac87769bbb0ad41494ddb8cf6213a6eccd79098d375e15483329bab193c6e9c405103d374640e881b080a100c32680629b9f0b5c16a835a9b9b11746e5c66d107d032e065840506693726185837f1b8f101440f8dc582920cd26e1c5a90eed2226031892d111137060af86b89b7f06c46654dbd8f021bda6ddc785103936e63338c829b6f03741af4db58a2a308a6d9c87910d321a40094db18e1e36be06e85010c0136b631c8c0095e70c040318af311ad23f64a088fc9b570b24163835a9b530c2c6d24da7851a0f6a6d2c6c31025368e3df88069b430f941ed4d9f87ca030419a48fb928a23ea6cec417105d366e0a880da9b3307741084d97809204526cac41710b9364e4038593101d36460ef83da9b1f0a4c1ed4d8d8a021c5a6c5c7e310a536263df88529b0f0b8c1f14b638f7e2d8a6c2c2270d9e1c2a379c4f70de523c63e587cd011623c42314d83851e0f6a583c3e5160d36061aa88129aff1f245b14d7d8c7232fa6bdc17d029e06f26bcc3e5103935de3ca881c9aeb18e440d4d7389ee1bba6b8c3e307b6054c57c4d6f882213126b6c781101d35ae3d287788f6b1e043bc47b38f6601d43da4d6982be355c41a4d678602022c44688d49203250c4804d658d861f243854d6384760db26b0c73b190d357e189845507a13576570883d1ab711145284d5984820dd26abc07300e21eda6aac5130e39354e327881f02861a626a8ca2d154e29a46a7c2ff088a12726a6c47d1629352e17382929a93195c32c80769a8f18d43338c929a8b01cc03a84309a871c943864d4186960d1c0ae80d69a7f11cc075836e9a7b29bc1f68a7e963b2c7469dc02b0de933fe2138cfe9a730c4c69bc43f06b534d60ff86f0971300ec5c44d338c0a3212698c30d0616293a697c4870d0a213a696c6c30d8a2ac2446c943111934ae3cc82fd101d34a618683329657) (ReplayFast.packedGroup 6 0x3b6e303883f0cd619b441e8eb503ca00841868edb03da07940f88021061a191c74d888915aa204c3ed87df05a2224c26a83cf0662179a76dcafd1db6178c76ec4d510253b6e437886d115e22440958ed985a20f5a76bc88d15aa220474d84f30bd53b563038eb5107620f4336866b08ae3b4e446889115aa220474d8ed115fa21b2718c6071c613b4627385e29c6b0d746e78e3501c93b3e2f18ecd89be1bda765c3e510613b2645888b3111a3a6c763cb850d2d3b1627886e89d871f2453e48d18256234413f4ec192fa1e943e189849d7f1f0c5554ebd8f8629fa75dc21518a53ae6403880505ea387275bc3e70336127a75ac30d07e23ace06883349d63010412d4eaf8eda159c3b94ead9156233413f83d5016a04aa755c21504ad3aa6178880e9d4b01042964e838f2e39662e388049caf07c43618cb10fbe3a0a71ec1f11a5138a60f886e896f70b445bd4b07960e2934521895f133e275c5258a411c5229145218a410c6a199c3158629107e20ec1e487bf1026395c3b38a489c53181c31a86670c5620fc0928457079238a26a8c6c70aad2c1e71e8aa5145a2a4c74f8a9f07262a9c1868d511d4a2c1c19b833503c60f9459d8aa30bca182c5438e790bd22a8426f874b0de92c1e54986710cde28b474f8a9f072627bc4bb89b7061a0324583860b150e204c7518aa31cae39643df874b107a2a8422b8ea78d9a1b3c56b4ea38ce219bc73d8ea2960f27bc4bb89b7061a204c2f184df09aa3a8c55187a516762c1c37b4ea38da621a47518ad49d4b28b474f8a9f07262a9c1868ea5066a0f9459d8c8315453a9655380cf142a20fc66a843d1d43111452b8e6914f1391e2f1862b0c5220fc41d81250ac616647234d51945a3a641c989ef12ee26dc55383bb0c6618f43208af51d4219bc3388d5115aa2a8c751c4570fb620f2750c9ef136e2a9c1dd883f1076354422c845715461f6456a4e9f872627bc4bb89b7061a07c439f8e9d90263a6419b86c70d9203440648aed110213cc3cb86e89d2b1f0c5704d5193e225e471b883114f20f946a84e918f922a8271ec30d1c7a262c4e58a03146e2aec54e86350726181c4098c090bca178c74c80d10192135474886650cd238c45578e95185e34a41f28b3b15721b4c4378aed116e22040d285690d3d3a5626f8a031396262c0f181e50dea1bdc576886d0e421e043d2888111222ae42b487c7100938c60f88e309d23135431486970ac61634440890d15da1b4c2ab4e8985e2203271ec30d1d123a54333866d0cd625cc4d989eb153638f43038a951d222b54448888d1162204c74c8e9b1812178c2f284d501a2032457a886d0ad2073434f8c2f03493a6e325864715e93a661c98e65861a399274ac60710763a5471e8a9515361efc72b8e9799062a6271ec6071c793a5641f844508ae116471f883b061a18d47478139102618a42f185e50d32002c04187670ac603444874e938f922b82748c457107a1efc3ed8e5715313a3e31a8c089d1b191c7384e8b8b92184c34b4e89861a28d4515866710761efc7448a2f1cae320c5194e898cce20fc22b84590c0e266c4ad89d31c513a1e0778118981318246044e858b322bda741c6e715aa15c457a4e8189a2143a73fccd5144539f64fb89bf15ed39ee36888129cf30c3459a4e77843e086c56b4e7583421a62739c6371ce3170c34b4e6f83c61bc2736c6f50dde0afc1064e6b85fe1272734c3a71ccf03bc1b74e6587de398e0f683329cc3097412d81c7045d397e17f89c09cbb17245464e5b994a04e272bc7a50eee20b44178b111cad39663d2882d105e1bbc2c28e5782c2197272ac4551601394e17f838b0939394622a835c9c9f1d14726c2ff18d1392e17a880c9c931164723c45715ed39166fe8aa29c87049c5754e418b9214aa71fc0a9014a1a724f6c9ed002e248271ec973136627ac51581f1072638c271dc4f5002623fa285c4d90b1e17942f180c90a3a15a42854e398d861b1454b87e3153138ae71581289c6f20b4418842b15c9142e27a88f912022bb4367850a9c6b22944484e33834a21cc45b490f834a155c48788b69c630c3440983371a521b1c36480d101920fbc57688811c5f191c716c4f30bc504e631a86970d322e1444388b7034a04e43154e2b91562b52714c6351026179431586290d8e1b2434b80b50b1a2b5a713c699170e191c57b4e259c4a0e641c78a209c4b289c1c98a3c9c47388c1c383931471388e510837f144527361f389cc9c4316942d785429c3f0a3c6b84e1d8b8e170457b4e1b9c36288c1ce8a0a9c370e241c38a069c3306240984e17873a010412e4e15954e18e454e4e1385ce0bac0f04e11847e1c7a629c6cb18a5381e55186391531356e6ad8e069c1f111422a8a509ab720fc66a8d5a9c1b2ae43c58aae9c1733546418a5c9c131f043b54e0794c62f045274e058d8a1b8a69dc0291a75317e5578a37156a29843618c5e9c0700a4013834a9c033804308861714293806543861514212c4e5898aa2809f02ac0274dff8f0a1e545554dfb953e185450b4df9953e18e454a4b439686206c40e83f3148618e45204d99924218e44ba4bf3807a00ec38f4b9d8eee27143de49bd83ba26f25bcc34b06920af41074b71910205a44464b43936a206a4e6c30d07162dc24e4c43f070212724e2c777056a1dfa4e0c1a3072e))) (q (q (ReplayFast.packedGroup 6 0x20140cc87c50f8e3d527cdc1a102921a627ccc0b301c93e5e164825a9ed33da40d3476583ae1d927cac5cb10153cc644488d307e60c347984f8b8722300a798cb271e623e2a7c9c2fb0f3a201a7c8c01f00420ce27c7c2770f7e1f4413f88d311121de44fd4f8d815238727c5c3d503ca09fa7c4ce3f1ed61a727c3c9030a113e165c18a509f07138c2874f1d872230dc78e4e5387ce394a7c0c19915ed3dfe2d185d896870acc3bc40e781ce3dfc516839316853dfe78980e689b7049426d4f7d8dee26f43be4f7b937a1bc27bcc5c70d2d3dde465827e9edf18ec7b74f4f8d321a5c0b48f4e9eeb17143c388049ee709dc1e74f7180822fa408180c301d13dbe091862a9edb18ac2b286309ed706947b4c887116d3d9e34e856b0d3118b631685470eed3d9611e836c9ec71c5c5544f578b3a149276cc805101a0a941804ea180823a062958e810a59390601a802f1c8226ba74fc2211705396e007850e9b8b0c346e240e7861a02044db8aa512ee27bc4bc89f1145a0e4c0738cd5107e20ec21e844514f2320c3e78aa31e923a6475a8af50abe2d4c72d80cf0c1e0cdc0f885e5153e18cc76f4e5b94ae39a450a40e7945a0e4c18680e7019e183c5838e99066a0cdc1f281f1153e1d142f2863313de25dc4db8edf106a2a8c3c087c3107a20142c88b5081cf28b44f78977136e0c34549866f0ce23a7c54f80e7160e3a6472d863d0c4a2bd47a48ad51db220f2073ca2d1d3e2a7c50a839313de25dc4db830d0c162a1c4098ea1107a1efc7a88aa10fbe1b3c38186cd15aa22441ad8869114a049c06480e7017d3d463a58b8c9d4310f422a8ea09cb728b41c989ef12ee26dc1868afd1026178c75184df15461e9437b81e3137a34a43be87790a8e1efc31783bf10792dee186833507a20f3c064817316f52d467a48f630ad62bd212ac887125619ca040c081107e116422b844504aa274c4cd8a2b0c6a181c72d425584aa2d447ab4f1b874e10f47334255907e3d4431a864b0c8e25cc4d989eb0726181c78d40818cce19b43358973136627ac515860701023a64583825508ae11147a488871d3622dc0d28e1d0d3d3b7e3d2883496a3192c32380cf0c120e4441f845708b220ec1868e9916a20cdc71f81f103ca3d544448ba50fb23b7a6e2c3f11b890b461eb83d1053a0b4474d8ad49ec720e47a488051ec315cc57a4f5f95aa233413f4f5d88aa268c7a44f5b84fe0f5a76ac363134509561c98b511daa09527abc83f08ae11647ab4f5983ca0cda7abc6091d923b1c7aa4edb8f4a1bda61bc30d07e230da040cf5701011b5600786d48103033c1c8866b0cda0c347aa80811db60cda7abc4570cd619b47aac0cf0c120e441868e9916a20cdc0f28f03006200bc0804f518c0e38fc7a84f5384ee1de27a8c83f088a11641c98e99160e2d4434c86971e9f069445985c715e93b2605480a50d3d09561c98ec904a92c1e1c98eb491072c1c4418e479c8e29327a6c3f5103a0a7c1e74f4b8fa2392a7a4c45908ae2b527a3c7a1136139461898e509e8b20fc22b8459103e206c34b8ec707ea15b457b4f43879e0f4c18d812a9c8f290c52089d7133e257c7a186070cce19242f280cd1c8e0fd440f4f438cce20fc222845708b2181c4eb899f02713d060d1849e9e7f276400b89409e732b543cd8af491072c1c441890f9c2a306a26dc4db0d321a5c0d2858d1162243c3698aec91072c1c79c83931105243e2f186990d2e15a44874883960e220c79cca2d1e7228aa441cb0711062d0e5a18a9307e60c3460d8f3d87a2189441f4b439cca2a4c22b845913de25dc4db83bb1686306c2b9864515ea2b545b9c66f16e53cae31f8c1a91072c1c4418f3912e627ac79548839e7227ac4d9897311053cee2ab891700c6263c0094f398c72306a79bc16f017204aa79ac17502d6040a799c6c30e521b9a798c1711e3d3cbe455812a9e5b005c4984be797ce258a795c30d07e6306c6ea83d1107e19343368f1e9ce319347384f2995ea2b543358ec7170a1934719869c8ecb1d9413f4f2781de046a441cc1b0c9a375422b8459061a0fcc6948e651e3e079457a888907aa2b54469866b04fe220c41d4f1b888a115c22c8f1a9e4b34a47328f2383ca2baa78dce6515ea2b543358f1a9e43074c1174f1f861a399419a8873016a22bc0954f1d9cca2bd278dc8b315aa2e140d2869c9e3313b45484f178ed209fa78ac27f07a93c4e3248c1a9d8f19ac7634f01911a3c0456a4f118d8a2922787c7c9148d3c363e18a489e1703340824f0983462822783c607111a2b5474d85e50bc613cc2758881018e21a2782c4f10a513c0e303888d15aa3a6c2f280cd018a3c064408ed110d13bfe28a871e90d73bf440986e7063221aa77ec6c90d8e21a277dc6c9045d3be63e18aa29def3a6c6044ef585e21332779c88d15aa224443688811d363b42778c1df05213b5676d8c2e9d93399475a81e51db63b5422c845710723b22777c63319e53bb61f38df69dd72a0c21f8a609dd3090401d4ee78d161492764c6071d9206947134255861a181c19b80cf0192399475a8b4f107a20fc336866b04aa223456a88b111023a6c0d285c70d3d095616582d105aa09541eb825702561d24456887b00893b96017803304b13b8e05180a704b93b8616582d504ad3b7e40985e709aa224a769c6071da5) (ReplayFast.packedGroup 6 0x3f861868e651d6a0cdc7efcaef11013f4e27987971c513b9618683930e8a2d3c41f8cd51076320c21e87bf0f921f3c7e98fdd03e23b8c19b80c91dca21ac7a44fdd942e39a452c4fd39ea226044fc8ab10dab2cec21589a88723391c1c88491061a1a2461b883f19aa20ec641845908ae1efc3e487cf1f8e3f4c4dd89f31e92224444680cf0c1e229445883370352079407f80e90daa204a7e9cf8b1ea20f9459d8ab09f8f0e441868fc09eb71454774871e9df7391c77d8f5b1f6f0e4c7e98fc7061a1a243a28e65169e3edc7e68b7d107a278c4d58a750fa2182c75a8fdb0ce229da7edc88715aa24ac3398af51fb313b47e7c63d0bc53ede331843d088a20e47078a0f0c3603bc300850106ea006410a82411f6d3f1e1c9830d0d1239945a78c371f8e2df441e8fcd0fa2278c4d58a750c2e3f3a7e3c745088a278c4d58a750082185c7e58fc69fa70e4c34483bb1faa25b47e98a0f107e20ec6ad843d0f7e1f2453e80ef1ab22fca7ebc71f0e2e090c12087590f4a1de44de82910dee01d427c4fd5888a3f327e9cbb713c626ac53a883f19aa20ec22c84570f9e221c45388b71f093d6e027830d0922216c4e389ff151e0e4c7328fc51fa228740dc861b194e297c22a835d17062b8410c8b7d02ee0b543e1808b1c6a234c05c8f5a9fa30e4c7328745130e27fc4e386890082185c61b8fcb1f8e20f43e88fcf819e2fa40b68887116e06a27e5cb850b3614aa7e3c8391c92171440285711d493f1654789ff138e12440278689107e335441d845908ae297c3e78887114e22dc7c28a1d1f7b06e41d3861b19393e161c98617186e06a47b84efb9c8e3bec7e2885f07263c7678e8fbd0cc620f43df87c91f9a283c53e861f0a2a1c7c300821501de3e127dec663087a111441c8e0f141e1d1430f80ef06ea180410a85010a2a3ede3878a7c9e3b3ef43a28391061a2d3c5be883d0f7e1f0c3e487d11f8e19c47e58fcd13c626ac53d8ad51f6e3c727e6c3e71cd53f2e1868f8b07ce29fc7c48a7c9f8f3f1c53b8fc9939a2a527e3ca991f122a5a7dec391088a25ac4f189ab0e8a3a6461b8fbd0cde29da7e2c66310b60e4c7dd883d0f7e1f245598fc3143a187c28a871f0c0208540778b8314bd3f0e1c9830d1ea22ab47e0c0cf1a013efe06785e69f7710f422a8a5f1f7639a450e4fbb9d321d141c9898713fe271c61b8fbb1f7b2d446524fbb8cde2a6a77dc83f088a115c22a84590a360c3441d87bf1f762a04712896b13c626ac3a28c830f921f3c53f8a7d1e9222447c4887b118a29ec74c81f11c7a0fc47248fb70f2e01143728efb04b13eee41d87bf08ae115422c843d0a36216c4e389ff14be0e4c3a287c90f9e2acc7a4889110f623147dc8a1d008a06e41d38e6105e213141f28e3d155a1d2c38c824113113ee63a28393130e27fc4e3830d1e3a3edc7a88aac9f6f07c43cb83370dca030c77e4fb58f6a203a750c6131d413ece7d68f8111023ec6326879b10353e063278e8b87ee207a738c5c90c263a2c738869d0c9e3e027d7c2fb101d3eb61fa8fab8f3a2072723c13904a6391a7d4c8bb0e92010470b80df0a5207e427288689f4f181c5214fa38c6631e278cc3970346128a09cc253149a290c09c8f19147a3e8c5db42d18c0e0b4278cca431442275c4cf895f09223e8c78c42d186260d7471a80b301720b442f24f218a022eea78cc5c90e92181c7468c99107e20ec3258f190f9e392417d8e170552203a09cc2531486181c5108a4d1e420e641ce8fa313ae267c41f845908ae04e2790c2531486181c5268f211f4e3e8c222845708b2275c4cf8139827229027d3cfa3107d3c861298a43147e29347908a4a9f4b079c7814f219e423e8e3338a409f3f1b3c10d870a9e4328843a2860713ae267c4af8cd5107e20ec641845908ae1efc3e487cf14922b544488a47118a3e245228f211e063a6c0f386c90d2e1fec3724f2185f61e640f782571e421b927c4c7a50e963dee7bd87789e3320fc41d869d08b2115c3e781451f11243e2228f4084a7039c48782529c631e5c3cc8b0790f62212129c0e7146e280c4e5898b154e0e4c1298e31155d220e34b816d0d3d136e31a8a9c84a7039c55d84db154e28dc5838e99061a220c43082530c6620943038afd146e1d1450189cb13163c647cf4fa18c0e17927cfc6d71406262c55c88130bc6135426f86f7137a1de43df8ee7110a222447e893709ea1e8c6354ee78b8e15c44024ecd83c63b32129cabb146e1d143038b071d320e4c50189cb13160c341298ee715723e840648f9f1e33204c2f186d30da21b2c26f886d156a1bbc442874b1e313e8663c83349dcf181c1c98a051406272c4c5898d061a3b7c1f28b5306660cd42af81e301923c9437b881309b2137c27b85e31dce2a42129c491146e280c4e5898b061a1e043d28ab904a6033c0648f9f10261b4c368886910da22cc44285c70d3e05b40d24f9f99b63e7a129cab90dae280c4c583370bce1794323868b1d362214402880f1206204c47e859f0f82094c36884f51eab143c29544db81ce220c5538a371eaa21842488607160e272c4c5830d153a18d4315862915fa136c4094f9f8c8e22144098f9d8da221b27aac6d70c0e2c1c74c8a0313160c340678f8b07ca179c3a28ca50c66191c76f8885157223f441a88130f021b4427a85c917d2)) (q (ReplayFast.packedGroup 6 0x1bc40b08bc6a08b125407f504382aa0f82820c1f1146d40fe1ee82b307c540f60988e1902fa1ae281dc2cd039e09f281cc3dd07c20b946ee503784121bc281ac2ff0e8a2032819c401033a1292818c35d200a11244464fe5903a206c20083ff0ad63f92817c6e5205b2044199502b88fe0f6a814c2090f521e9c1a3834b02ba01da813c9f1002e25d2574c1eb15d1409620190238f422072810c6c9203b0c3c40950178d861c8c3e490170e11406e01a901ca02f1f2441d859b203600d441e901702f21c8c36187951fda21d448586e30b36407e2688508a03b2bd4804501b8f921c8c3618795100a1474371501982960a8c57a501785a6359280ac81306ba0d6c36680df01c22b62809c3f3066940461d68bb0a01f1a0c3f68852a01b21646ed500b830a03ca804c59b200f05e456a500586ba0b4c1af50038186400618883349fff1d44024854095e31b2c5784ffd802e00e27fdc1b9023d3fe63378ba49fef02a4051852d13cd3fd6337883a9fe707c439f8ce89fe3185c7524fef837213227f0c3911d5a3f827f5c3cf1fd3072414d827e9fcf1cdc5174fe198363f7631f8a2a9fa3033c07f4fcb839a07da7e2c0cf02013e463ca880e9f1f132416e8f1585720c1a756c3911e2a3ab2798c79510093c561f9830d07261d1460d881d1f5a3e441998fd71b8a1e043cd878503ca3c541e78f8f10793c566e2830d07e63e4441c8fed11023cc446586251e291d861e7876110793ab675683909ee706e47434ead907e0e4c22b845508b220ec64187c91ee63cac7564f738f9e1f24732830d169e115c22a83f30e8a306c40e8dc50f361ff44428e49118a3dca7ddc6430c8a3922756cb2703ca39947dd822f11860c341f98335183637147564fbb8146029c7dbc74504b53dce0178e609d0f0e9c7434f7185ee12727afc38d18053a8e160843090d7037c4354e9d8cb220c273fc6bb0d8216942eb4b5183e2320236ac83b19061f245584391861a0e4451a89d313361b54513844507ce20fc7eb883d16fa1efc3e18a3316a228bc3d28f730ef12d461f3830d185e0f3c1e881eb03e605cc7af46d58722266c4ad89d3146a0c347238e9d009e28a43a18e7f0c163f5c36a8a2f09e228ac337867115aa204c2f380c91df91b5642d899b12ba256c4ea89d3061a1b545198a2b0f8619bc41e8ae11026288c7518fbd01922bf4503864116a20e541f783349cff28a4027885b12ba275473f8fbd140e185c6418a330daa28bc7adc4f11f7d3a761c88a351c8e216c4ae89d5061a3a74331861917ea3d6c5178fe71bfa28ca7aec9190b953d6e30c8bf512ba27544d44e9d9cfe3a7441d4efb9c6e19647f34e9d92ba1efc3e48f5b146117ce26f8c5a8723391c1c88fb70722013c77d830d1c8e12442f98a8f1f8a0e4c3318fd1143a06e430d8fbd0d761afc52f858108aa0d742eb80dd0b4618022f9ce470be6013c1c987451eba3eec7e38fd71d3a3dc441e8ae108b23a641c9830d169e1a243058eb51fb62e142cd8fcb0a4a01042788a171f7a29627b8c3930e8a3eec7e38fd71d320c345a786890b3e3f747b84fbb805e00cc4dd81f104b13dc61c9860b1f762a5274ec30d169e26bc54481f11d393d763318fe107263f5c74c87451eba1f0c41e8ae108b23fb47f48f751ee23faa7f6c0a9014e20327b8c66f07263f5c74c830d169e1244344860b1d6a3f6c57a89a3114622cc7de81a91ee2265a7f5ce9907260c345a7868913d626cc52a8fbd0c163ad45098fdb00823f2a7f4c30d169e26bc4f38a8514a619bc75a8fbd16a232945084fe1815a02c435886bc9ebb0c345a786891f0a3d7454689c313f619bc7eec6710c163ad47ed4fd788ae3f563e8883c96cb1ebc5b24fc79dc607c44f94fc383720e9c2644fbb9c7a13c464283e51c5218cc3c088329ebb3e1454c45f38be6391a77ac169035117ce02783bb107e335441d87bf0f921f3c77a8fbb1eba02b405886b113f2277435e85f31fad3d760278f5c9f77013c7728f5d9f0a1d6474c8393061a2d3c3a28eb51f7607c47e38fd31dc62bd47248f5d1f7a265a7ddca89137627cc7b1860b1c9214042e284ed0a493e1636a8f1d8f4a00a401586f69deb20ec3e7883f08ae11646418cd509221a245468e0b138627ec7de888d1122286c45888a51f093b9677a80ad01621a8436043919c8e0e441c98ee51faa2a02772c3931e3a0e4c7ea874512d6278c4d58e99107e20ec64187bf0f921f3c53f8a7d1f1229ec71e83f11fa639221c8cefb1dca0e42637c6cb18dd3b963318e471dca3eec41e87bf0f861f2455b8ab31f8628740dc861f0d7e3d442e885d30ab62e72772c3931d320c345a787450a36391c75a8ee51fba07c47e98ee3066e2bd406788791026011436386c904b200cc7f04fdd87263ad474c830d169e1d1433189bb12fa27d44f9861917ea2a543378fe715561f0c41e8ae1087a2d446528fdc9fcf38dc6f384291a913b96723830d0cc6204c30c8ef51dca00a40158d3b0dee1d2c3d289810d962612772ce470cc63b927dcc30d0192049c05f4ef5815a02c435f4ee58c322fd44d443918a363bec7238391138e27fc1c98745107e335441d843d08b2115c52f87bf0f921f3c4488ad5156621ec4628fb9143a01140dc83a71dea39821c8ce4707223b927f2c5cb00c6247a7f1c6310c52049c091863d15d5) (q (ReplayFast.packedGroup 6 0x5476090f3131143d642a8dda9d830b344b6896506f243d44bc8ca50c660c2c87d83e5106220d442a898d0896033c3078ec1066d43f641f8b7d04a93b0683d8ec1107943ee1858c02a1f3112c5a550f78b4e027a87acc09002a18d449050f387fa300a86ece19013e42ee17383e29e3f03fc0c986ba9a131e5441147618c1a3422166c2cd004e00a43b0896108220d32577c7c3162d1d864b28f1f131a0b3400a876112622bbc4be90bb21ba26223ecc7d9111943761bf830b12a6252c0158015003600a487790f313021bd43a586f712e21e04872881b103a101486e87cf1b9e2b5457a8643124143ce1bf90f10616254c015801b005208841ad845b0dee1e0440d881d080a100c3e4880510761c3c2b5901aa1e300ac01487210de942ee00a893115de25f420b806d00d600ac00a80290dee1e94760883d087a0f6c1ee8293013204c2577c3bb21762bbc47181f10e7e0dfc1858491066e0ccc0a3840d05460aac12e8e2909e221dc067804495df07c41bf830b1296006c19b833321e241a436486c715dd43c60a3849112a6006c155840d11d21e5c44450ef88ba0d740bb883ea1db1e7c71490eb8ade206a85dd0bb197d43a605a8128a1770dfc0f8830b0e7e0ccc40c90768ec31d8485d80150c7e2482873c61b12b143962018faaa1c71174870c0e106b9437e277856b0a4943763a189531296006c41d883d100a05e422d85bf0b8a2bda869c0151b3142ee3b0802b005242ea3b0c965059a00544c48761127a0eec24890d2a1b7199c41f862b087a04841ee50d386fe0c2c0678c03066e0a9c82b50598d3e04142e48046a0af033c3078953003632942f3814b0ade3d362068ccb90e6239a5bdc63319491d861d882cd082e25941bf830b00d6009c0128761022a06b45bd84af19952dee166841712ca01ac012802904d608541ad843d19951d86166841712ca0dfc185806b01ba0d7421e83dd05a3061409842cd92ca3c7c4b482cd05a10e4600a894107222632168c76112b2263400a8989219225041bf82d112f206e400a90c912820dfc22a8313004e00941ae80dd0c36045a168c45512a6252c00d8dcb107a2df41684761802a262486480151282263422a802b00522d2c3b08391130233dc4be47618712115418989531296006c66a883d16fa0d740bb8dcf01be2b5477e8812859b25a416689651e3e2dec4b0898d0ec20ddc1c489590c363fea3b0c4550626254c4a5883d19aa2df41ae835b1b9e05dc04588d30ec13cf6328881a8ec30c4c22a8f4d004e0054014834b069a0eac1f28931103a0f3c10c876104fd2dee4c6837f07e6115418989531296306c41e8cd516fa3cf46e28b7a9ff7009c0128ffa859b25a400a8979059a3c4c4a042cd9e3e26344b4896508aa0c4c4a9894b004e006c014834b069a0ddc1f2881f1f023d341e78dcd16fa0d6c3268881059a223278fcf1f20ae4162862c34b094e0d3285fc4d30aa9416600a905913123c7c03590bf10b2434c4a090dd125a38646cc8c1d07b942fe85f884ca0b342fc78f885720b13c7e85f89651096005486d8941218a3c7c42950dd9e2625e278fc01510ae262442c89790616254c012801b005210f423784ad09620d6c1ae8969042a0fcc60d8f8104d60f443268639126205bc78f50db804e00a41a5834d21a6129c42850d986260d7a86bc649197d435643988e7080d434e0138029069612e41a650bf802a42fc23c802b00524034342884f10ae26246cc90bb997e42ec40d4beb8e4200ac014873717d543460238100a1871cec5a850bf92ca42fc17387ef0fd6430a867c60f1279430e00a8935130a430c59a50818056009400a87210e5a4202866c46f2197105c1ed50c9804e00a4863c427069943161bb837f1c07380c4b050c3802a0c4c861846f125942fe04f87e9130a00543f6893500da0a4c85f90c512c9430e00a90c2a18b005459a90c386260c2c4968961218310441ed50bf813e1fa43f68015130a24d44b2846f12d242f61898b34a17736f44be50b985c20c1a85bc74f128542d633188529d6f110c75b4dcb88b2372a859c39518052e8e3e78ba2a16336ac40650af8946050c24e50ad90aa212a855c2f71b9e2032854c5230bd5429e74d90a581a21792851c80d092e1a7a850c97d1d821bda84fc7cf0cd620ea84ec2f71b9e201a84dc1011dea041284cc30305dd425e17885b7101d42563f7809ea127216c418509187e62072847c0251f7942360778114a1173c9c4ac504b805600a4825508983e60fe4199508788b6373c41e5085851a1de207dc19301ba009c012860301f6045c4ac508388960d6a840c53f128541fe341809ea0fb41cc40d507b902641e636e85e6a0ef38a40f890758bc20cda839c8130db2178a838c6e10bd541be0dc84cca0db20744c4506b8a2a2602834c73f03e21b92833c681013d41960c98114a0c7064c24f505180d6009c0129050a0c31b1c3648aeca0bf01b4012802904e209d416e8308a0bb0bfc12b505b8f92201a82cc84d20af1a143418477013d3c9e01380251e4d41563648aea93930bfc4e45053a02e24d2828c11f023605fc0df4f7f8056009403785411efe1512827c2d715ed413627984eb15d5412e3c087950dee25f20c1c183037d33a60f98ce8a0931ea43d38076a08f10b42178076964b20bc416842d085e2c925e3c82f105a) (ReplayFast.packedGroup 6 0x24f424f80f70c3225c406f819d05fa2e0c11380fb0c06254c4a5801b0bca179c2b7912589c62baa88cc2cd12da447c4b290ff021a25840138025005244641f2849d093e0bc417f8193034625744ac83af022a09ac891c0dd042a0d8288fc10d12c2009c014910b223d4486324881ea23f0054166896d12ca04344b0843f125a445488ec9892096207288dc803094903ee00a810d12c2259407d8313125a44548865119821a25840138029069944560138029222710741a6510b87ca0d3207dc10d12c20b344b68965004e005401480fb087e24b4885834d07ca10744c490d3103d442e166896d12ca03ec225898d002a442c42a910d9312412c0868961004e00a46bc834ca21703ec4b282cd12da112c4c6843d1bb5419e33f906681f703ec87fc2cd12da0e144b246278c7e207a07dc96506ba0d6c06e810d12c20b344b689531296009c0128015003600a41a683e5093e12740c980fb022e24f407b90ff131210744b485e50bce248440983d1079e074c26a86250c4e0a647f150ff802a42ae49090818c7e1792828c2ff1d8317244064e6387f2398a664c3f906661756150849c8a4f0fec0c1c1a1093d0436166896d12ca04344b4843f07ce30d40c9910c821b259400a8ec112b2060c30182cd12da04344bc8cc90c3a25c404c831f00da01ac015806f005217540c3818902fa248432e86350bc613c44be85270896263442790510876209c37b505180da00541ed82931dbe218a293cec112b2060c166810d199203b4301896512da0de44bc8afd063e009c01281150766093c1858eb30c3a25c40b2835d0a4e0d6a2eaccc90306175424190511319149e88583f90a4d17566648099059a25b44b2806d002a0f8c1ee829307ca420422585d5131942061668ec1021a33244b6896506f20c2c4bc833501920ccc0b28953003643fc1ae849d03260394150910b1d36228a2eac2cd1d8225640868cc901da25b44b28379061600540c18979066a03241998eb3013601bc30e85d512e20594342885303221efc3f18193126a146484085c921fe12946c290352156444a0c1c2cd1d8225640868cc901da02644b6896500da01ac0158027004a005401481170326060c0c0817d0c02140488a898d10a61efc61a892d07c60a4c3ba87e30dee24d44be8abd173543fe166896d12ca0de400a849f186a0f9487f5115859a04344bc8015124225944b691018cce2f02828c2cd12da2594225810d12f23b041bc8dcd107a2df488082cd12da25941bc830b1b9e112c08689791d82254c4a5801b1c6a2b540648e9b07f20cd2664c2cd12da2594828898d089604344bc8ec106160de44a9894b003633248808dcd107e20f45be868d1b9e127c56a83f91d353326166896d12ca41444c6844b021a01ac0df8ec119922562880c30b12a6252c3018afd1b9a20f45be8e34a0a33b044ac82cd021a01ac0df910120a13166185837918b1443e14683e2a203009c01285ed0bf6045a828c2cd021a01ac0df905107ca4404166896d07f60fe47608959021a25e44b2830b06f20c7c0138025002a443c24d835d06b6037408b81150c3a0ecc4b8824f222a248288bcb0700854456303863515fa1a643348526a21f04344bc8ec112b2259418582cd12da0de418f8953004e009400d860706ba0d6c25180dd0336045c08a861d076625c41278527001a032457e85e7066e191c278887d910a170e45e81f68a4f254c4a5801b01ca228c4538e9b15ea21f448385c31d1a13b4768804310d2149c113859b0a1d41464b282cd021a01ac0df89791d822564185896d06f20c7c4a580150036443421e84470892214c3df9095126a2fac19983351b0a443c82883b3049e3acc0649113100e20341548f8ca227181c4a9894b0036125c17e8e1d1da6219434e91118b361c22887c9531296006c301861d12e2172475990a3101a178417e85250a0a3b4a886c10d12f23b044b2830b059a25b41bc895300360d741998335093e127488582a10166066c74d88a301c9442e0868979059a25b44b28379093e066c24e8ec112b20c2c18f8027004a037407d8117022a18741d98971049e2bf407288a306660d6c45d82a1038e32140fb50f78c923012664c30b06f2009c0128cc9022d0436036806b063e0b34086843b2216263433d8ec112b2443488090f6a12b1fb484a5101859a25b44b2806d002a10f421f892d07b64404429510d8c36009c01281af01da045a87bc96506160b344b68379002a04344c48ec112b233241fe861b004e009487b510b859a25b400a810d13120ff476089590c3625941858379004e0094225835d01ba43de8318116821b0b344b68965021a26342258ec112b2186c1858379063e009c012835d01ba045c08d81930766128c1278dab21ed44265a58934a20f0b8c3bc50a1805600a485050f792a6252c409883d16fa0d6c87787031122074c86ec8c504592556176848c821b3b044ac861b0cf62154425884f21ba0bb48838955021a03b487b86be92ab186c4aa8027004a045c30081af1629441e4b28ec112b2186c18582cd12da0de401380251992046a86ec2cd12da25940358015087a10fc427884d125a19fc34090dca20b18fc602510387fa1272791c1ed1e453ace1fd8eb2986b0de421f8c34a2030b9c04f87e9052543fe1ee892ca1f71b1c4364ec192ca0c2c166896d06f2))))) (q (q (q (ReplayFast.packedGroup 6 0x428673380faa11f0ddc013801500520e6c1ca801912c243241a2898920cf0f948904f1d86ee009c00a802920ce006478e893d072a3fea833c377004e00a4833506581f6009c012843d06d64194250508b8476358c184826aa0db25b4833c38f1ff70d2c4b04f1da11e03ea726c61f1ff538660b5816d107d0c2616f83089b7b0e9c6cec0ef172d34ee27185e699ef11fc4294ba1890a121c04f456185d2091a1c8c2eb048d0da600a8ba1072210f41b480150ac224c469d80fb19ee263423a8e6b12d933de78e89850722188621e8df2872300ac014862113021bdc3c086f50e9625c400a80fb0ac224c487883910f7e1c4c1b6837501ba34ec07d80150c16201c17f801921160e9c4a0893d00823f121c8c015174218844c0802900561bd43a58dbd19ee25a437b878112e200542b0893121e2009c40b8f1d130a38641c88d9d06953866429884d20ce215c4bc8e4d12d9367607d898d07221f0c1cf8d9c9b7b03ec121871f0bfa0dd267bccf7005600a437b856100da005403783e307ba36f43dc8293082e107417190969b7b005478e8ba193120da40158029174133de1b4802b00521bdc3c080150ac224c48788e1919ee214c4c68dbd20da1e04036806f130a1ee43e18417100e0bfc4b64dbd80d604ca6ceccf112d933de00a802700520d344a0836900561bdc3c08561126243c436b806d1c32214c4c68ead125a0f6c40e89891e3a42841498807100a0b0c17f8cf686d318844c0802900561bd43a58971002a1bdc07d8561126234ec878806d004e0f941a689411b3a251478e898907fa0fcc00c892d08d20f6c1ee828d0eea0c1c6de8e1910a60da442e4e1980d638621b4c0150ac224c48788d3b01f618844c0802900561bd43a58971004e0f941a689410dee36744a28f1d13120ff400c83f3125a11a41ee83db0eea01b414683071b7a10143448859131a3f0c49e861706d13f0e1d384c1837213121b4c0fb002a0064496846907ca0d444a9894b127a010426084c506d20dd410a825b04b20bd41988be90202426c0b488b111be223422f8b7c86d303ec1b485fd0e3d13060c984c1020603745cb4dbd87ca03ec03580150996131c0be83a7037a24f430b8fc29b3b0054013802907ca0d344a0878101f634ec036806f0eb61ee43058dbd00324464403880505e217244bc885b1b3a3f0e1f280fb002a3f0c265893d0326010408281030662037412c9129842a0dd288cc0fb0f7e1f0c4c6847510ae21326dec0fb002a0bfc1f38c69100e24b44bc87bf0f86263423f88551099188601580291b7a00542b0893121e218844b682ff2232201c3e0894520db3c7483651198c4225b400a856112620bfc878802700520f941a6894107fa262478e9128a1a7091c1ba509781f6412e1b683751b7f03bc1dc4d9d887a11d441e898c8c43005401580291b3a1f0489789451e3a1bdc4c487810c4136766ce9097223216dc00a856121e2422c4a080fb08ea1bec01580290dee1bd43c087572122262478e89850d96412a6ced097223216dc00a856121e203ec23a86fb00d600ac014892d1b3a201c17886f50eae412c36589451e3a262440d881d21a60f9442c8dbf0995412e07d802b004a1c243858501042a14f42f883749b3b00543c0904b1312215c6ce5119a1e200ac0149118a24f0f9420b8d2912d1425e00a85611262422c4a0849121e200ac014898d0f923ab484b8cf7223336f44025097802a158449890f1005600a417a8dbd100d422e07d802700520e7c1a54d3b86ee0e4c7014cf781f60d444a9894b107a2e1441d817917791886869881a8ac303ec00a856100320e9467b89350c4203bc1b7843d08ea2fae5a5898c8c43005467b89350ac20064893911912822fac69d8751211625c449e8621019e44c2845c0150ac2006407d83a5212e422a895c1b10d71425e07d80150ac200641d291272232250467b893517d6425c4b88d3b019e00ac01486f70f0244ac3df87c9131a11d442985fb06dd44c6897912b0f02412c4c4885b18e220b2895c0fb074a0094014912b04d60854402870f0a3a179a897c0fb0f7e1f244c68859225b11d4426512b81f60bc4130880717f21f2423a898ca25326143e08806a12f00ac01280290ea21be413a85450f02425a893c0fb074a00543018f27219d158600a911912820e3c2b0511981f6009c014910d87420d2a2b0c01519ee24d401380290ac20f941a6894107fa0fe41fd83e713123c744c286cb17d61f043858015126a2614365892d2232443488fc1d11025443612780fb06a24434461822aa23303ec036801505860b4c149883d20562632886c9530036233457a903b1d5d158601580291b7a1582467c2d3119d43fe0e881c70665233e163849c8ac3005467b8935049e03ec1a88953004a006c0148beb103a262478e89850f821b2c40288070ed61db438582f105ee0bf40e78215045609ac462856107520e844678885127a250461b903a99ef00ac0148cf692cb0c5c40942cd92c204360138029221503ee00a910d223225e400a82cd12da447c4b280fb0c0643fc08689610056009c014911506960d344b483e506260d7424e849f05fe25741d7893d01ee18644b89127130233e462a897ca24f03ec87f8015059a25b488c897912ca04344b0911512d20c4c88f835d004e00a41a5834d07ca127417f895d075e) (ReplayFast.packedGroup 6 0xfec2f384f316f5027e03789811e3a2574067836912fa254c0158025002a006c5d08eb30bce13cc2788af5128621e43a780470a2a04142a081a30c3225e2037c06d1e3a0da44be80fb002a01bc4b6809f049e0ea41d0893d1282033c4a58ba1066e005407d806d013e0e844a0806f12da0ea449e836912fa3c7412780cf12962e841b4907b12f92e86067836912fa254c00d85e709e613c42758ba110ee2204023819d0209252e1fc81f30675153e17c81ef04ad04361b4897d03e232c4799833b066e0aac1fd8c02813f01bc4b6809f12d20434166c3e70599043600a89311242027c4b4810d06d225f478e8d8712c21e6400a89311242027c6608969021a0da44be872900de25b437d806d1e3a03ec4a9894b0056009400d83a3127a3ccc0f385e70bc6033406285730c6a2bd4440897915da39344a186190a9e14043aa85408a9f0da44be86c312a6252c6a184dd043e09442a78ad508861272726c041226133064b4836912fa1b0c78e8d8712c2330471ec3191025361e1b48e3d12f933066608968821b0da44be87290d8632c44b08b2113621b8c0f3810d19830da44be801500da03ec1d1893d00de25b4361836912fa254c4a5801b09e613ac409831b10da22143208beb82460674066814c813f03ec04f843d08fe2faa4b8c4010beb191440f409f80d61bec2fa8131002a25c404f894092e30054490911512e1027e18f809e98070da44be8953003615c45bdc4eb1742220204fc06f0df6005484b8d87048d01be1b4897d0d861bec0368f1d01f601ac00a839f074a2504498906900de248404f892d08d217d409889a512e30f744c4871587ca189a2fac0fb002a026407890d2813f027c4c643918ce220fa1a2c0f106e901be1b4897d002a01bc3ca898880df215c03743098586091a04fc837002a3f844a0406f86d225f40f88cb10f02449c417406d861203ec4b8806d131a11d41b7836d068a027c037884d109e06341c8406f842a03ec23a836912fa00ac012801500de21642fa8935048e350c04e850116f517d67bf802b004a01bc2fa88530e2a1fb45bdc5d90a7d027e18480fb00da263423a834506de0db41b4875504861c4c429818d201e027a1a2c36912fa005418480fb00da263423a8d63126a1c8c361836d042a0dbc38587bf01f608dc83f406d86d225f40368971002a0d145bd874f20a50d1600a893106d225f439d806d0f2a3c740138029197e20741f28345128241a4408907684c34284123406d86123c741b4897d002a262486489411eb626341308e4d127a01b44b4830d16f63f044984b7b86d225f407d8025002a00a4138823b042a300a036c01506120da44be8f5b131a393407d806d08d22e5c4d2841707b60db40c282e3042a2dec6bd84c5060e08ec601cd65126909861848f5b131a005486489711e3a03ec7268f1f1ff6098421e846912d2391c3a7910884c301ac0de8f5b002a24f4864894101f60db41308c0312d10986036841707b613141718261060d300e1868e47180609846604ffb861203ec23980f106dd3d6e07d847519a63fec0c6836e9e3f0c2442d8f1d1c9a0da44be80152192250407d8b7b08e606c41b684c9099a0f9420b826112d238f44984b7b92e21864184885b002a24f4864894112e23c7407d8f5b16f60dbc06e80cf18e23c7a5bdc85b002a43244a080fb08e2027c2e88b7b0d6d3d6e3318b7701f600ac012836f06da17fc33c853d013e1ab416e84cc9c9b25c41848e4d1eb53fee07d847519a6215c1b6884d05d641b27adc30901f6423c733497192e2005407d802700523fec7938f5b127941ae23a900c9ff725c400a80fb20d60dbc077893d004e00a47adcf5b1ff5428617591069eb70da47ad897ca0d70da44be897109e2005418480fb087a11d44c6883f20d6262486489411242199c2f38979019e439a835c0151242417e31f85e29fbf07c468088111645139627286c70dcd2e864a5801b06220c3c5764309804e00a418489711fbe3fea184c96d002a0c2482f893120d6263400a82ff005600940378ba10a7e15042db86190c3a40d44bc85d9127a1efc78c85a5087a214a5d0c36912fa03ec00a85010a2214545d0893506da08546a1506b92da0054184905f12620da44be90a10a02267483550a18056009429f85b7206a1efc3e4871713012e865d080faa0cb03ec23e847b013d3f7e184801512da3c741b4897d01f60094014873d09e23f7c4ae8271047609d449a82f10d862c8c2f380cf0662256483290a08613009c01483091ff544c628185289fbf0da44be81f112a6252c00d84f11646321471488110d921b1c2b985e71d66398c7ef43099e3a0054390836912fa25b407d830912621d540f882ff16a2273412b8945125a08541b6847d08f6027c845c7e51be10c2678e80150e420da407d908b126a1d4c184913106da0da44be86c301f6085411b870b1aca1efc4c6907f90a6063483f4309802a422c49a836912fa25b407d806d004e0094014843d061209ac10a836b1aca263423f8969061a0f9c601849f12b2064c6cb508b81f601b40128029211544be3248c08a243113c57b5095872a256479380faa11f44844bc4391802a42541c8506d8b66027a78ec377004e00a48368f1d12f2423c8978958a2630dbc07d512f86ee4284890c0fb002a10f423a898d223320fc878c6671241)) (q (ReplayFast.packedGroup 6 0x2584496848f12d2300c6088cb51741338e0af865c996b25243bc87bf15c130461588290930300544c04c03884e25e41a34ba19d2a25124b4c979084e0d1c00a89790d4e215c4a48427012a310c25882bf069225a4499820916ca0c1c0ab84c492c325e435388571292216c4ba8427069200540498961106a057c5bd843d22312dee0988b6e92c312c44b087c3128925e600a86a710ae25242138095073e12b44c98979125a2dec1ed8835096237725bdc01516de024c0aa813092f3005401d803d12f12ba60af80d68d4f005421380950d4e2ba41d58307057620ba574c0150d4e109c04a8c4316ea20bc25882bb0b120c1c03b87b702be08241a746a7884e20c400a84270d4e310c5748de7105e2d942c487b710570afc1a346a7802a109c6218ae91bce2514353839f132620bc5b2882b12662524237892d163f0c4c6fe4ae9802a1a9c21e8427188600b448a88f700e22ba4267837707560eb41cf8931127a264c5ba882f0c66352441584b112ea25244a2861508de179449680c506262e0c1ae8e7b043a086407080f710da1a6434f859111212ba62138ae88d4f109c26384cb075a1a9c574c15b10611a9e00a84270126310c6f381bd105e2d94499896912922dd4353884e931b056c0de498586fe32e24bec591200d25a64a287c30f0200b448a88f70d8a1cdc641883d02f220145c286e50dc61dac58b88070392134c167808b15aa234c4348aff163d20ae00a882b09622514621896916ca24cc36287c3162e20f44b0892d12db0f1c4094969905618cc25889450cb205544ba89212072199c496862b0c5220fc671883a896300543c08c430f4a1eb4572842f12d22524258896d003235240af897512420d241a68d47041e0ebc49e4969802a1e946218ae5085e1eb43c0897d1062261400c8ae912d125f600a8c4315ca10bc0af834906ee25a600a87a51266310c572842f0f561eb401e8037012e25a43198d4902be13f44ba85d906920d34303820f04d2178c29f84f1128525a600a87a512661cdc6218ae5085e04dc3d68781005a245447b8831130a215400c8975131a264c4b48805100e358474185c105ee0bf4440888912fa22fc4d69030931b005401d8039169a0dd41b88931087a0e8c17f8f19127925b600a803b007a25244b6898c95d30ddc1cd834901aa24f24c6c015131a264c3c087a50f5a310c572842f1062261400c8933007600e46b08b4d1261263600a89490f021e943d68c4315ca10bc4188985003225a45e5498590ae12c24b4c0150f4a24cc6218ae50f0225a400a83850f7e10bc4188737026e00ec01e802d122a23dc42a89750e3e24d459087cb03c60d3406080d5127a18540d18c410f9a03fc0708ed692d300543df803b007a25a44a449818f7e1f245f9893492fb005439b8137007200dc01688f7100a201c6b085c905fa24c44a18f8d01c224f41d780d50c3a046a258c949002a00ec01c84b113260e7c1b844b1802a24cc39b803b007a12c4496897995c225b63df89698f921c7c49a44b1885e12c41d5820f069a057c0a88831095a2dba258c015085e24cc01d803706922ec40af815103c6083c4188b6f0dd22c8425884f1126a42dc139406f802a01ba4b0c015012a3774608495987ae25060e7822c86d32154416410d89e613ac57440fb8d8601b403580fb021901ae59089b100d5043673b8ad504ae0a9457a40fb843e3b84385406f90b63bea036c1ef00d7079c575402b874a11a46b14029802a00ec01c830b061a264c693892c804f07ac1878336804b11d400dc3a506e5005607d8015003600944b080270746433a013ce03004b006c01283770c064252012c01b0c0603ec0158027004a0054305860f0c0e250c4ac897901de045c01489810a2a1804356853c80530da44be80150036183c4ac80fb0c063c9c1d4893103e2009430389791f7a25b408685df1e65006e1b4897d01f6005478e806d005225641d183a9074e2504498896d03e21cfc03589850d8a41a43c7836912fa1b9c00d80d11806204a035c01506d225f407d806d005225641d18941075224c40f883a712da30bc496806f130201ac1b290650fca1c7c38c85130eb10b363f3908480d700541b4897d01f601b40148959074625041d4893103e20e9c4b68f1d0e7e30bc496806b059a0f7409880eb06ea085482e42cd802a03ec036802912b23c741b4897d075224c439f83a3128207c41d3896d07ca0cec199881120d21b9c84b80d11806027e10a854e805303ec037898100da3c741b4897d002a027c4b0839f074225b44988029222a25a41668b7b034625e45d08cb5131a215417f8783093a251421e8cc18fc6213265ac06d01f6027c4b0839f12da00a488a8969059a3c7400a83a11a9e24c25d0c06d01f6027c4b0839f12da00a488a8969059a3c7400a83a112622e846a7898c974301b407d809f12c20e7c4b68b7b034625e4014911512d20b3478e801506d225f41d0893110aa0bfc6b08cb509392dee03680fb013e25841cf896d005244544b482cd1e3a00541d0893112bb0bfc2524029813e258401380292216005488e409f86d225f40368f1d01f60054067809f00320e94498873f03e20cdc19d8811061a1b942f282ab1032415a04fc0cf06d225f478e894b09220c7c07a806d013e093c1dc49538e823f7a00dc36912fa254c00d83370676) (ReplayFast.packedGroup 6 0x17a28d3c5ed1402194440d85ed0f36280264dd04f0c36326a8d2c40122db194c40f4d9b87fe207415284a4995b194427685e29937466c50285ed0922413c05880ad0156019c03286b10d72198c64d8bc1107e277407783a3022e10ec6cd8cac9937198c05680ab023e047464d916ca34702b405580652343036c08f519ba336413a8cfc38506c146764c880a112a23c7e17b8f1ea337186c05880ad0d6219ec35c51998dde1bdc1348756a32f18a440d85470f021dda8cac1df07c537463e88dd09f570ffc7d55193819e0cea8c8c0b70bcd463e3ce881d0546201a8c6c3a51ac5330e05780ab0e421cac3a28cc2a30b080c1a65175889a2e2a8b0c747177f01041cb8bbea16f137c377504f93a2413c85b89f4a23f1e548aa50b78c1e17b450089910142023c04689510122447c331867b140a27b431f85e50bc620ec27590b6a23f183c35885ed140202c4056808f011a024435c861913d213c482f89ec989f13c439e8c132092207440d86e90d8e1b2432882a7189d413e4e8860f0d6217b45008991016202b4050808f011a2544048911f0c321ae4331867b140a27b431f85e5019a178c313881b0c5618a441d883f0ac6413a88fc9e913a245848c2808d011e02448ba89ed0bda280431f860f0bca033c4ec85e30c4e206c26f84ed09c60aac37786f7189e1c840f1820913aa010412c81d3223d413e15581710b32413a8b0c3e50bda2804047808d012245828c5c2091a8145d63c09174a3130fb440e518781ae0d328c2c9d106ee0e541ce89d9168e27528c1c3ff09394606104834ca2eb17b4772ca0119df023c0468091103618fc4f64ca18b22167c40245ed8d1202c4056808f011a024435885ed10b6215465089e5140a198c35c86030c3618644e889e91dca27d44f6866f0ce245d441387a513fa1f0c677883ca2eb45d441a517f8f8633c28bac39b132202844a883e522ea276420e89e1088a3f5c24f917f09393b962f6885b13ca215450280ad0d6202c465086630d72180c30d89d10c3227a43a1839b0d122644050895109e23b948bb83e51f7e276420e89e1088a3f5c5be849f093a05b48bfc19d05fa3f6a772c4f113a21e0441390490dd2030406781e3069a27622f6c0b1015a1ac435e85ed1dc945f63e88ad4a2f7011c0824acd8e9a2b32659ccb3093945e6358882ca2ef1ac441a4d178f862f2a650ca05012201a468b89f5190627f43d28ca1107545d630780cf1f7e3b3419d5173819e27428b8c745190d45be5ca89d4a2db2f044ee503d883a318a68bcd170c06216c4f2861b0c3227444f4883f011e0234048844d089e27b427889910142254441d85e719b21f3c06680c50c7a2b5477e8af50f32304a68bc85b13ca1ac439b80b1015a023c04680910d7232545e0883f1076277421e84450f9227844fc85fb06ea085411d89d505fe095c68b81f11e7d345e0588065207a2dba64ac385192a0e6c68b511ba2361a728b5c2a5093945a63c087fd106a0f9424e516781824202809c30d202545963cf881aa2c7190c40d51618c4e27b28afc99101422544442888110da232c187828103b145763c586e4a2b718a43af883aa2b318fc60051578c0e178a8aac63f1035454e3248c00a2a303040824c19815e02b460c514f86162cd265ec30b061a32f44ee514d9b2209128a5c43d17a145261d1811c9eb30c3c7ac514788b61f44420431d90de0c728a2c39d00820402680c3931a01450e3738811066d35be05780ad1add4506234913f02a22b8a89fc39f069144f61f68a4ea27710ac5725139883a0f6a89bc7830ed544d63058c84a267293c5398d1b14dd44c61b8856106dd449e147877ca2130d2c1a3815d221144761a384198832106c03b511586960d1c37886f502ba161c884c2c100ed441e43a893e9fab0b247ea50e79036207c3cd83f71101434e3c18bfea19f16240b08076a193053c09850b78c5218ac41f859902e202d409d82d7110e224456a88af10da3bf471e81289c5718c43148171027e38aa850cae5085e20c284bc2390e3142563cf8c16a11f0fcc201845f11be2202842c479109d41fe42b90778fde11dc426506d93ba005c4c95065903e415e346849ea0a720f45be8e1905962b5269bca8114e234dc52f50498c163152823c02300421ba2814c965062a21b2807c45515c20d6c803c7bf17a924f64e8801712793ff6185837906b53fee0d0864b0d313f7e3e08a489f83019c032847508fe10c27bfc3e5087a02bc0558417094e11d44f089dd1a6234a41ad81e303e2085413589d49eb71ac41cd81a31e4f31e424f4f1f85fa2bda78ec83507ca12926a7c60306ee093c28d8d4e964b1f8c5c64015802a2c9277dc015208d3ba600a8ffc96cb00545b24e37802a41226f3c0151bcd387e00a9028978f00545e34e03802a3ba26eec0151c6d361e00a8e1e812b005404a4093802a024a01cc0150071025e00a80968077005401d403d802a00f25f9c01517e5352600a8d489ae300546b84d41802a35023ddc0150f7526a600a89a896a700545a94077802a01da57cc01515f12b9600a8ae495f7005457d4d4f9a9e18744e84d4f8142254406781a31296041477b8879008d32d63df876a98071d3c4fc4ba182c205541ef49798af2156a4b4c7bf0e3d25863ca8b208d4f005401d803912f20dc400a86a710ae252404980951326))) (q (q (ReplayFast.packedGroup 6 0x214c21e880f05ee348c4ea869f0dae019c034823b0e3e14047ad90df23821eda627ca010f2a313a87dc88101be2bb24acc95913d21ce44ac89e90bda27c430985c9042a43ec38f85011a2546a636491a8a39726440509107a20e1f828e0c80f140a1d6c37d85ed13e202844a881a305fa1a7434f86631942214c3f0843d1276470424f51ad84a62814358808f011a024442b8cc116ea20c47bf8f3ea1f7094c502895913d217b44f887bf0fc627f42e490598f0620126cfc7950dc9359e23a8bf8995f17b44f8843d08fe3bb44f04c9584a6281405880ab0e3e1f8c4fe8867195e30a2640c4df0a8925661298a05042a256439b85150e3a1c7c3a787bf0fc627544fe82510f06201a4acc253140a21ac4fe87e31dfd21ae39b8c8084a71cdc048808f011a21ac79f895913aa094c5008c9510221e548344c9592a20284048808f011a21ac79f85ed13e2367c4e8839504a628048128dd512b227548768885204207c44c883371026030c87d42538122023c046886b1e7e25644ea81f11b3e27441ca8ca3192a2794048808f011a21ac79f85ed106e256412989e1082e275440891ad20d12566048808f011a21ac79f8d67061a36942f689f11ace41646cf89d10122023c046886b1e7e0e5461b8dcb061a093c4c880a113f2472c4ee845519aa2b841ae8b830cce373c56a88911156231479b8958a39732544f285ed13e2359c82c8dcb0122023c046886b1e7e0c346cf89d1072a1b5c4c880af015602840338951074a2ff462b874f03c608444f4833709ca07147eb80c315ad41662f6909f13e1359e2f689f113c2427c6cf89d11ace41628e4c7df107a0b4c8dd50598122023c046886b1e7e17b44f88395140240946ea8c9513ca20dc4c880af015a02844a88795197e217440e864d07ca2bd481184cb13ba32f48718dd115a9359e1278091011e02344358f3f1b3e274464a89e5082e408c4ee80cf0122023c046886b1e7e0c2c6cf89d1072a438c2f689f10c2a32544c880a112a20cdc19a81f3235a471c6b38807101e373c70e88910286052c43d90589acf26440508dab1acd471e2e087cf1009408e05780ad074a11a42624d9f992a2794048808f011a21ac79f8f07238e03d42f689f1132202844a891c913ba0dfc6e68d9f076227540f8833701a203244098efd114622cc07281a5200a2e1c56a4d9f8122023c046886b1e7e0dfc64a89e5238e02bc05680ab2046078c0f889d504d608541ad835f087a03742628d9f022947264358c9513ca02b40558065074e03bc06d8114a38f32f41858e6913b946e63c09068a0470c2c05780ad0156261419b83e50182131468e81149d1b0fd4811486b8bda27c443590d71401318e21e8e8c90d732544f286b1084e20d464a89e5084e21ac6318065230d21ae64a89e50f0217b44f880ad084e02bc8dc84c506ee1cdc1cf89dd0756318c4e886d713220284033895103c6083c37281dd10220f6c6e689e115c211547eb87cf06ba21ac56a51b998c632544f284270d6201945ba84ad01ae0d22631cc9513ca109c35883ad0e6e0d1c1a481e30182318c05880ab20921ba459089e909be27e430e85150a7946b63588c62a2df148c0824fa5854a0aac2524f578ae615b434f4c95a37232543e489f8992b46e478387d119293c1e2f6860713e132562f689f1011e02340488c951d1b20fc64dc66713d9325664d8c95089e46e441c85ed13e246b43df916f132202844a88ffb1f4a3c1c4f484f11d1a3d5c446888105520a846344f578b7a3d5a783c5ed13e246b48dc87bf22de264405089510a2a2e3438f874f042a27543e7854f03ce3c1a7d2cfa513d214545c6871f0e9e085482e89d49f4b17b44f8808f011a02445918ec5102241cc713c63513d9326e2f689f1235a46e43df916f13220284047808d12a202443018fa513d2326c4e880ef238e472421e8839089e3fec1b7837506ee0e8c1d482151e7e27542a781f11c4e125c12b51c9a09213c42f689f1235a264405680ab0142023c04689510122030408a83a307523cfc4ea81f101921b9c27286c9107e2df4436866d1121471e3e891b8a38b0e8c1a34c9b9f4a27a430191ad23721efc8b7839b1935470e3369019889e20fa64dc5ed13e2068c8d691b90f7e264405089510f9e1f442e48c9b0d3a1a7c38f866d1072140456a84a3093e437c80c51c182962bd27d2c5ed13e246b48dc87bf22de264405089510a2a2e3430e871f0e9e274410a89d50f9e1f441cd82ff1e32153c12b844f1f4946fe43c8044a37b08ec3ac516f8e421cfc8b751bb8d861c2a8dcc5ed13e2023c0468091236f26544f64fd183460e6c7e851b583c60d1a8d9c1db041d46c63cc8880a35f239456a51ad93ba023c04685ed13e2024488089eca3571f0c6b051a9838e1b928d3c7d11019466e0a2849ea28f0ff41858334a09f19143218af49d0b26440508bbc9937085411d89d5008232322f6d04f0c36451c8d38c9b13ca466c502904f0bda280405880ad0156023c04680910d623ef435c89dd0cc627b431f85e501823a1408f5147a34e326c4f285ed1402466c502904f016202b4055808f011a024430186b10c161ae44f48fbd0cc627b44ee863f23523a164c880a1011e02344a8809106ee0eb479f830b21de207c87286291076451c2028e84a35302c405680ab023e047406085ff195e) (ReplayFast.packedGroup 6 0xf9c61a83350342030408b8d4f192a27a2718c9dd06ee27942f689f1132202844a889c905fe08741f283e907d630e441a8e1d1a49273628c89d1011e023404883a307523cfc4e689d499ff0ddc39b8253140a302c6bc885713ca14644e8808f011a024471889dd07460ea423f8f3f13aa07c417f8257042a33fa718c3bb06ee1cdc1298a05181635e442b89e50dae1ac428c89d10bda27c44c880a100ce01a471889d9075e10744ea883505fe1e043db880f100e31a43ad85930b8e30e481791cb111a088443b804504b540be1298a05181635e442b89e505fe205c39b80a112a2111c10e849d215e153c665cccb081d38c61a883770e6e094c5028c0b1af2215c4f286d7063e0c2c1d9824f1d66415464a89e91c621d3c4fc90d30d860c2c1298a05181635e442b89e50e6e3acc28c89d1132202b405580a112a21e5c3cc902f110a220406080c9022e03741af9031044e1f2c43685070e1138c605880ab00d2437a64ac5ed13e2181c39b85190142254427885c90a5a32547188042a0ab0c2c1298a05181635e442b89e50e6e0ddc75985ed13e2181c1a8831f0766093c28c80a112a240bc82a87970f322bd443c80431a9e2ea44f44d4f84a628146058d7910ae27942f68d4f13e135be2378d6e9e8303bc5cf4db3851e1de2605c737181635e68d78a0098af35e42674c0b98ae302c4f44cff81de0dd2605c091011e02346d98f3f18162754358882d10621e041f28cfe981736cc28c89d11e820ec41d489dd04a62814048808f011a3cfc605830b13ca1ac4759911b10660f944c2833520aa457e36d8812a2370c2c759878121a740bc82ac5ed13e2181c4c880a112a2032486985e309e613ac08689850dca0fe482a50d3819217b44f889910142254432385e10dd21b8c0f981eb0d8e2baa817c5ed13e2181c83d83369e8336cc7a04f5b84660db27a0c5191e4f2744781c61d234536ce1298a050d622564416883113ca1e041f28db313aa14644e883af016202bc0558f03068609d4135874f042a27e46a186c30a021b8c26f861d0a793c0e056851913a20ebc055861d023d31b621f8c6c9b67094c502839905fe32ca62bc5ed13e2094c50286b10b9220b4418878107ca315c4ea8cff13b2256469189e499ff094c5028c0b03e240ba62bc51913a2094c50286d70d6220b43c08db313b20ebc03380690f6e20c4047808d18263b1436181e313f2330462b8cfe9b6713c42f689f10c2217242968c9589e214644c88951182638a482486c90d8e010c0648db299031b146094c798c72324a62ec7251641146628c8a01197e14645008b2b8bda317228cc253140a14641cd8b2b13c9256642b8b748a33023c04680910a321efc64a8f3f12b21e0463c495992b227e439185ed13e246ec3618c13100a201c2e082c7190131e62f689f10c2a1ac463c80cf1f7e1b8419d4c958bda27c44ac89f90e46185428c87bf1d061b0c38491bb04a6281435880a112a20c7c64a87810f3220b441a885707ca27940d1911b119e3d6c252901b1006192c34f4c9592b227e439185ed13e21b0c38491bb1642304c3718805100e46a427585c1054209440fa88b910cf2404284451992b227e41298a050e461b0c07a80b10156019428c8f0313b23c9c8698b210dc6078c26f853d10ce32548c385ed13e20f944138427109a279421e8f40992b02440348c94a1a7094c50286d70d62256407a85ed13e202c4055808f00ce1e043c1882d106a27f442b841d0ef21ddc4f289e1052210d47ad81dd0a7e10fc6a0875507422772793c5ed13e225644fc86150dae1ac439186c3015e02ac047806713d21d4c8698c131646172427889fd0f02078c7528779106a275420e8ef104dd3c0e2f689f10c2a033c047808d0122313e63989ec8a3325644fc87230d86023c046809100d214043868709042a0b543e587c113fa146428d8c4f1e7e32043c08c958ab61dda640c95913f217b44f88615019e009c4c880a112a232c459081f31dee3c0c43c819922f514660488518989f094c50286d7016202ac0348c4f0eaa13f42f78544989f023c046809100d217f42fc855b18862d34425885316323c9a4acc0f5189e27a44ac89d919021d3c4ea839d192a46bc500851522be02c4055871f0a7a46b443351af8bda435c4f851ad811e46b48d783b7048a47060ed8d40a35f0904621515f8dae01a427e4c958e261c4464a4c81989e27a41298a05016202ac5c687e313fa219c6408c2892b3094c50291af0fc61d6c06785ed13e2182462789e912b20e545c687210e9e27540f88fd322860cec651825709d60a8c408830d06220bd42f2864b22bd46be62789e9016202ac4fe86c5218627543a787370f061b8c4338c80a1bf13f42a24f7f86160d7a793c8570911313e2f689f10b921cf44ac8253140a313c79389e51656215c7bf88050f7e213421e847508de27745c189e09eff0244047808d04a62814358885716ea3cfc59587810f0620cc4fe8f7f19813c9e1298a05189e17b44f885c90c261ac40d1839b0d3a198c86f87810f0627f43f18853087a3c9a86fc5ed13e217240d186130e7a0e6c34e86630d3e094c5028c4f102e25644c880a1100a203c65087bf05ee0bf4429843d093e052c86f89dd17060d847fe840f01c246ba86fc5ed13e217240d186130e7a0e6c34e866304a6281462788050f7e)) (q (ReplayFast.packedGroup 6 0x185412989f5086227a4048808f011a01a479f83930e9627e439080a112a2033c2f3813909a232a40308ee71dee1f2c7c34ca98122023c04680691e7e033c21882530bda27c44c880a112a213d447c88ff15da3024188864b066e07b403141398122023c04680691e7e094c4fa843113d21d2c4fc85ed13e2185406785e709be1c844f28cbb13fa32f409c912f1401322e03484311e0627a2034c06919522754645839913c9322e6548c8b13a932a60348377086227a412989f5015e02ac104875104e9322e034843113d20e1c1ce89dd13a21874654406980d22794783825313ea10c44f480ad015617bc39087510e9627544fc8c8b0d622564500905513ba088468689d10c3a0eb408e8d6f01ba43644f04d0d99de1e743cd85ed13e2192479c8f9f193e1b346864f3999de1e742f689f10c92264405089510f961f343fd86970d3e05b40cf8f38a0ab17b44f880af015a0e7c23a8c07098a419c500502f873e11d41b64c8b84a627d421889e90e96023404780910bda27c44fc8a050f9246da613c455170501a612989f5086227a464589dd0d6201a450085ef0e421d443a589d513f20bfc63e902e8bdf10c44f480b10156309c2a285ef0a7d309e26f8f070bda309a034c5ed13e21924034502f906a0f9420e89c913c1322e7838c8a80d333bc3c0809100d235e44fe8b6713c2310c2ad91269917094c4fa843113d240bc3a889d505fe322a2f9c5f30ded31f63c08cbd18fa201a645c9d50bda27c412989f5011e023404889ed0c6a17940608c8b0bda27c41a5834d07460f944e089d0a05f17b44f8825313ea10c44f480b10156023c046809113da18d42f184df0dea1bbc29f8209197a140428a89d513fa27e43a28cba9f83080c6a04ee587fa32e61bc8cb89c6308847fe4c45833631126bcc78519dd353e33386390d2d33fe061833699bb3f548d344318862146c03484f8886333744fc825313ea10c437787430bda27c42e487810dea20143df871903b6310a66ec25313ea10c437787430bda27c42e48cbd13fa1e045854cd180820e5c12e4cbd84a627d43c087a51dc9302e23a8c0b193711fc1b64c8b8406310a644c0ef07460dc2218c5ed13e218442e486b1197a1e046448431140a21844168a010f361e7464d4431997a32243c086b104a627d4047808d00ce01940488cd1106a1bdc1f281e31886322c10181dd1e7e10c44c283e31f822772668c5ed13e217243088cbd1912279450088630f3633445958c9899a31c84047808d0122198c42587bf101a27b42f689f10c721994334869f03424672644ccbd0f0204e4500878513fa1e743cd85ed13e218442e4851b0272280412989f50dee326c5028cd119121de2668c25313ea1bdc3f1875703fe310a64dc5ed13e2023c0468091193617b44f8909f132202844a88d530d3a20ec57a8e1922f904e62f686b104a627d40478091102e2cf46688edf19ba109c20b87f913c21d3409c4cd18d622cf450285ed13e2023c046809113fa326c6414cbd8bda27c42e486b10e42023c046809119de20144078a010f7e334466e89fd0f8628144ac8857186a3cfc426883113c210f465e83e5079e1da44094cdd84a627d404780670f4a1de476f86f703ba105c1484cd184a627d43df89e505fe27543a689f90f8227f43d287790dee32260ee8c42989f18742a24c3590ae105c60c4bfd84a627d405780ab0e9a2ff2605c4390989300e3358ba496f70ebc1a549d9841227361d583468bef112c7fe4519854e0a8c12b425384a627744e6851913a202b4055908d191227342f689f1011e02340488f0713b217dc1a549d993b2094c4ee851913a2273405680ab068642324eccf07139a17b44f8808f011a02441a485f78182313a129c9cd04a628146058d7910ae279436b806716f6300c21e843f13c217dc4ec841d22720d1c5a8c1dd041d17de1298a05181635e442b89e516f6275417f8385139a1cdc28c89d1015a02ac18581f116a2095c19b89fd042a088406089f9022a047c3f185f70e3d300e5bd89d504a628146058d7910ae27941c289cd0a32274405680ab011e02340488c031e7e0c2c0f8835d19ba0cda601c253140a302c6bc885713ca0e1439b8b7b13aa0bfc24e83e5094617b44f889cd0d623c1c1a4883501821e0469186950bc92dee1298a05181635e442b89e5070a273461a89e1180608545bd835b1ffa33444ec81e3083a0d1a5bdcc3513c210f467f8b7b13b133fe1298a05181635e442b89e50892111c6018215070a273439b86b10a3227442f689f1132202b405580a112a20c2c1af80dd022a03044a5833507ca0fec2498e1d1ada20d2601cc3513c2273436b80af0156023c046809104d6078c6688c03087a2dec79f89a11b4226125bdcd79011a01945bd4cd19af21ac439b881106161b9481e89d8992b107441a4c03815602bc4e6826b03c609cc61a89e104a628146058d7910ae27941c287370d6214644e880ad06ba037408a80c1066e276420e8c02986b094c5028c0b1af2215c4f28385139a1cdc358851913a202bc05680ab19a20c4c1ad835d042a0374139826b022a078c0608c2f13b20d0c601c8350f0241245908c0313d1273639b8253140a302c6bc885713ca1ac428c89d10bda27c405680ab011e0234048837719fe27844e689dd062610fc1ad835d01ba38c44ea83af1e7e) (q (ReplayFast.packedGroup 6 0x4fc3c28881119e073c7bb4db78c922d9a6cbc62f0c5205cc8744d9588f211dc79f4d799c0a29226b7c45506260d8a690c23717f1347611a82708427076c84c82129a1b0af41ed4cef94760c4c51c4ce994d607c45124cdf8f2a29aa302c73909e2181466f4cc780ca3ba2661c6c31a4132f65238aa1225e2862657cfdf148d32a6324863f1525322e2d085770bb131f611b836c98f7121460f4c438d0630d63f4884a983f1fac4264c198ffa1272608c2ed0fe9302e03280171311301e2a085430afe13f25fec18b16292e26024827496570bac034c06500d128160328685002e41b401d8a0180720dd24fec89713f927c6189900e93c30ff44f849d5849e27824b0c83713a9039e18f80e68fe71c8c4b0478f8f1e33a23f8c06502a201da32fc7f1013a1fca32dc65b00e6197a4fec0311f5127e671f8f4e93eb204481449f1880a423a4f4c73918d527963078fbe93c320dc756406d804201b2086c021021927763998c9e93ab0c7c7f049d1806639da4d8c0a51ed526464bf8e7c92fb1b1489b4935871a43ca3b2c38b1cc51abe39d8fd28bdf1ca44d845ed8e92385a2d1c7291e8d14e6054897c897300d480444318fc61c7a14fc29f0ec9094e1718ef08273077460840af8a82168c2a240ad80ca005c49a40ab80ca005c00c40918d5e023e032801717e502360328b8880d3005c01d4067808a0972032c067092201a421889e904a627d42f787210ea21d2c4ea8e2513f20bfc63e806513ba088412b81e30dee137c29c80ae80cb04e450285ed13e2019c12989f5086227a42f787210e9627e43a889d505fe0244047808d00d23cfc63e806513a2270465783e507fa0f9c50089e1198e20d2032c43113d201a405680ab00ca03bc30e84b892a3083437b41398bda019c12989f5086227a42f787210e9627e43a889d505fe0244047808d00d23cfc2488c7d106e3ab443087f913c204e48bc8a008d63192c2f246a19946078c63d86f48973036c08b40af80ce0244047808d00d23cfc2f689f10c0e12441d985e7234645ca050c3fd071a464a033c43113d20244047808d00d23cfc0338377072a3c9a033c5ed13e2279403389d50122023c0468e2704a627d421889e90ea202845008091011e02340348f3f015e02ac25c89dd17fa0e9466189f9180e09d41398a0503c608543e48c530e1627f48168cbd07ca45da25cc5ed13e2094c4fa843113d21d443038091011e02340348f3f015e02ac25c81e304ea1bd41d884df1a2a274225cc091011e02340348f3f061610c44f480af015a1a8419b833313a203041f283b11b2e347426240a18bda27c4303825313ea10c44f487510122023c04680691e7e02bc05680ab19de19243c080a10972277418586b113a20ec413a827303c6085419b80c11b6e365a358c091011e02340348f3f04a627d40678ca30bd6078c26f86f889730244047808d00d23cfc60d89e1183a408a050c5ed13e21924048808f011a01a479f8c1b13c2307460f406780ce028425c8a008d430244047808d00d23cfc2f68c0913e112e62f689f119de1e04324860704a627d4058ccf30ddd028603389e501422784048808f011a01a479f8393049e12e442b830d0d6220c41f283351f1603044e88069086227a405880ad015618748d18543022e129c2ff884e897301a42f68e468143279461a84170776094c4fa8091011e10c44f480a109721fdc7a844b984a627d43588ede81432814033824f00d2094c4fa808f012227e43fc80a113fa32f47bd40a18f921d142f689f10d96320c41e8c53193e427c336821f1d09019e048808f00d2093c4f2843113d2094c4fa85ed13e2264405089510e421d2c4fc8067140a1fe472387c913c204e450084170d623b7c41a89fd0f0231f430386cb1906314c40291c70ed60bd433684b905f6387225cc091011e02340348f3f0bda27c44c880a112a2034432585e715fa134c73b413999de35e43c089fd18161de2033c06704a627d421889e90122023c04680691e7e0e4c3a589f9049e279405780ad015612e44ee83b504420c2c1af835b01ba10f409c8a0110ae132c1f283350182187408b413984a627d421889e90122023c04680691e7e0e4c3a589f90bda27c44f2806709722774185822106be0d6c0ba88370e422644050895119de1e7409c879b11e2327c38786cd1baa018c57a890b11da1424044846289730244047808d00d23cfc2f689f10142254423a83a713a21a845008cef1af21e746ea81390f3627f44f08885165612e41ed8c0b851e310a595c5ed13e2185412989f5086227a4048808f011a01a479f83930e9627e4390899112a2306442683e50f7e400c7cf886d0d9a1c242688fbe8d4311d412989f5086227a43a5808f0122334c42b86a1105a213465e87f482730244047808d00d23cfc5958c1a80cf094c4fa843113d21d2c12789e500d202bc056808f00ce019409c8247191632a44ee8c07181532a64f28c8b04a627d421889e90122023c04680691e7e0e4c3a589f90e42264405780ad01560284033806512a20884185835f06b6037421e8175098a13341f28857066a0ccc5008439018202cc0f681e519de0eec08a879b11e2274464f80cb0d9a2baa645c25313ea10c44f480690e9627e42f6824f140a391c3e489e11a0a17b405780ad098a36542664139838a322c2f689f113a2) (ReplayFast.packedGroup 6 0x13fa963c07300ea10da27dc52f09f54b1653d83fd14894b0e17f8a7aa57737fc95d8aaca5830ba495fc28903c14af62408483002d4aee3c18ab6a5732abc6148ab8a56f217c35b52b583161802959d0b314194ac617682e50ef14abe2438485002d2eb61868baca55b046c08e815701b54aae55b8a3514be2acc954c7c1254f1b2c4ee52a5a05228b2901c47524054a8e88192a1873e0d1a696cd2d15561b2c554529f906a20b420b8860a53b2adc4358aaca5370d1c1a69299875e035a94bc6c50dcd4a5656e92939036192453c5291956e30a4556501586ee0dfc1b8906c9d4f4054409845b1d4d4a3e3cf82ab15ed4a3680b8932a517062c0c283e2a5132acc31f8a96a50f1c948dd445388a2114c56a528584120eac1a74e9d8f821b2c39587089353216c74e89a8a507066434c817702054a0610f87d70e1549fe33e86791293005c4a4527d8afe1614360527b860611c4266527980ee440c8fb4d1d83fa347293bc6cb14b549d611a9238a4e71c5c38f874d048949c63a681ff163949be0768cc6a22f06840d19116a4db21e40214465811623cc232526b91e6119a934c7952311499e3a687189c87048c7214e6b873239aa932c2e90489498e21a853ea4c31a143418068a4bf172481a4a0583120f8c6f482b3052524c63a28a2c909324c43418849108e210c502925d84860dd450085ff1c21212649886830d0a21244268485011d212649886830fde2124502525b8f0220b2498c9311cfa4966429923f1f9b356401d83749cfb12142438845243a025c047493197222f644278e25087a11fc24284871cfa3ddc90e80ab1f9a24c292bcc9915154956077861b0c02376c425848716292cf659e9253906210ac5b2525181de493e1d38372a49b08dc1b952438752490a925c67f21594926181826aa48f1e1456e4fd18c1e3f428aec7ed22b9491611d8b38a487121c920c0eb06e5404e0678a6320262a0291fc0f1240948f6307860b14210d162438344a477145c6a6847b08fa023a91cc74d0e3948de078847306e9489e28b847308e2489a91ac46907b948ce5fe918ca4631e0c6b0522f8b66063c1768016a45b175417c825c9e170674785522b88e602341cf8471198e0dc2914c517244f005c01e52258fce1f946635223917a2212910c0f1090e3564049521f8e8a487a6b1c3a11ac5487e3c28c86a43b090400b8df18fda37c290dc1590375486631a8c92a42f0e845f052158f0a201a909c3eb1f1948463a28a30a41f1fa4429520d874231f2905cca9103d48266a080d700e2083a67dc39d19f50ade15b8306a40f12141b652058fda1fbc663520390c6212a900c60718e547fe26f8c24a3fb2ad451b8a4d19f22aba8fdc3b1037204623edc2dd060d1f663ed87d8a3f30e9c5cb51f781aa0d228fac61f191203bc7338d3f17be02328f9c63f0c5d440e212842300ed3d861fe9103093e2b7460282a520a605147b051f1883e3792884c3a1221147be8f78a0f070a282a8f7c39b071229428f6ca1b073629fa8f5c3e507ce2e4c53651e98476359a8f3c4851e4d47963a28804a3c707fc37a51e185fe3c628efc3e523bb07f41a3504f87da11145b39189093e1274321864522d62bd48294fbb9fae413c5b984591f5a3eec44690e6a09f3f5c7d6883f16fa19c44468ad5209e439a09fc43f027d476e21f83cea3b30a2c00b51d78952212435e51d5887a2d6a8e9c44516b54746100842d0699473e3f7884ca39b09041198756a3970f848e3c1870261105620a841300ed46be3a58090a35b108420f8076a34f20c4416842116c9468e2a68af6a33b1fb442985af0e3d45f6234836ca2d70aac8b545d5854e17528bdc381062a08648415179a2f228bc3998aa8a2f31c9439f8a30a2772ab439f8a3480cb019489d50cf80ca433a884c06522114476032911ca22b019488a406f80ca01ba00ac06500293bee0328efa96cb01945b24e3780ca38da6f3c0651bcd3e160328f849c3f019470f4bc780ca2f1a6eec0651bb9361e0328d86802f019400b4d4d80ca35326a4c0651a9135c60328d708f7701943dd49a980ca26a25a9c06516a52c6e0328b1a80970194025404d80ca013258ac065162901de032807695f3019457c4ae580ca2b9257dc06515f545de15590d4a2e71c940f98b2105560cca8aec5130e3532761d48c9ca26f0d2c0fe8038a2371b148ae50f3857a0842874c3e321bf054c09850d38752399a1c6c38d200542860328efb105e426615f834ca11f21345958374a11b019410490370dea161c884505590220d7a814ca5704422a8209fc385027d175e35d86bf0b02175a811c0650cf6376c4258483162a403e07986008833019420c500981aa0eb41a44fe18c4e28aa7efc43f027d3f4e0328ae50ef13cb60328f2c97fb01941b8871d17fa1c627d4c48107b60b9c4294de9831e37a22dec5050b7a14aa7c3c2eb04893dee225884085231df43bb82e705213dde032801712593dae17282909e9f0194850882c9e8f16a42ad4b398e9e2ce279cc1ff1c253c9e3f788529e0f1aec35e86190bad3c0e3c28a489a27182c39e8d129def1d2c38c4ef1887a2e02774c3c30c553ab61c48a389d0b0fb43134e7d890e121479f4e778442089c0fa4e6387fe389e17e849c9c3b171427785249c2f06e435f413f87da0c4c5b391891f5a2e0c1e883cf0ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33aaa3acae5106951ce53e8cf114d951c630f83af01aa06d4447546f906a4b3ca36c0d515c9368621e8da0a8d72a9430a8a1ca8d30ca4373546799562acaa32c5b71019518e06280bea8c316dc35c524984624922491c06312461952a2fc28f03c15176326881aa6ab2aa45599355197d516e540938f14e151660ab81590691515e5068a0f16ce287257fcaff15d951560609308a8a7003418c81c9079e0f54221812aa8a30b941ee544f83c60ceaa26c2770ee5512e465903aa89321e4a1b54478346034aa22c3a51eb6006aa21c3e7071e1272a20ca69061a290aa1fc7a10dca0a9c40e543d8a061372a1dc59d0b26344aa1cc60b14e950de021852ca86b0ec40dc84cea86729b45b38a7ca8634e6441e542f8f7e0854943542d9df620c2a15c9050a1150a67b09121889a4482a13cdbd1475509605280a70945508e2c78708a8433bec41a541f8676033c0d34e8b8ca63a2a9aed35d283b181c4f74f1d8c663c72a0dc16d094550661cf8511282f48ac99854158cd619b456a8af50c9e100440f5413843e1f7c8dd54118ae61b8aa07c7810dc9466e200919b103d43ae3cf90eb1985503601a80330e19460e17c9182a2db10148b651658c9a45925a8c2b116a144868d29120a8170374300540989e61e7c37154078c1e03faa02ccf114d5500e0d0869ea803165c85f53ff8c2a04120a7c17d029e06ea9fed03b0ee5395e3ee8e56a7f748ac1b753f98c1629929fbd109258e4da29fac3990736281a9f9cc2f14994e0e9c18a3aa7e328cc52e8c9f15614fbe329865111014fb61048e1f0ded4fae06a834ea7d31b343844b058f022c129f3ca3f06fe294a9bec093003202541cf937ca7c305dc9f053e587e60c341e753e387260e745044f97843e3e5a9f0c16d02054f7e5128387149d4f7641f883b0f924e629edc413056a0f6a9ecd31f10794f5e3248a86a7ab26f43bc53d388fa11ec00b53d199762ada9e7d31f1a0912f635b84bd0d7149e61d69278a79b0dd44c953cba562369a686cd0d0419493e234924ea793100c40f53c783ca0c3c10d81d8a757181c9d553c587ba0f8417282929c632acc51a8a8114be38c452553c395223b045534e0f9c1e3baa9e0ca49180a29fa9dfc4cb098e06e41da5333a66629c2979c03d25e54ef61f68a72a77729945148a8b14a626e453a53b994d22d9c53c53af85ce4eba9dbc83b15754ed614183e2a76716cc3fb53b18c92295a6bccd791c0a38a45194ebb9d760db2990d32114d54ebe171871ea75b29ec5e08a58a757182c5434ac7958e0e141c38a26a7530c2c85953a794ba112c53f53a5930220ea9d1c5af0b661c7a9d0d2bf047e005a9cfc28303c14e768618a22a6474c8c51a4ff3955a28d45258ff3156d3e767ce8890a7371f0c55d539994fa112c52d495d94fe25745195397851e0f8a95fd2bf002d4e563bb93510ff14a3604a809701264a32121c24306d94e4e3e4870ea72329cc55a8a37150626e45305355a6aa2aca9c7c7c919e14e3640f9363a6064d8c51d538b81d6331a9c4c81f10361e1469e53878082069a9c2cbb71d8620ea9c1ccf114794dde2f59377103d4e06532844514e94dfe0a284a4a6fb01a46638372a6f70d2c25a834ca6f3382c6418a6ea6ef0f94060834ca6eb2ae455a8a37255229829b9c78514354dc6537896114913bae7758a72936b26d4538536f94da111453e533ba67620f272ac313070e39529a5d34b10754db68ec81e0803700e401d801aa6d729341c78a82a6d30e841a35367879e05c4095536594d22a845218e7915450a9640682a510094d8e1fe8a62a6c308f41ba535f95462bc4550535d9c7e27ba959d2b314754d6e91181f4a6b3179c0a485e2a6af33bc40952c3a58628ba5f9c08f1c222fca9aac64915414d4e1d5834aa6a31ddc173877ca69f0dfc1ca8a0aa69b29ac5708a58a6971f249a4ca6d19aa296a946cc0b015a005c9468948a68f08c40f0534581321fe2997d32f14dd4d0e80b8a58a6834c0c40e533fa122290a99eca632677112c527498d8996131c1d6898ca6730fcc1ea5337a3b21de299ac2850ef94cce21f8a5e99df34c4677533186de0db401c823d198d4cbe22a8a5ca65b29943088a68a65729c422a8a5ea65329ac2228a7aa64f29c42228a80a64b29bc2228a7ea64707c45254e9f94e228d452f8a81070e10fc74f5321887e29ea98fc7c90f862ac298ec78514fd4c6e52c837f14894c660c58cc6a62f1e1452e53158f82321a088c1110d7d4c4e1c38b00a6233004524530f861a42ca986c15f02c20d3297dc09b25f54c2e88192849c2f216470b530987460d2a983cc0112894c1665f8932a6070fcc1f68a3c9d3f29c452f8ab31d3e28d2980ca6b16ce29ea97fd10306914bf695d881b25214bee04e848ea5f31c7c69652f7a576206a97ac41906994bce01c8600a5e329641c48a16a26729b48998a24a5df12cc35b52e7a5ce29c2786cf0d14994bb62bc84f8a5d71f2453652e994e22aec973ca3513aa292a966caa11546295c9668a2ca5cb440c1a64db794e62a0c6db8aa6a5c7225c4ab52e18f0a29ba96fc7851571325e1868c96a5bb391c53952db861a4b661f390b2a5af027424452d599d228ea969ca6106fe2932968ca6f185229aa967c3af06914b361108af0961f2ab45878ab6a59737fc40e52c98c162a3227fc5370afe) (ReplayFast.packedGroup 6 0x56ae3f78e109e4f120479355a99502112c52f55a78b5e16cc38b503fa07e0f8aad2c2e105ba1c62ad1cab9155e30ac54855a1946e3584557559f8f862a3275fcebf155d567653c8a571ffa290aacdc5ad0b5231daaccc28307c1565eac5808d162a1c62acac2ed0fed564e3e1897cab2300ec01e871cab1f29141858a58ab1b1c7438b82eb0fed3be677c8aa6ab171c745958716ab131c642d8871cab0f13dc8d64d0f9a1e2abaabed57d14395616365876cab071cbc6435581851a35c2abfca6b14da29cc80b8a70aafb286480b8a16aa6b54d453e557b9c32127aabcc6f5057e1bbaabbca612686296aabac46f109d55cea74834caae31e54557556f948e29345259017148955b603980710f7955ae4c189c313f62bdaab4c97b137627cc57b47b98b121ee2ab3ca4b14be0c2c5258a5f143a0df61be8ca2aacb29a453c8a57137228b2393cab3155a1b0c3935451a8a20f82ab1c0f1198d1c9e3938b22aac3033c082555f80c623fc27a45418a8615042bf85d8aabb2a7c5438c2b154531f623d8c7caab70de41c08a20987f0de461f555994b21e0c52e5555aaaa4e64aaa8cd7274d2f8e0778be2aaaf05640de495d94fe53244ae53158e5e4c52aaad31f1081554e0d18a1eaaa301cc03887b8aa9f080ca2f554d883244741a4820b01aa01da760c72d1d81349e0348cc71a4e41b2aa5c3f91f1940fe81f8292aa93111c17b84a2aa8f172478f880caa8b21dc440804503da097247ccaed11f2543272cc79b1cb1067e325819f0d31550e0cd869ca807500c57a554185ee201aa9fc5010a7554f641f883b087a1efc6c3553b88960de47b05539a9160cca706caa71576383460a5537899e0b7c2645343a686297aa9ad01714f5511e7fd94470d3154ce1a3820b24f154c61898a56aa5f1c8c3c19314a5274624949524d87524932a96caaf0f4a2ae2a95ca7b1ebe285aa94ccab1575307e23b8c1e9287005c4a15169a2d21b8aa93cafd290154962c185d8aa47169c4255521860a081c5c4551f8c3e06bc35d551d89ee01daa8dc59f0b22202aa8cc881110a2bb445e80c9066a0ce41c581f6aa2f110c64b46b181a21ac2853ce2f2356429c57a51ab8f3207cc5904e578e52395a035c72900d5439e7d690e693431e0c8d54213998e2682108c2130421445e0529116a4bb121492e51458c2e4512a5fc74919f528160c78a04a01310948045141883645025fbc7e319822e444258685011e0b943bf92b10afa02347a3871e9353216c4d48bf716a503ee39480fa9e8b38fc7a249fd8c2e27f2035d04700d53ae67f68eb89fcb02a47f25053a7c652fa80ac0a720a5142e01a850a934301a480a42139342084a4d6d0471359505e1cf9416a91f1c8ca475117803a445a8ebc84523ad49763f7925caa2b1d0c6344a0581322812850c0752141393639291c88e6b1cd472649d5863e2752112c6cf0449504e3949412a6fb025c9be52818d964a028fac3a323e9367e39b8d9e9c3b1ce470e5513802e12c2842c6812109536637d94d8a78f1b3c9e35339861a4ce293dc3a524f53dce30d8f72a4ab19ec92a4f5987263d62707c3bb1c1d50062b19400aa230e7c5e2527f8cf649fa85fc563217d3e1642d8f84a19305f486450cf8582433aa87caf511022b541128aec97130ec45c4550d9dce13d2a85c6930945542605280a70949541e3d286f0aa0b066c34c42258f9a089438555038f9a233c38555018f962b523ebc7d704522da2a7fc4871eed53be3d286ef29de1bc2a7ecd2d10251bce41386f31df527a63c189e8a9f722a40954275a22a082413a827106060932a7cc20926d144561019114a9ef1b3436780c515d953d66648864a9e71f344d854f184062c72a77d2ed29db4d4409c877ca9d72a9454f8aa1202e2a9aa74c15101ad539e5848348a9cb391c53654e3948a1e0c52454e1948a28846b08a3ca9bf1f2455d54dd8f922aba9a2c09b2689536e2c487bca69b4d3455754d9a63e1f0455c54d789e22a42628c1e318a153560ed803aa9a70c4c6d254d1857a1bdaa45c0d12915533e4658fe8a99728f46518a0ea97f0bfca5f46eb906a2d9437594caa99b28947358a62a99705441a654c99546068c50d54c784124432a62c86b14f5530e53f838514b94b5e04d92d6a983121442954bfa886128c7848a42a97b3cfc0558c2f1eed234624e849f058a059c46854bb94ae28e46048a0aa82315bca0854b9948a1b0c52354b7815610fc83654b5946640d453f54b3813602643fa54b190b22f62842c859210952be1d593ec9c131b2c7045203a406214aa56c97b13e629ac53d813f14b152ae65f9300a90b521418054a999de2cd2a53c1470bc94bfe1d592fea94b0eac1a454a388ee11e460554a1860a1312a4fcf3f07e63ddaa4ec399185e3a6475b8eb503ca3b4aa4dd2b10ef204e437b5499802e24ca1abc70d06ae204aa4bc485109952564c48019925a2d9c00c549387ca207c605549187ca105c19a830d14e54ab602483b10c3a4ab2a47c7cd23760b1c403548d8dc2179a441c7cd0ff6220c56a548b81920432a44c169034d521e1f782a11a51521648988dca9031b0ca40548395f620c2a40cb21021a1b8a433c5cb09a2219c48c547f8c0e2852a3eca430c2a2822a3dca3b072a2832a3cc2e303be0932a3bc61d111d4cee3e48d5d9aba4cec5314ceb87ce)) (q (ReplayFast.packedGroup 6 0x56c0dd56a98aa21f543b556a78e7e446ab52c00f016a47cc31596a38b2e155ab50ca5b19da2982b03c3eb2c0d5a7e55d866715355326a648a7e9c2b385455d53b1a762297a9ded3bd15055a763628a7e85e70bcc251513d94a244f452f533d87c20f6c0c389549dd710f41ed8e0f9dd6383c99e569b952a2a6c3c58a98ad334204b4bc5e72d2b2a3c2788aacad2729542258a76ad2318fc540568f84f20ab2b46ce0f17055a2e33d86b6ad13088428287cb0e1d359e11b8d6699d7292c0608a81071e33ac538568782b205f40df56859036207c2b3813d22ed5a0e52b866714a95a06535899d14d946c63cb91b0acf720c43d68d48acf3298455a82211efd59d61058076a60b140c2828ad6a5fb201438485c10b92407a94dcb21100e46a4150825126b54776a6a8346a26f32a454d8635154914d629a804e9a3b20bc416841f1a912f961d1841d192a20bc64483470d4a076c9794bd39026408419d831115da0fec4404bcf98a2179a4bad5212a3916be5ca8acd08e62c5227fc07716ca35ca13ac61d04e913ee4c489331b3232fa14acca9103509361d88049049a09ca13ac295076201246fa81ad04ea13ec27f92f289f709d414a8bd284eb13ec14a80490762046c0608bcd04ea38842d785a50ea21d3c29e84df0d062f3a13ac2951bea06b402483b109fe00f402483b1052a37d40d6827509ff07f4924801684eb13ec02483b1052a2f344ba803b13122ce4644864904ea1d44982427584ea301a27dd6792cf61a9a14ac61d2cf20a54b3d8038891f162432e4295852a13ec07683b1009213fc07680ef076200e40fe92492022123a27fc477198e310c25591dd007113ee30e967917ca34743a880ed0e420ec40248d2d007244dc0fe84df09fe13ec21a9249198e4bf43418e1725360f94b3a52fd9a5a197c2da867925fa32a45875679876203540d9888e852b03b430e83b100920a5489b5675a4162c3a89bc03903fa492466385110a7a17348818346852b0ec414a8107226d0a565f28751086a13ec27f84df1a3a03b4390861d0762012444780c101aa59e403a803903fa492466382952cea2f3e5e794eaaceb19e4b3e4295965a1a0c90785b520220d1c95d82950f7e0f940f082152ce959fe5528a9f195232fab3ec5d30a7a2fb435c567b83fa109c94d4be581da18741d88049007207f488a8be5002e14446034d1d876201243a78d1d007159e688194a100ed59de28985cd0a7d59d69aa881d23762ab2b39d4c70ea209d2b38c09d01320c0c139808d098933fe1ca831119fd59be3a586eeacdb20b42c186c0acd7169c2d986beacd302dc0a38aeaaccf195c77d5665908621140c856639c6e1bdc1058203052215ec03b566182d605a41ae565f9d7e4d32a6bd4d7155d597615d82c10995596e10586f0ac0b331c0349604acb30bf41548806a9831faca6056578e9a40dab2ac8d304f9594e23f884ea8a7514c0fb4945802e2512b28ca27073a283a79ec79b1e79593e40b92f69fcb3f946914f6985fe08747b484a2ac9b2f241ad4ddb9bb60bb4425564b8fde212ab24c30f03ee0ceab23c4df0bd551fe307947eaacb559455053019bf24c02b22ca6b14e226d465f5539aa72178a9f7cfad27de439ab21c863109d490e3e69242ac83077c1224b898442096a5b5cb6b156d09365c481db049958fe09583d4ac7b29fc36595feac771ccc5b4563981824b3a158c2b1052558de1049635875e0d1a484c909117d58ce17e8789100d490e11491ba9c971f1c7254b1b959a08ecae392431635571e11d926681d703acae356318f1258be17d8806ac5b137c9ac562b94de10fc52e5321a6422962b14c7430e8a28a2b13c4f118fe179cb12c1e32c470304889562189da2bda7f3c7451fcd2b6e56d8a9eac3f215c427561d8c0e29a2b0dca3f0c0a2912b0cca6914d61814532561794d2295c21f8a78ab7b1cdcade561594ea30ac53d56138e562a82b08caa11566454c5584ac5870a2b12b07c31329f9583645d81f4ac173dd4aa352639916498ab04d4251e3e2bd41f4849cac0f0fa457a406785fe019ab02cf3f169a3cb2983c017260d580e86784caac0319249c655ff94c630cc51e55c5ab8a2a2c39e8aa8abfb430c53d55b5ab6a29a2afdc30b06ea296a38dc74f0e3557e65518a9f1486430c5164ea390623a8c41655f78e561d0c54555f58206273a8aec23b22b957ce2429360abe3275c7e389d2abdf1e5451a55ed953e285c51792c3138229ea84cd0cf21314d3e5568b9b1565478e3a891e29d5b4d3c7568a08abd7078c57355e9956e382455955798e9655e2af3cab72bb21db2af2d4b3030e214a6fac3b11be9578e10186f6abc30abc26255df9496261452f55c1ab8229b2618c7c10d9630c20ccc1991f19577616087b69fe732fc7f955db8ade15a434b55d9956e1b1455655d78e6e2912aeac7552ba7012c29f55d19b76292aae7c4770fd62142ae6ccbf1511572e3c09036ab9322347d955c787460dbaad9d5b31495571639287311511570e1d7908cab83291c1f98ab29d47355c75155bf95522bc455555bd8e862a22addc737155956e651a8c87150156de517838714b156d652b8d3914f14cfe99f8a68ab6729c464b8a80ab63290c6348a3e8e3708e438d55af8346285aa5bc485239d4826a5b8f76a12f1f9c84b4b79a4122de2ad6c7e70efd) (ReplayFast.packedGroup 6 0x36644a489ed0836006c055824f274a005c48a88f7005a331c03482230962264c693892d2c0a2d341c7802907ce179406888132a72178ca5e8cc90c5213540e685632a3112c600b84b1125a0c4c6cc894913da006c05583850446106c9d2891511ee00b440985e3292a18ac31496c309aa2e0c2a38563015a074c36186cb1c8652644a282970f4a0a42258c01b01560e141118d99129227b412793a5002e23dc01683bb096200a418b83150bca03042f187630c5618a4499813b09a613c44fa886f15da22b444f88770252034c023819702de040a258c4b11e7e006c0558223274a005c2f280c10bc61d8c49984f1128641f44c4841d259e24f464992088ec73cfc104911329260d32258c01b015612c46028c0a896336644a492ad102e36644a483bb003602ac1c2822313da106c9d28017122a23dc0168eb30bc6204c31484d50d9e1b0c66485630ec65462111cd991292106c00d80ab049e4e9400b8037198e088c4c98d27125a58141c7802907ce42cc2f2893d01820ea483181148447005c25889891b3225244f6841b003602ac9d2891511ee0d441c285e50bc6088c496848918da0c4c5c181770166204cb6184d5015a2b6433290f5204d088e9d2801b01560e142f2841b0776363c24f849d028205b417e89ed274a178c00d80ab070a106c00b891511ee00b497f822311022214454888d1b2e36ac26989f4a5ff27b400b891511ee165c3328d97204e22bcb62887309da250a6c7c3bb274a006c05583850bca030400b84b11312363c9d28d99129227b400d80ab070a17940a385e30962106c00b891511ee00b43b184ed0446250c3329209ad8a409a6c7c3e51b32252420d801b01560a5c1fc82a31e7e128c967893d0346409c42a8d491061088e2f18ed10ac618bc6cb80b502e622b4455886d15aa27d4111835a8ec717940a385e3122a23dc0168ccb110200a47fe8afd1026074c26a8aec896336644a489ed003602ac9d28017122a23dc01690810bc6469400c8b671036207c69382ab0ae2220444288a9121a365c269859713ea155c3b18812883736644a489ed003602ac9d28017122a23dc016843d0836302c31f8627234a006440d85e307ca0ffc693857107ba220422384490242223424ac62b0b2e47ca20dc01b015636644a484b11a4e0e1421e90f5274a106c00b8029204e27b447b802d1d6618d46c784950926552c34f4d8f9b3225244f6801b015612c46938385087a43d49d2841b204e18d42f184df0bca005c0148915005a0ccca9c81e329321bdc5b287b10f4a10846c744b1803610f4663806906ea482220dcf3f002e106c5b784b10262055464a52f3acf63472956c0ad2d86204a88cc8650159106e00b8f3f207e04c4038841b1b1d366600d80ab18c7005c66380690426260600b89811079084e21e844b27990096381870706ad006e00b8025204e084c4a490f1002e318c88c892d169224cc0129027042625243538c0b003636648365119804a409c1098949002e006c83684552231432604780ac98c7005c79f8c6306fe006c4c94c639e7e005c86489208037009481382131292005c631801aa1930094813821312924e942488017006e00b4663866716b620ec21e82d7003641b418590ef19aa24b4747893d07624ab44c4841707ba4324098815102294ab633386391baa4a3676389b10d3113ee31c93c8842701a44f68025204e005c01e8213015a10c4b6184fb13121a9c3b0d6bf1e7d13ee31c93068427084c3b089ed004a409c49e81bd00e6055c97f8e8f1e7d084e10989430df627b40129027274a005c01b928d127a18d47478f3f0bca1a9c1d580c12ce613ea946ccc724ff18746fa47618426250c66382752559084e4f68025204e4e9400b8037198e1d8449e83b10c6a17942f180c109be13c408a9499036643244f68025204e18d400b927f1e7e00a4109928d0666078c37b878116ca208c605528d802e0f94b5d949f1312215c5b2882ea4ff08249a9476193da009481393a50c6a3a3c2f285e31e7e030427896b726a50096b628943002e1d840568025106e56443a68933011e1fdc03789ed09e2302c43ec63f19b100963b080ad198e005c034894924fe009442c96c320da55d4569892c8ec34e9400b891511ee00b466380690df61d844a4927f004a216497989ed20da55d430d884b125a24f43fa831300de302c31f88130bca53dc8734761ad8a250c3e488370df61d0c1278017122a23dc655883d0cc610f4979801b0c3641b449e83891b0a2b84496876118164a3480b8f3d16923cfc18580cb1946439443e4761802e116c1c48743122a23dc3538f3f13520c2c65180cf216624cc0f987610d8626740a5941120355b1600b803d198e01a430c86010cc649fc59c8cab01595b0e00b803d00d210c438e89450e9a1b1449956c1802e00f403487210e561c7405656bf8052204ab3dcafb2cf50dce23a8372ad7b10f47fe53a58c06005c97986630c0e409c9d2927ead7711bc1ee56b9a5522512b5bc20929314a3e03882871fa536663448017122a23dc0168d990c0e20fc6e6845b1aa6305440f8ec7251d552e61c95492a961292b5ac6190a2a180269bcd3714e20c4c52f56b3819a1792b58c2b709895abe54d9137197d3e1e7c3871c9e7308ec3a695892b8e56446ac8f392ac55ab62c2930d0cb95aae35b86bf0377))) (q (q (ReplayFast.packedGroup 6 0xa44a48431128a1e0c8618f3f0d4e02ac0478d60805300640568017198e01a41098028805b1e4440d402985f21dec05584b11816005c48a88f7005a331c0348495107a20ec0bc802908b643944108ad522da1d8e79e8af485f3006405687630962302c17c87bf10763cfc00b843d26fa41b422e845b01561dec1dd8019015a006c796803d122a23dc01680690e3a2b8c3908f9310422b5447288ef080e2bd43cd881c91df04dc0984821802e19bc490477b80363cb400b892d130210f44ea84551e7e4df44c94763811e20f2258cc63015612c44a2849500de46dc81345d9866e0ccc0a382ab1e9912c624a801718c602ac41d84b1293226a487890268963006c79680170d4e430c79f44958f7e0be600c90c88427084c047c7bf011d084e109883c8033005c663806905f2264c62380191696252217cc01b1e5a0dcc05583990e664e9400c8949002e00f448a88f7005a331c110844b22f60d848418811062e2f04106883d0e1a198c0bb87df15aa221c3008869114e140c26880e51286186481385e31e320be474d4373803225245a584b1002e0dcc4c486a71e7e331c034843d0ec6125481385d900321f244a4476386164f322ecc019236e2522258c017096224b400d8f2d0e6600644a489451a361762258c01b1e5a005c1b989890d4e3cfc00c89d5129112567c28da512650dce00c894900363cb400b8373125a12c472a941713250dce1b98017274a006c79687330032252448a88f7005a125441e883f16fa1f7c2ec838704424c4c1b0881113ea0d5c0bb84d110ea178c497863f0ec5125600b8cc700d200a49d2801b1e5a125400b8221070e0eec1b9877b00363cb439980191292005c4b282210e1a20ec3ef8ba5122a23dc016881313ea135c71589208ef723dc01688110d9e1b341af886d016642aa24ac373002e4e9400d8f2d0e6600644a4891511ee00b441c81791f3e12542ec83870442327c10688110d9a21d41af886d125e02cc84085e50ec7192433945d9802e331c0348028892b4e9400d8f2d0e6600644a48f9f087a0dcc47e8017092223dc0168cc700d2504c10f845b0e16264c366937d249e21b479f893d27c6032457e8f970bce194402084f486e7005c00d8f2d0e6600644a48491122a23dc0168cc700d20dcc79f839322da12c41dd84950bb220ec0bc8763043e116c164899304ae493c0f6893d110a1944652476391de224422f8761844208322ecc0191292005c1b984b1092a24540168cc700d21f743ef889108ba00a6014899289633cfc00d8f2d002e27544964373803225242488017122a00b41b980191292006c7968733002e2454016843d26fa41b4110845b08ba083444844958032252400b8915005a0dce41e883f16fa1f7c4488671124108365d287dd0b361c3a01bc811061e0c4443689d111221f7c385402988d20dd200cc017003224cc0148c0b0fe6005c00c89330d8627b40148c0b1026006c79685a30e664e9448a88f7005a079c31f90812812178c27586e12cd22082014c017003224cc3618761002e006c79686a7015600a43c09513262a2512014c6fb0052083401b9027044721541b49667105d00de00b86a7006e02aa106c01b1e5a005c35380ab274a41b44dc892d222632540608c70806f006c7968cc7002e01a42584029802e0064499801b1e5a1a9c05586c30e661bec01e803703c62d441078f330dca01d421684df0ab620bc3aa88550f06409c2ec89450a7e1dec4a187bf20a100664f6801b1e5a1ccc9d28017003226241118d27070e08841b990270c6a179406080290d4e444c05581e320b900a69d2801713da006c1b990270c6a178c26f801913123cfc0148b35128a1e9420d86f70ab601d4106441b8f4a3df21b9c2231a4e005c00c898900363cb442a92f32d71088e00b80191312088c4c9837301561254813885500363cb41cc8cc700d20dd417f843d093a106c1f28b3b1289125600d8f2d002e4e9400c89890446264c1b980ab13da1bec66380690c6a178c26f849509630dd4898843d0746478449e4495802e00644c4822313260dcc79f94bd0052078c40986cb0dee1e944a2437393da331c00b80690d4e26a41b98f3f204e0e9c747893c8447005c49680191312006c79689b9062602ac40988570d962fc44a287a5167610a41484019a74a006c796801713da245447b802d198e01a431f90810c4e206c2f18147055615c457a8763125a0064258822320da08845c183bf092a114a3b1c01713da4e9400d8f2d0e66189c84081470c7e206c15588f7122a178c2b88881121a22a444288fd0dae00b41dd8d271b2e134c4fa84f5166a5a242ab44b1802e24b46638c1b00322e7c79f441b8e6639ac3e08cb7190d088e1bb838706e6264a00dcd991292005c4f682230c7e262431a902710aa18cc258801b1e7e3d3c1b48831128a107477d892d0f5e0c4c6fe893280374e9400d80ab09620e146cc894913da088c31a90270c8218f420d824f002e245447b80291ffa332444288bd0ec60cdc2f381c703ee13c4b6289428ec736644a489ed0446190400b88f7122a18f420d801b015612c41c2802919922bd44598d190c7e262431a902710aa18cc06794891d96127a258cd991292106c00d80ab049e005c0168cc700d2264c693892d2c0a2d341c7802907ce204ca5e833519925b0c06491188447) (ReplayFast.packedGroup 6 0x123c41753cd885e4f32b5cc67f002d34be6218c7b1a5e005a2a0cd87012902b605685410c02026c07956b78412595c5b2882727d55ab62178b64ad3b10f48f05697ad2e10b42178b652cf95a5e42a95c8acf70354b3d567d9a920da2b3dc3a3069159ceb568834acc7215432e560581561e947a78b3b002a0584b3155c9905e20c43d88d48ab231ec4b2d46818cfe1a02ac4d4e90691552eb3a8346aa53132426782df060d544e588858508351a063408016831b063400b524187524902a7bc9790b5a1de2a68c28f0dde5264a5ec979224d2f4ea6a87130de11ca61c581f10e521b0c65886e7129615c42758bd2804f183c06787990bce033c1ca80270dc233fc19d814b2099508e39187cb28462012a5ac6c30d9208b23b1ce63234a1d8a258c09b0961527e43484e915e952663bc85ad0ef952563bc877f0afa156aa49c3a5172d443e23d910ea82f0bfc39d8256a0a34144541541381360274245406985fe1d1c691878100d10c8e0e887230d8618f4320929b110a413446286e726b60c94191529b8e4646ac3cc929a864707449ad830b0646540c11553db951e2a2480b8a8a891b0ca42f4418787c20f6c0c3848ca79b355c41753c98906120400b53c58d0a005a9beca09148628f451f803d8b9200f29a9c3dd27b6055403b437d86160df2983c66d2b914bfea948ab2a5df1f6c26641bda8b206f2892c60d2102178c65680cd018a449295bc28f07c11f7e3ef8457107949d652b8cd514d1493e366881286e711e423b8372a3af12a490d4ddb8cf6284c319863f143a21548568ddb1062005c2d386bd23ae486a904c1e107b60854b5e512b802e08fc8ec87e705dd43c633e912a9c2708fc709871895d3180c878923d012a2ba43a5820324ea3d44378804b0f7e1e042a185b7100a1d143078a0695d3180c878923d28fe4bfc574860117be198c33e920917e52ba630190f1247a51fc04a92ad25fe1d3c02587210bf6493c12081df03b61c4c0798d41013605fc1db967d15d213f42ad853d0efe16dc95d88050c1e287c3e18a1aa49f17ec30190f1247a51fc04a92ad25fe1d3c02587210e3e4c1c079924f282e0e7c2e8836d0a7a13f45f692ef2cf9493e91287bf0096493c2db9352a49f14f45f6924f256d4d4ea5a8805101a1e0c96153078f7e012c04a947f247a180c04d809901e205fc0c581850fee59f49cb84fd0ab614f42db930715d24d3440287950c1e2872983c3b71a8253b43c08804a5ff48f430190f1012a4ab43a7804b0e4251fc33d96b525fe10c438f87bf240a05fc0c5967d21ea13f495d853d0b6e201297fc2410e2603cc0c58852a55b301c38e82350095493e27e8bed0b0e59f441a817f243542666a486b71e9e20b42c187b695d3109c42d8b75105e2ba484c8d48a4131efc307883b143d47ee9128777059a156400b51cb8e9645728dbc2bf041d4576ad3958aa2331d3484649938fc6264c21850f18a2a48f27bec73715292b5e5578a9f0cce2a523decf7d2206160c8678f850f7a38dc3c08ad6a1c3411c4bd4ad78822440c2af83e504ea0c7c12790e1003e43c4ade881d13fe271c5478aad15365a545388c131d8a4d6440886c70d924d6c14d82a1079e0f54403880f024a049c16b85bf15ad43c606082750c064eac0dc86b90bf647ea870c3e504ea438413a860b103a2a3a870c81d2d2d432623683daa1571f9483bc7e7002d41b623680168f7b01cc038842501aa4a143de426784ce133a831c0770cba0c14a1a50278e3256243fb4fc9943e0e245304f85884e3df61d58f6b868e3d7e0fe80949e9b295431a8a569e7f109ca524f2d8d8a597a78cca9510d62a6204ac0930129025e116835a812b025c04a80169cab395455d4ecd90362aea765caa71cab35d454e403b846a00ea715c1b90c3e37d26e1cdc30e3d366631f8a9c9b1f08846a14d2790b62d4c2644cd18e7e2b5457a879f1036331e2b58d22996f216483b471b8d061a1428a871b002d318e1578306986b0e8c7334c0d8626201440385bf1b56114c8708ad498170c5418b886d0aa638aa5f8d69d14f506ee0dd86b6978f076c12249d1890a121c8ae80169327094c3bf49898ea2570a4c0d5c71e7208ec5668b1503160dc24a4c9490ef21ddc7b580751e8d25263d387a91e8e3dac3bf494581c211241ae4943806200cc7bf89a2927b20ec16b883e9267005c33f8c34925b34745b28659084220c2490c7a5105a1bbc48ac585178d23de3fe84a491df3d7c9d48a509043121c00b477b906219646f346a794ee3f245154613a5ae21342d9884e838304d40e0816289630274246449589e22842109c41d239644e2056ce210a8102ae20e882f10622cec5b287b102aa4c3410193c4811f29746158a5880d333447668ea4807b068c309869e805319ec6ed401b885a20ba00cca890f062a3200bc017007a006c7968019015a00a44a496c1011e52645f9958b0f7e1d2c4a180691312084c0558c8720a21e0481382f986d221546a48657105e13e4a684213811e526400b8069131200a44a48019015a00f4ac5874b12862fcc3df96c100361a9c42b89a9204e17244028781105a20bc5a984290b0a2542034c019015a00a44a48017007a27b403484310c7e4c1a047c0291292005c4f6803d003202b40348431128a023c605863f1819023e00d8f2d002e00f400c80ad00d2)) (q (ReplayFast.packedGroup 6 0x178c314916f89c6155a7edc6352a091636395880511fa16fc650858d0b1e1c2436786cd0c6213d443680b50bcd3ae63958a9b13fe271c4c38abb29be425c7fc9731100d2efe3d28a810e562a6c4ff89c7130e38dc09b87810c062efc55d94df212e3fe44028807089e368e7e18f1e977f1e94395860315022a6c4ff89c7130e38dc09b8781177e186430e8aa5226e218c50e972b19261a7c33186690cca171c4258f1f1b452efe3d2872b0c062a0454d89ff138e261c71b81370f022a3c7ec8df5177e198c33d8aa5226e32626fac7bf0fd61fa44028807002e16fc0b28f1e977f1e9454d872b0c062a3c7ec8a8113fe271c4c38e37026e1e9c3c0884b10a6218c21e861b143a0e6c5df95b9100a201c2df82fd1e3e065c606c49f181a292c067916f1f7d30364c389ff15ea271c3c0831f041244246658c0d14bd2efe3d28a81143a0e6c21e872b177e065c251849f05fe37d25dfc7a50f961f3450e843d150227fc4e389871c6e04dc56a8f1f15ea12742ea8bbf1beb28d4653c3e50f4a2a043d487a7004a11fc52f809503fe4adc14787f124120d345254025950229c41f38a4b04124fdc52f8d37004a31b2232c7a5143a214c21e89ff138e261c71b81371fb605b40bb849f01fe0f9406080cf2302292a17ac7a509222acc54d89ff138e38dc09b87a70f021b5c6538aa5226e181c2f192ff106e0bd421e8df50f9a1f2c6c4866319321a64aed816b11e2119456a831311f6493c27a4df58c0e1cac2f1849113fe271c4c386d7100a201c2e082c91bea1a640b589b11f1a577c17d8a349beb201c16488050b8231ac3348539112223ec482950d0d9a4bf217ac7a50e562a9430391370cb62a6c4e389871c6e04dc3d3878105ea064c0ac81b30d322874b7486630cd2577c5258a352946201c17d8eb885eb1e9454d8aa50c0e1794060872b138e261c71b81370f4e1e046fa8ca52bbe292c51a910302c60484a79880705f60bd475c8669033153ce3d391030f4a2a6ca5186630c55528e3df8aa50c0e362442584ad29cd37d630385e50182124439589c7026e1e0450e8df5151e32642e48c6b0b3e19a4a79869e9beb18747438a5f2946292c68c830b01ba4c4c6fa8a34a947440c8c9c3ad29cd329e3d28ab31c6e528c42c90970f4a537c55d8e37036e1cac54d89ff138e261c09b8781087a329c50e860f195619c43378805100e0bc47ea8ad51f862bd417d82a1054628d4b018a4b072a464ab01c3ab2e09577e3078ca50bca292c060930a9f8718f42b485e2994f10f43d294df157638dc0db86890e562a6c4ff89c7130e04dc3c0861b194e2a3c3058cab0cc619c43378805100e16dc1788fd50d723f6c86782a105463f0c26283ad2bbd329e3d28abb087a38dc0db87a7194e4cac8fcc4152e29329e30d8ca701de47d48fc804925d1528e0db8ab329462aeca6f9097087a1cac3c08cab0cc6201440385b705e2580c35e54a3a01a310ca515735a56e0252b99c85918f62f62568c04915a14bfeb4f92fea5d720ec9c292eaae63113c78f4e7f836e39faad4d5a915755cbeb7f8a38ae5b296c5188a7d139229b2b95caa51502068c50e493398f6121c49952c18406553c6c392c104955ca610181e0ae4f28d48aa8a2aae4b1cbc69157238cce2a5ab90ca2d0cce28aab85c4cf2e161322949d2931369425e55d94df1079024684b8090a60f32ac3358fd7260d5c7e7ad8094ae3b445404a571b8b1e1c3ab8cc1ff268d5c5e0dc861f0d71024600b87e501212f7e30c8bdeae2b360c04a49c588d2105c5d389c5105d2dd61a3842716ea20bc0af8b65057e2b942c487bb0cb95c4e1b682dd17b127162c484c9098e056c15d8076932727144c9571192b21624417484188b6373c420570f8c6651d2b86c0d52a215c2e16f82b69baf100c6eb881cae13076c1245707885e0d22b82c42509895c0e0c79596ae03068434e56ff947a112c52656fd80e6355ca1056fb8906005ab7cc47f2ca621342d994b30fea0b9c81583e3084204c2b7bc2e904955bd600b96f381da1802b10c67b10953a9617a96211d495bc604d81b10cfa175a86fc0952dce48bc9cb90df1b055bbea9a8a80837759ac2d381baaddb06042eb557daafa287ab75c79d20b55ba650e8c0915494ad695a8aa2a027283c8098a3cadcf02548ec9494adcb1fa43f5801697e717e4342884317e55b8e957851718ed5b8654f878315455b7e6158a84a803500452252b594362a647478a48825f04bc6f492b507b95b7611a8b38adb7299c5068e8f14754ece93093b2a34715448d156d98cae2d4ab6bca25061a2882b6aca77088a299a788cf1114895b4e426818f10955b46539830d149913f627e853a922b245441655b185fe28fc3a395b08427107488983e102a2084aa00cc2b147d244e2cb827d11a6244c045867128015b3e4278479002d5b3623a8e6887bf207c31583e502420f7a9a9c589219e4d4ab5cca21072a281c7128e2306ee5ae473356cb898a5b2c15783daad970c1c16d83daad7311d42348a3712c228927f0ca3507ca3f825eccbd9210a5ae2b64c47519a64214426867f05c2005ab63c1b90c3e1b02b62c6cf1026074438656c3944a45fc5195381951a4e046f952138882110c1f49212ad831e94b398eda9f0f3e1c38b53eb875e4faa0ccc69903321a5ab5fc4272d7b216c41956bb9062) (q (ReplayFast.packedGroup 6 0x6e42a867b10961efc30c9697213229ac00d842d21421cdc3c182bf10620d1c06086330bca201430785b702222832575ca6515d65a5c53584f125a12bae42a867b10961efc01490f514ca298c5338a6f12ce277c4d38a3b0e8658cc7ba90fb294649545368a0d0d9632ec2818813194a0c3c188864115d543ee5318a3b071e10f433d896713be269c5278cef25ae12241ae8e7b0302175c30d88131d66283436990faa94752dc3408b8f29fe213aa11c59f2845527e2e48c6b101e3284a11c2cb11191ce639c879903de3b129d2c62b0c525a9409480870aad4cc623a83a5098d4c3e1038d48a5ff1b1457352fd8cfa03b4b5a52db8ca65aca96cc80710161d0c2e552c1a1d6393457b52af8f320fe40f9902d15cd4a6e3e8844d10794a4e33185ff12d220ea930c66d1c321a622d7c74d0b5e4632921c1df0ef131ee18880c9066d24ce42a893318f61a044275209918e08b28f5cefd0dca1b8c0f5949ea3571cdc52c51818f8256127cec76f0ee21f1c3e28f9ca2df13d42f450a7841613dc93c451f8a3a147c2f14f698b922a92752c60d1d490e061c08f68a0b35034a87505380c24a6a391c723214d404e40b92929fb31b0ca114fb9803e59a2776c64910453ae61a8968c9c630624af24ddb8e6e4162424c3511091368e3058fd893271f8c4c94bab8d965aa2304c6111755067e304819e99d71c8c8d54ce58e46490a653c7e30eed303651a94bf151d2efe1cb905c837f287451a9145151d06eeb488a7681b302540dd837106de57cca6a92af24c203646a08ce5026b144430e860081b302540dd837103be0dbc95780d90cb6121c23f813508ea10f4119824101b630340df8bbf022a046430e804e981b535404a8bdf19c92efe6068bbf0d9657fc40994412dae414cb6d4c0d9546286c5378a491dda29fa32dce37293103660dd836f090e11fc09a8371012a57cc93092af08ea53540ef8241042a329c1a38ce517be1444300861d01b2070432d8817181a2efc3958af12569329e0dd8371012a0dbc957847f08ea10f4a6a81df0466090410a83e502ba0d2c2198817181a329a672d1cd1639329e6538caf19c9329ea668ca7146239ac53e4ca78e562bc4b1e8e531465303601294988377025407881bb08fe326c0ef90e91b2106ee04a80ef1f821b5c6068a0d1476329453380ef0bf603c42f880950c7e18d45388a69135206ec95790f4981b03c409a80ef0bf617c406e8095038a3034429836d1eb64cc43df92050fd208546538ce5948e2b245b48a48994f329c1868ce5177e42cc66995c099cb0c3459a89c3153228cc4c1924f1f72033c65289e5228a18f471d4ca79412286473c8a1a981b025421e8475090a4abc90e8c0d1412286450783e7194e06ec6ed881f1439329e5048a0f071e284c186899728fe285431a8afd102630bc82994f4981b162c3078c0d147a267c4af89d714820e6c6538a43034618d42f28c93019a19a434f8da30945329e52081bb149632769b18626981b0c341ca8c0d03764b6480941bb90aa06ec8564c0da5b629dc7478a78977f291c50c8a7d23d64c3c536446583fe09ac136875100990bd630086850d065b9a012c7a91c6e1e9c3d2878115661cac17a8a81177e1194303860f0c162a9450e8a8f193a28d4adc82ff2e4a1efca6f85b7093210f47358c0d004a38c264ec1b5150251c40248a4b193a297c6538ce51d7219ec6754eb98fd61fa49d24ceb90a610f461f80dd17be5b9a672cabb29be56a441e4ca7836a0124a3880ed022e05743f8973519d511963d282f515022acc5df8a9b0e5627fc4e3878108ca18f47e18fd90bc65c944078805151e137c51a82f70f7e537c3e587c90ea2329c42588630d1233946fa96e702ca21d449786749beb1744288853a99cb18f42f185630c51329e331867b2bb62a9224cd4df0f7e329a232c7a515661cac17a8bbf150238dc09b87811d72119440387bf093210f4653cd8916e3213433d886289331e94559872b0f020bd440785b7100e1f2c3e687bf1c6e2a0424c8bbf13fe271c4c38137094612746068a5f004a292c1fc8b71187d00963df87a51c6e0bd4540849915661cac01280951b0e329c96040259566009474f4c0d8f4a38dc54084990946064c69788630cf61ae467b8a712886292c98687018406025224cc39907360e141c78a35143a297c52580d5298d11963c087a51c6e04dc5408eb913fe271c4c387a705fe0bf451a88891102234c23287bf0f963c7c380866302f205cc0bb84990e0e02540ff919f14be442467b95b28e031e943df8a811536271c4c38fdb154a19ec6c4843d0932140438087070c02025406e81c5181a29c467b919f14bd30360928aff09ae18c224cc7a51b1210f454082ff146a0bf417b872b15361d6cb62827f181a29c409283d309320092606c7bf19ee297c1c28ce5042a1c0c409830b14961636aa7809488cb1e944ff89c7130e38dc09b8a810dae1e0454d82fd110a163478f872b100a16dc031891f122e3ae43ad8c0d0cc619a40b98aa50b9637d423281b50d7218cc2f1916f0c5d119633187a505fe28d417e82f7143a0e6c2324c0d8f4a27fc4e389871c6e04dc54086d70f022a6c17e88850b1a3c7c39588050b6e018c48f891705fe28d475c87a70eb63f6c55285cb0cf637d4429843d230218cc35c8193036a28741cd8c0ca303) (ReplayFast.packedGroup 6 0x53dea8387a5137a1bbca7b877cae63541c3d294ed0dde25e427b809d2e4b04e4b7f572189be3b6ab82c90d0aae47cab7fc7790efa16b42ad56e98e3a077c7c356db87b64cf40c382e90e315b5e1ed969d88fa11ec00b49d193a2358aad8c03d142d556e45781290c5d537e3a382fb0f3a31a29bec7c315312f3e5e786e6a45f2aa43e08aaaa45b11cc0de521fa9b22ad290ccab30f822ada827d4df15653fd662f8ae12d013c1e0778e6722620a3c9e98135245e16ac3bf4df194ba32ec52d4cb594ae2a9c77c8ae0993b13ac3734c7988ea0e9c0dc811109920ae418390b9292d2dc6213970b068d254680c888d0fb23fd2321c74f172916e63cc8ae68a97199431b85b90d2d0e5e33d8f0685e701d43d78950848b09141798a4d1e1e5b5a179ca4105e6292c5108245148e282451c8a3d2ab6152c1cb459d9096213424093c48a971efc5108a47147a26e451d854b10aa4bcc657454b947a288452186351926198cb4e8852872f1ccc51c8221141228f44eb895f133e327c3878d8510221b34575835b01be10f4223886921ea12e490c8a4285e728841228a471472282451e955b148228f4179866318f22f0452642f3872e038406f80dd147a205c399822113ae257c4cf854b23360d6c40883150e1a327c280859d0c02180c8c1863f21023c0407b82f28a9728f44eb895f133e10f4b7f844710a61efc3878d850a024c143008a3f0c32590a1cbca3d0e6608841b0835f087a5bfc4088c791b12327a122ca09147228f4aad8a2113ae257c4cf8a41072e292c1228a4d2e5e45ec8278bc1220240645be919b2306198c5218b7101ba0d741b08317043a221c56a88af15ea21a409486430a9618ba5b8c9d712be267cb5a921e848b29041cb8a4b193a28f45048a41072e292c51c8a212ab631e412280dd16e109167938a091472556c51089d712be267c65a8a490fc6362c581843d002e460c8458517048a48b417a4cb59e4e28e4aad8a2113ae257c4cf8cb510a62c0c21e80172306145c6f88601048a48b60e296db243f449451f4cb58f7e487a5b8ca3d149631e479389d712be267c9168a4916e20d741b0919b2306204410a821d1be2005c0b28b0323463c0c65a522d9e4e1f8c6c58b03087a005c891c361042a422a63cc6630cf631e45214b71949210f45258a3d05fe2dc43df912296e32dc442951238e8a48521cbc8171482282451c8a3d2ab628844eb895f133e0bfc3a29123245a290ca3e81a323c21124223843f13820e5c9be95b1028e18ec2f255b199963e347ab8d22a6fb14543a2851905560a9c10a8c8708621efc5248f5110d629121cbca09147a290c0d189d712be28fcad8937d1eae18ec1cb522d947a1d145048a3913ae257c4cf885521ea19ec5fb8b91005242b452480170f7e4c6424196b5147633bc91e8a3f18da34e44098da30082037c10c86d11e162bb4b198880a24728f451087451482282451c955b13ae267c526972f2dae45ecb7487bf0fa21f3c521883f2032198c04588bf224628fc0209161245a32340fc82150dae5bb63ac8718a2471454b5a91230e3d5ba68808a3cadb718648f08a42adaf20dcb97883c95df2bbc55b55018f9a5402b69c09b2dd95b1631f8a54a6330bb498c56a9909a212c2408680ad3f212ca4b8680ad37492cb699497002d449631f9124ad1b033c5095669948a58f63ca91551481580e2888542abff193c40f55e58c661ae2aefc70d05aa1c22abdc44f2af557061d28be397c602529e2c6832789374e3228dd2998b331435e55b38d02212aaa1c73d0a59543e278905eaa0b31dc04a54ff812a456c6ac54f580823982a79c515296f31d404a522b915e365a66dc31519b52f861d48be0959f2b3c04a4be181de2f828ebce031911456e2388473002d353e9158c3499c31a044284c0ba26e2ba4a5b94f31816338455b8a9b154a199c8ad4ce1a5c644dc18f881f19c227bc5518a57142a1e4422a91d699c30c7c7648ec719c21e1454c4ce18556353c333856d1aa645dc72484551345302e89b881b25c6271c4ff932b14be2adc54d8aa50776116c22e969f1d8e2244605883b19c218a2a79d4b7226e53cc40d8a9b16b62a92a79cae9296e44dc41f97210bc653ccb4d8ad70cce1cfc3708aa522362a8aa79c781226e178c26f94cd8e021bdaa5bd13715764b7c40d53b7903629c452f8a9b154a199c66a5141ad3e4eda5cbd141073e11a45cb82d115c5311634b86990ada3112a01c7cb0ff6500c4415111910246c40f986e8974b2e943ee9110a8932ff41b651eb80c215cc2b591eb1c5251220d4ce19035152ae1bf830b21dd528e3ee8b3ea03319c480c51d7a5b645da83ac6dd20e943ee31f94aaa1431d1c691500f85f6096a1cbc39700820bfc0d1810522c227047d283311032332a7bbc66d2a853a8e3978d319602204464f4bd983c60df2575c8110e0a0d7a0d5c80d0a3a32ea00dc01b10aa00a2088c1b9074e133200dc01b135221545ec8681022243d44258a6b013629bc58a85a7035618646158a648357385c807411190aa0444536868106e61fd442841118d022e3c8428f768037215457590f5005219ec4258d31141a29bc00d8a3b0c32044430780cf0bca18cc1b488310d762d940d591d69a63495496b848925fa1fd2088caeb14de006c51d885514d63a8c36286331026329469892551419))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c34c88010ff6064c7438a4d1d96287c0cf888511fa178c75bc51b155e137ca86966f09aa134475b4ecb83561d7c2b18aa70c0e3854557878110ba09d41d685e309be1bdcb8583e52e853a1e7438aa69d6f1c2455a4e879316280c6048a1f22da181c24885e501821a644fc81931c661874743816b1a32298272ac4d30aad158e5538a910c2217243a181ab10ba1d7c55d856309be14b43ce879b0922280c4c597431032326434f816d028621cc45b81a501fa17aa2b1cabb0f3a1e6c3c08e15154e2a442e48611155e2aec2488a031316326434f819302da207c1f2814310e622dc0d287431406262c4e586ef0dee078c2b18a37008217b4295859b1d49158e1348266835706ac2b1875e91f3385465f475f9d962aea2b1c56303562a9c3038abb0f2a1e743cd8e1515762a0c501898b153a207c2f183ed080222044429081115223f46cb84d309e9158e0d58a83154e158c557875f0f0223e45268e5524b61bda72acaa70e862a0c0f18209146e0e6417f905104ae0b5455d879d0f0a1e6c55386111406262c4e58a9d1c2a3264a0186690cca441a47ccabb07fa5d0a3afcaa7035639522b1caa703562aec6be8a9c8357218455385631d6e23e454881ab0dae535c8038a9c835729cc5418a031316272c557960515722a7492d875f29b21b2c3a18635200e1c2464c88130cd20c6418d81ab05ee4c123afca9d0b920c7c501898b139647f472787870f1240d43ae875f09b6401c409862f09c60c64721525b953a137c803c63519b123e675b831f0ac629cc5418861154e262c4e5851b153a401c55796051572136c303925b285a197409b88f919e62ad455794472aa71e04b3748f98c0e1cac36594d90bc6204c38483190636134447c54478c0e2abc4c589cb156a47f43a5874505fe1bd40f18c871a463f6c3e38f8d07d25a3a92dc60715722abc28d898b1396157c3d784f72cde2ad490f872b0d961c242f1881309a20c6418d8e3aa00f1cdc2b18a73153a3adc18f8a83154e262c4e586070c6a178c27585e52456401c408831306362bfc530801310d222644858fdb288e2a7455386350a36280c4e58665012a554c56a925b2bbe2ad27edc6691fb5554e28485950b3618a292dca0313161454922824118ee28dc64487bf143e321c06691b0a00f2a9c54e86350c0e1cdc2f186d71506204c83986c30dba2ad428a80952dba28dcad0839905fe401c12b522b8d9238f2800c5c11d731f146ed4eb78ac621845538a4d25ba4dacb688a7315060f9c8598a1f185e0cd40f180c920022abc75b8ab517de39e455c4bef8f4a248476d882d0ea22fba75bca7315060f9c19a80c903c63adc3a689210de22ae43c094832456071c75c8be114c148ae4c589cb24b648aaa41c2f7119e11043e3827b05b1496e73d8868a4571bec1278a031396230c56a822d0b821f1475c880b14c20bc41d4823b04d940065418a731d6a30bc3038a031316272c39b92af021a178c31986471102418492d86e28ac721842b18ab9154e4004303922b155e1cdc2f295790182554c54e8a831406272ca4180b70192031405a881320e6293450f862b0d8610741a483a3075e19a43328a612b4242748835579826e03446f3841d1499554e541837726d60e6c20e8349143e0354b5d5483955e2a9c30385e3153a520c1dd8a031316272c71785e5018255e41f2882f2d76055495b9553255e4084ba2555387ca0eec40b8a0313162934665911316de0a8c8db843d09464b3caa95579954e181c2f280c10bc6280c4c589cb2af2293420e9113105e5aec0f1878102aa2b9c5b786c9087a389c8265579a55e54e49e1c30f209a178a915c56315722a9c430900107762a0c501898b1396469c3d28b3b1242581454e83e5235a1c84526936b0c0e157c58885850bc62bf42f2877708363b6c06887bf0ea2078c9e1833305fa0c3cba24563954e218480083bb1506280c4c589cb2e922abc0558a9d149a181c57e85e501a2178cabc832707f239ec40986d32e8a21bc2b1922aaaf32a9c3038a8301564dac2f184df149a17940688afd153a469c501898b13965d34390872b0e862ad454895792cde13fc3c090cf2e955d365538607150602ac9b585e309be29342f280d115fa2a748d383bb1406262c4e5974d235a433c2af974f2e8a1b4c80e574f8eb60bf4b19878918d2487cb378a90ae9b2a748d38a83154e280c4c589cb105e5aec3c087b12e9705543ad83dd28a20f8421e829304ee127424f81c505ee0bf40cd91a31f395d263ad8a830dae5d24526841d279a20bc418858900ee0afc15a8212ae931b143c187371406262c4e5838f18522b9c6fe81eb03e61b143c183bb06160c4419483252e925d1c77384e90ac61f1c43896550ee15d2636287830776068424f84a5029a10f417b812102e20f8c233827711e63e743b685990115400650189cb0c66469c5579483105a20c455c878107ca10743628a4d26d62b9c8008c28ae8f1b14444888511a621b4269897d0ee21f1c13e50018c961784800810ca907520c416574590e62214457886d09a6365a033c1f10e8a0e4c03385b905464184aa2406791122214474887b00ce1032ba1ce15103e2aeaba0c0ef1f994e2e121938b06dd5cfe0a18147020927565158a4113aa299ab9ec2bd02ba01dab9dd0170f2a4a2440d5739a79a5aeab9bc63f1531) (ReplayFast.packedGroup 6 0x2f2239dc7110e7627fc1a6915d87ca109ca8489e28e77014c03e805500f6014403c956b069a0f946dd47118e7627fc38891930e8a028c0548d6d22ba4d9c280852b0a2a279a9b3d3670e2d45768ae91d98c16279a8aec60315d214545c692fd22ba48943004f91814e02a47c84d6d93de181ca864bc9814e02a43a28bc903c635b4378519393ae014c02a807900f601f402891d92ad207c48c951d9a3b21c4405380a90de21e043a2880ea6cf1efc7f64fb7814e028c1c98fb6a3b3275c0f1919387262f263a28ee28e771cec4f987110f4a1bbc5e495911a7e107464a85851a9219740af8c3c9a7f541c3d286ef29da5cc49764bc9849e1c4439d94f713e51cee39d86d7049e029c0548d3f13c62f248c9880f1fda57c43c09367105d464e1ce83870726273c4ed89d72e1a109c6f34bc99a7e278c36b824f10b62f241bb839d070e0e4c4e789db13ae5c342138ae528ea0d1c5a8865d20a315ec3be4bc98e761c4405380a3179134fe39d8711014e028c1cc8bc99fda096c3df8bc88e2341448ec83772326093c1cc839d070e0e4c4f189cf13b6275c2139009068e34fc5a88e0326721c447e9550d93de3b2431c89eaa0a327fc029805500f201ec03e805123264144ab4548d89e214b2828c79520a2206a9b6c0f124494766029805500f201ec03e8051232655a4390824f2be23b8c0f191d9069a0f9405380a92a12278c2138f9113fd476606087211dc6078c05380a304b608548c9824f2be2014c02a807900f601f4028956926da0cfc8ec948d0e424f9605380a9101d476684580950c1635040f089e723b2181c97e89eea6db1c8477181e3014e028c12d82152326093caf8805300aa01e403d807d00a255a41a393e52a1a422c574860b0c0e279c4f792fd26da0252a86c0c10e42028c05280a9020a273c1d68d2313c54f9606087810dc24f943ca89ff18ca17aa9f2d08b15d2182c30389e713de145497e90770e3d4d9e05283e5084e23dc4f151938e96279c39091930c164d9a8c9c39d2326273a9b3c0a7014602a4771852d03c6137c6b686f6a327464c1bb8399070e278c4ed8d3f1c064ce638f922506e1464e3a589e70e42140430580a3015214aa7f4cfd506013cae40e8b2107ee0fd4915935a9b8b181c5534c1b860a01da5d6ccc31569045608a81190c3e013a14fcf2b053e0084848879507e6207c2b990e51b76306c186916d27de222445488cb117e4ce45d68335072607dc00681c926cd2eb68b69091061a0324409812b02e22eb214fc3f3164e207c848857321ca306c1868339003e05244398889115e234c0648813175a2a7422b8459053e58fa5d6d3e5175a464c14f4b2798360fcc40b830d2466424440f85732a1a2d3c59383351b8a0aa44398889115e234c0dd8dbb267202d47f4862702553fa604284431fd24f9299cc3f3061a0f4499c82cf1fd154361f9881f102e0e3c0dd54478cf62164ae7950ca78721643f1925aa46748cca2393c32a1b21646219085002d4f0e1f993c32e6e207aa23d23310b200a29e1c3f31b75496e80684772b6548ce1f9920aa4470aa491186daa3fb569cb815193810a04aa838c7c91019306e60d90518c7e27aa7e5c9f30b5e27da36dc6db1f95401e03a80710cc13bce6cb85e89d6f181c57e85e30d624132743c60f143d3a0e5308387146d38561938fa099f717043328696987b461404a475f8bca1d6c37d85630356109c55380c1019a03143af8aaf2a5a4a1451b8cf30e8a280c4c589cb1db659bc0f18a9d152233ec64c85ed043a0864334866505f63bca3afc0c5019a0e240d58491154e280c4c589cb0e6e1d7c40886c920c23bf42f19073209a21dc46188ed127613c461e8dab05f652d4023835f06b64a0c07b846308a6170434f4c3d900e203c6e785c10fc1136e26d8aa6939b08ec919475f8ebe1b5ca6b85e28ebf03f41288aa70f322934501898b1396136c57e86b12786204a07ec56304a21e643c081ab084e20bc41a863301fa1d7c4e685e329ce280c4c589cb075a12b450f900b15c603340628a73245641324e6c781084e31c441a40fd8f02109c41a863301fa1d7e584951081fb1e0421388350c661e6439b8aa71316272c530875f0d2e1a6440189cd033e0e240cc80fd146e0eaca7340fd843a096c12b80fd20e127368c98a1e91f305042f2475f8e6e1b5c331875f143e09d430e86010a02145462f475f8f02109c41a86330f32280c4c589cb0bc6179406680c5209a13a60e2809484a31cdc5538ae70dc6078c12884e90ebe29340d58563084e23e4b598a1e91f30eb41a3475f9406272ca4585e489d318ec54e42518e6e2b9c0f186e3035612445538a031316272c3af80610abe15bc27485691d06576c34f880f194205b416589b11122022c46e830120d2079c1ce8251149a21b49518a61062e037c1af475f8e6e1b8c5738a0313961d7c61e810c8ebf158c52681ab084e2b9c0f1875f03de273451b475f8e6e1b8c2758a4d084e2b9c0f18a0313162214409898b139627d41a3839f14c1158e55d88f90ac62abc55d875f0f3a1e6c3c08aa71406262c4e58e150c0e3a1c80390510e962ad454e9743210219a42f18147110a2bd447e95011d6d4146553860701631e0405850078e421cac3a28ab5146e3b2e28a8ace9d0f2a9c3af8e1503562aec2b186070f3a1e6c3c08a031316)) (q (ReplayFast.packedGroup 6 0x14c03e805100aa06344e9823b132208543de89e30e76275c1a589690e2227fc483872b17122bc423349699ada06344e9894f87522f8a483c9ef0c0e1ef44f1873b13ae0d2c0c689d3014e028c05284a3087a434c48348f581ba57d23dec7bd11ea06344e990d31ad923d6029805500f201ec03e8051087a11d450188f51696264247ac4751406456c21e818d13a6029c054823b11ea3fb44078df30f7e1e046e189fa8f7b1ef45ba8a02920f55844e747bd8f7a27bc0c689d30e76275c42c8d670d0255d466989df053e27fa3dec9070f7a273a483c73b13ae0d2c05180a50c2a558239dc18d13a60e8439d8969031a274c1a580a3014a273c71f8969120e3b244f34907939e25a41a580a300fa01ec03c8055014a0144029851b129e26443928105020602cc483494f831a274c1d0823b1ac61d3c5fe490780f201ec029807d00a201540c689d301ba485c4c8831f06a2263c4a780e9169a228c453821511763bf44838b990a12004426881f50dcd3b8e7af8d409d93028c05484f12a8538fe4f99151298d25a64b48d6d8c1e273a4b4c18d13a620261d08be286970d2c4f1838513b60e6c40489ce895f3b2431a89ea869706344e9896913fe12bc42b8a0306962dd44ed837f1f0a275a5bac8f517112b46104821a86970d2ca0e4969869635b2257c377095e275c2138b75178912be4b4834b13de06344e9839506fe273c4ed8ee31c7e180c30889e701de434c2578ad092d30ddc03e807b00f2015402880531f6e276c1bf838913ae273c21384cf0366379cab58347031a274c03e807b00f20154028805303c608244b44fb786960ddc40489cf072a275c21384c7245a133a5c4cb891fd93e461bb8be29dc7198c6698a030cce27aa3dec18d2b82274a1a5c34b13b60dfc1c4838513ae273c3de89e29a4b2e0435e47bd831a274c13a87bd1406279c3a180a7015234944f989a913fe203c3c2944713f5349605380a91f22203c4ff878300de27ea3dec18d13a609d44f3874300fa01ec03c805500a2014c69287c30f9227ec4fb806f0f7a27fcb2b8f912ad134960c689d304ea279c3a18fec86970d2c05380a91012273c1cd89e31a4a23d44064d25831a274c3df8d25140623d45c44d2590b211d46b38ce097131efc0c689d3014602a43e489f704761c7c5ca85010e9e14ac4f348f5831a274c39b872b1f9520261bb873b831a2f8c4e9446793f624cc501437b8ea242321a5c377031a274c1a589e307360e144e78be313b50d2e8ec818d13a60d2c4ed837f0712275c13a89ce869706344e9860f139e01247de418d831a01e403d805300fa014402a834b13221ccc3e48fec8437109c950418d940601e403d805300fa014402a834b13221ccc05380a906f627fc10d89d71f6e0a7c39d82150442277c4fd89db08fe203440783750f7e1e043bc877719ee0a342d5818c84370dec4ff89eb14060c7c10d89e308ce27bc31c86071d91119e127885908ce0e1c1ce89db18f2273a233c07900f6014c03e805100aa0d2c4c88733014e028c39d89fb2e662e2210dc37b13fe01e403d805300fa014402a834b13221ccc05380a3014a02a41cc8ee31a46096ca8484a30f2a086c11083ed03f2119c46f88b886f7280c03c807b00a601f402880550696264439980a906f6215440489e3073254241f28d25105d2026029805500f201ec03e8051140620241bd8855069626444ac842700de352432b882f2ad60afc15a92a30426276c85e89de9013275c1c9837b102e01e403d805300fa014402a834b13221ccc47a8ee313c607c44d489f286f7280c03c807b00a601f402880550696264439980a7015227bc40489e310ae3f1c4eb880d06f61efc89689da9f8f256430386331d91202640b807900f6014c03e805100aa0d2c4c88733014e028c1cc88f504b620244eb839900f201ec029807d00a201541a589910e663b8c0f189ef0732028c052950907ca0d341a380c107464ffc4e748f5873201e403d805300fa014402a834b13221ccc05380a501523b8c0f8880d1a460deca8484a30f820f9c3d1846711ea24e25e4c6670da92e2612d88098442276a306c0cf0c1a2fa21bdc07900f6014c03e805100aa0d2c4c880a701460dec5c4471187fa54221a5c05300fa015403d805100f21c44ab5834b03c620244b4c86b2ad1202640489e70e920d2c0f18ee307261c044eb48098a2a0d2c3a594d50e391cee05380a90e8a442a1a5c34b13ae0e4c05380a301521cec3908fc70e96279c12d8215179214ac7fb850109be1bdc3c0896910112f261a589d707261cec3908fc70e96476239dc3930e8a2f247e3434b8e7627fc1a59193018242044f5510b8f0a203a39dd10b069603048c9805300fa015403d805100f21c44ab580a70146029439d95690e7e1b1412d8105139e45741a383ad0746278c4ed8d812849442e1bb8399068e109c4f1473b8182028c0528105139e03545b286f70de2137c390874b1fed0d2e1a589cf073a1cea1a5c34b13c60e64885950886970eb41a55193a3260e1c1cc839d13b6278c4e7860713de182c8fa89e6a327014c03e805500f6014403c87112ad6029c051873b0c16279c8c989ff29ee55a439f86c504b62ba410a80a7014a32244ed881306260d544ef84a32022278aa7bcae90e964d9e06a959109fd464e30589e70e2227ac31f964f0e96) (ReplayFast.packedGroup 6 0xd447d44c1806201fc4e58033134635bc4d38259133613045a48906898309644cd807f139600cc0188d6f06fe269c5a4899e84b31d1412c425b97a61c7212cc007137e09641c3839d0726268c4cb91d7133d09661278033005e096c4d18259133e1b844cb84c11b7a269c03f896113951b8601780310c1e3f1212cc25b134600bc019825903c61b844d5839f0436271c4d98809989a189a370c02f00663232260cc8d1355096e017803304b2096c178807f1396001c4df80311ade3dfc1b089a7133e10f422589ab08221b843038ae9136e0eb426046e183c6269c4d58411005e00c41a69011018204044cb407f806600bc01889e31336279c4cf89c300fe268c1c386e1135e182c3a4825903c6178c2f2835f09be13c406083131376269c37b911313d51b864f1899b00fe268c37089b70e8a0e1c019802f006232341b089ab087a4032370c007137e145403f89e7133e270c4f186070dc226ec3a58f87040633cc37a46e18c0e278c4cd807f13460e1c4f3899f138600cc01780310e7e09640f185e30bca0d7c37080c10626269c889881b138d01fe01989e3133600bc4f3899f00fe001c4df8809135e27cc4db860713de26ec39f825903c6270c4d985e5018235f464689c7218e26aa4f7c5151ea21d2c3f692212b1520264f1899b13ce267c03f89ef101226da03fc07f073211d44d549f38cf65ad48f3809501e248724f7c9e7133e270c4f1899b006600bc305874904b2078c2f185e509be13c406089bb0dee5a5c4f5c34d0f02347c4e349e793c6266c00389bf063e0e4c424894290131d0c40449e3800e26fc4e789af0c1600bc01a809524e226ecade8f0493bf0e547e249d38e9e2b3a4e7c74f1d95270e4d98007137e18cc31a863f136e271c33d885521ea20b4b258b91285a005c2c181810d79251e42c8c7891f71cf4782485f909a212c95893c486c744dc5b3400791f6272c3958007006600c401a8cbb0e1a1c3c4e188110f7e34bc42689a3087a0d8a404c51b0c223902004c67d2a3d001e004800710b2217a03fc39d070e273a003c0510e5600242488007006600c44a38035136e23eca06870f1976272c40887bf1386215c4d989c70c7235d440f87810f361ddc2a3862f0c5204f4331917724060efc76a40098e5626ac03f89a3070a002203fc9ab006600bc4e9807f13361ccc646407f80fe271c40489b710aa217e47d89ca9013001c4cf885f137620244cb94c70182274c01780310c2a04024e9c9ab06ee0e6c1cc899717c6266a42fc033006a350a03fc9ab00fe0ddc1cd8399070a265c4cd8be3134501fe4d58033006a01fc4d1885f0e5626cc31f881f07da503438789a70d961efc67b8b0313861a0c86f485f902e217a041c3a117c6350203fc72b0011002e225919e801300cc01890552819001e39588fb139626cc019802f006a001c4d5838f1a8626eca06870f0d961efc4e18095220a271c42a8d6b136e077464686072a0e266c3a88e40800f014447d89cb1366215c4e38859136e18e4041800b001201fc0038947164e35d427d8dad1baa1e6c79d88732ab5273e4cb8c351345241e4a1899e802b082400a86f891f700cc01a872b27251ef63a585150e3a535437a478b89a623ec47084f50f16155a233c61b1c2d0636538862714cd02a62419714814f1c843778abc81470a3c04a407d8132026cb6b818680f71e0465340798f2a2a7a02ac6511c590076028801d160e011a029c051003a00bc57b4051814606344e9805300aa01e403d807d00a21ef4ab480a70e4a00ec4fb40a780a6015403c807b00fa01443de9569014e02a440787810f0627ec23389cf13ed119e029805500f201ec03e80510f7a55a448387bf0146119c37d89e28f7b028c233807d00f601e402a805100a61ef44e789910e56277c4fd8fed0f7e278ea3c877893bf01e403d805300fa014402a89cf13221cac61880a2939f06344e9803b01451ef605380a90f021ef44fb89cf0e86279c40589db8f7e3d424e7c78127c91ef63c080a701521ef2388c72b161512be04a81db0de10d2e37c80a583fe0252051c0a50e22279c0c689d3014602a43058ec913e648e428087430a55029603c807b00a601f4028805513221c444f38731069612bc4f780a7014a3fb44e787bf0f82280c4fd867b288e214c68189e2895f1c444f38611095d1c4638889f7031a2ce44e949d790aa2454b3749078e6e3fb247ac0dd2d691c4647a89e3069606344e980a701521cac4f5890713fe203c38887810f2a2d344eb49078e56119c4ed80a70152241c21f844b13be280c42a880d0f7e5aa24f5c72b13c6119c4ed80a70152241c21e844b140620343df88530cc64d7247ac0a7014a02a447a89df0e5620343df87c9140627ac237884d10a6215c42c866313fe27bc31c869a91eb23d44ff818d13a6029c054872b053e275c40787810f2a2d365b689f291eb23d45a68b7516a523d642b88f514052dd658880a701521cac4078fed0f021efc3e0877713f52d3605380a9169a280c42b882f0f021ef25a6c46713b61154189834b15c22e0c381881291eb029c05488f4939f029c054873120e1263e9a9882e92d31044a5249078696509247ac7c90e5620323dec72b101d1cee1d88fee88cf0d2c05380a50f7a278c4b484a3087a119c0c689d3014602941b68375075223d2233c07900f6))) (q (q (ReplayFast.packedGroup 6 0x10440048859037209d4aa6899b04b25c5c2db82ef077e20f48278b4b2e762aa21dfd17912850bbe20883ad107e10f437695e107b50966331867d0cf21b5441f8017051a303a087c10700fe1874483803104ea03d41779103021e0efc01a800910b2266cabf85811b5e3942004c07f0372187413a83ad04b200221dfc61d0d461aac004410f920e041c03f81b9165a043c177910304ea0eb421183bf0cc65c5c80386ec8847043c40f818d1b323a4c94442ef820e01fc0dc861d120e09d42e98b2d021e0bbc35c8663077e207c9a58d98877f4d2c51b8a9d14e62ad46cc862b06260efc98942ef8062241c083807f0372174c596810f0c3a09d407a86330b0a207c1f280350eaa54fc2c0410f94e22acc7498aba820f241c01882750a360bbc08383e52206104421284230abe043c36b84f70f7a001c89b881f1536261c5528a71156648043038313249e204c2f184c30d9e02cc71d410f87ca03d40c68313021e145418983e5226e207c5528aad0c0e269c915907309663b3421887e304a62be22d2d4d31559130e40f835f146a0884559410fa26e4d5440f8da5155904260d680ed0231041e47d807305de241c0188275075a03d404a83470692080c0ee810f021206b408381310a02145428883e1002e160423b885309861facb07410983b6077403a80730b4a042423c80ed2192210e099819082131874421875526aa04241b988d30989042630e8511026a042460348438a2a1c7c90286008b4b2174b85410f812a076c0ee80f5021e210c2d2818f10ba13222d2c1c502620f842d24843a26e1a0c342970b10862fccb7385f9a5ee4aaa087c5f9012a071430e80f5035a043c0988c0707c2169434193c508ee1d545f991ce8b4b1a1c2d585b327461dfc2d248fb875a02541a3820124f1234e85c88528ddb47dc03b45a5a2f244cc2598e0c8b030144003917918be130c1898ae119aa115425990ef0b3e003471a44c394da29ac6c78a2489670144003831315c2335422a8e51210e43bc2cf8e35011602e446988131abe0f5c14e8f16820f1874300810706910bbe2c084270c3a09d41d68bc5068e043c08382ef013a144409a8bc71c4216942d9853d0dda26ba177c581075a2f140838427068e06b40d9827511f618744838687002e1804b5d85010a2a12cc2619709012a080c0ee917922720bbc3df8ff48b0326cc2c049bb813a4becb5849b384ea0eb45b8882513461e0447d8427178a0d1c06a82bf16ca49e48d985870b0626cc4df851513761c7a4dfc1e322f234b44e185010dca317c56b86d48b0309d447d8427120e0eb441a8bc5068e035432e80750b0216142bd89b3137e4e544e38a2d15422a8c77c92a6938f078c13a80a7272a270c28080950406317c36a86671e31270e30e853b0e021d524dfc42704ea0eb43de851523662d4438f877d137742e44dbd595098926ce30e809d0a222f1c29d853d021204d42d98701135f1c7c3aa48fb884e0eb447d49ab835a04c216dc2db18c5269e409881f2bb1268e213900928e9267e003893d1aa64a324cdca9d1576265e88f8aae92d30f3c1eb813d1e6d250e21e88391d121312483c90714be250c40f83e5197e00d452c4943920e5b1452f4907875a29545e280c1240201fc52b48fb90ae5aec41781b3057500c61d68031070e241c52f8bc5018223ec52b860718e62952483c031070e23ec52b89070c0e0eb452a908101820d22483c031070e109c52f88fb07ca4ec440f48fb80620e1c52a8031070e01fc52f863f102a00c41c3807f14be307401a4815997e29622c4c0510c92178c83e8f811036207c2b882ab2abd0aee26782bb2a5109668039528806309d401886030c0e28b40dc825900fe28d41d68fdd0b121ae42e99103102a54cc5174815946a57bc40d46a5a5fa5ad491296e68b1309d451580310c0e28b403f8a350e2a09d401886030c0e28b40dc8259098228dc331867d0cf2005c5bb83ad098a0b6c5bb8a2307b63354512400983720eb435d80092d8e19e42e98017220654da260c8590cf61aea12cc03104ea181c516807f03720eb412c8a37165a216480385d3220654a212cc2750062181c516807f146a0eb45158715200e06e412c881509824f7c13a807f146a0eb40dc8589107a10f426282f1060e0b8416d92151ae228ca2c4c27500fe1efc3e487c3146228cc7a892fd2d6a536c8fd92788983288c57087bf0f9228c428a91dd0e3d096651a86a51456401c38a9528820319e433e801680ff06e413a83ad10b62dc2018c275075a00c404a807f146a2f141a390090182080403b827504b204042c18589145a216cb63407f80fe09d42608a2e8dc314547c344c19fba32fa12cca2b020242042f28a2d146a18ccb5f410198e628aa03fc031006b0eb4019c701068d00c613a84271fc100be3a18c6a801710f45e19504800f001c4df802f006209644cd88fb132e183c26089ab0736040437080c1133e002c4d194c7137600d44e789ae801701fc4e584c1135600cc018800a8983241c26089ba920f23ec4cb860f04b2266c03f89cb000e26fc019802f006200d44d7924513460e246b789430202269c4cf80c112d1130612c899b000e26fc2d784c091f709644cd807f1396001c4df8033006223ec5f089ab0016268a47dc007137e09644cd89cf135e00d44dd83b11302130201ac60b005e) (ReplayFast.packedGroup 6 0x1ca114bbd800e01445de4c0b80a2001c9604913800e01444894c0780a2414a5fec0512c0d2f8600392128647001c0288322804f001c028802697bb01448d84bdb800e0144a934199800e06623b1c0510ec52e6602880071e451ca600380510e512e26003805126092dd6003805119a12db6003805122492d3600380511f7100de0288007006d2c9e0288007220d2c3e003805120992c2e02896848bb301442ec4b0780a24d6a57fc0072c110e06028800707012bde02880072a712bd602893ee95e7001c028960a95db001c02895188e4701443914ad9800e0144aa34ad780a2416256ac0071c75280e0288af293ff0144aa249fb80a2001ca9d49f7800e014478f49f5800e2bfa4f5c051000e522a441c00700a2220a491c0511245279e02880072901278e02890d493c3001c028949c93a7001c028942884ab014400382549397001c0289120938f0144003941488a7014400384529387001c0288e42937f01440038f609377001c83047d9800e01443ec49b7800e0144753413f80a204fa4d9c051000e3eea4d8c0511fbd26be0289176934f0144665499b800e27d24a1c05113c1241e02890e691f7001c80a406d800e0144036410d800e014408640fb80a2001c07d4539800e14e2035c051000e01aa478c051000e40c225cc0510971234e0288fb29123001c0288fe2911b014480d4889800e0144738488780a23a6a442c0071df9220602880071e4921d602880071cad21ce00380511da521c602880071dad21be00380511e9121b602880071c9121a600380511e51219600389b09087001c0288f008ebf001c7c6471b800e3d1237ac00700a238d2376c00710e1004e00380128d67001c43746ab800e21a233ec00710d917e60038aec8b03001c0288ad48987001c0288890897f0144003888c897b001c0288874896f001c02888868117001c028808a894f0144439442380a22222031c05100c50f7e0288884877f014457a434180a2220219fc00710c90cf6003805111e10c760288ad8860f104486442efa026206a12cc007063909463058a8883c32c7c52841578c3e574a087d349156902b655a8aaf0d86094203fc2032d8100d601a86630a2a002433d93c50d0a41fc3f791cb0e364ebc89b807f2b5a1de42a38781103618a454d407fa57644dc056881b14be2ab455b83151bf900d6004807f006a14546c58431164a2fdc3a784ad2382499201ac07f006a1454004810f0e963d440ab818d875642320abc7ef0e961c745e38bd30dea13dc9728ce301ae2564aa8410f80fe00d40048095038a5b7405680fd884e215cb9c40ad80a2001c97191372cfe4aec40d8a5f153628d489d8aad253a576455b8a1d161e02b490081ef12ca1e340669744815b297c5568b1f156d01fe28a89d300fd02463a7809080ff0024574809500fe1d2c10186f509be13dc62d92e480ff00245748035012a01fc28a849101fa2d440ed871f0f7e043c08380ad07b60f848e3815502ad041e8459076815b597c0b180ac81fb002470d8035012a01fc2488d4101fa0304a74833f01ae4c340838157adfa302a083cae9256e055c0838ddd097e12b4895908b042a17947a68c2714d248045334107a26e179207ec491218a431c972834d26f6302c087912b0f7e17342ac8de2815b03f43628ab880ff02b404c809b006a002428a80950be201fc3df87f7020e1c743a5810f031a0a3c864418d82ae058e41d81632d062b84534415789b6055a0b1c83b132a5a0c5708a6682af2ba4530875f143d043e1f2842724164504b3f4107812a47040838411084a129c25b8842820f02540ef81db23820d348c390c929d201cc0ab815f2dfe06443c084ad106244dc9db8562815b00d428a8009012a5b7402581070e9602b2083c009006a026c28a807f012a5b7470d86012016062c571817f01ba026495687130fee041c09c82db0eea043c1a69187099601cc0af942110b9043e1f28427031a5d0c9058e5114bd041e0f08201056e041c213833d10ba1332083c4c509960d0442e810700e6058c41296fe820f01dca3a8ae520a101fe04a96dd0a2a124438f8f5103b6077ca4a8c0b084e431c6b49186806b002428a8619139e5ad470d804b012a037480580f3013642140c5817f15c600d438f8f51042a076c0ef949500fe1aec35f930d0ba6440c8c3407f90b601fc4cd92bb0d724de42db810710724df41b0915514bd00d600480f302fe012c3df803510b601fc35c85b7020e1d2c10186f10f0220143a29726820f266c9a68fe7107a3cc4995407f8d66150c29e874b17d900d60bf809901361aec35f85d322061fdc5ed806f200e42e2004c10700124bf4018867b10b25ad4902884a8063041c30e800925fa01fc4838031006a0f9488184110ba6043cb5a84bd01ba18cc2c287bd1336207c7288a70821f14540874035820e002403f851525fa00d4087c6792396005c4cd8663012a2f7470840358a2a4bf41d681b904ea5ad401a8095068e4024100813116a246cc1f0871f137642e491289b680130eb4083807f0372187413a810f0822002442c82590c66401c01a87551336536c2fc93cb060e131421e846d107a005c3df8df5086a1dda12cc10700fe0eb40878411001221640dc861d04ea0bbc2e990f10d72198c33c801708d609642628a9d1576366416d83de85df041c03f83ad021e)) (q (ReplayFast.packedGroup 6 0x14a277ac795152a1e043a6903714821d0c54292451dca29520fdc65312e619443ce83df117a1e5469d81fb1ada40740fb4e6d8ffa2fa46654cfd952a28ac30585dd150a1d4481b8a412c920cd25f4c49d02d612922e1c6530ca225cc4098d6d10390c962e183de803b183c06785e709be0e542f286530ca244bc18f897321ca0efc459832519460df4050833b1dea2044b628a771032138c27584d109a62a1454a8be9003a426a5f4c817049e1d145f492890e9639b428a8c7497d3205c89b87091c121f24b9b97331b310c9630780cf0bca194c4b9865121ca0f7c45e85e709be205c89b81e317d2004427184eb09a23b7426a81f7150a2a54192830b1a761d146dd881d2d8a29dcb9b87812e661be454e874b19fa4a225f4c0cf0c1e17943298651072a43941ef88fd117a0efc459834117d20cd480181cb0bf12fa630780cf072a17943298651225e179c1fe8325102641d40e68be909e93bd61ca80cf194633fc19d830f0bf2100c1a04be983ee2fa477a91449f1b08848cf4d3b8732192440b91370e8a0bfc59b8cc725423e3424e8e63094634ec40c83ed077e5b146438d231166246c3df85930b96499470c8d990c7e299c33d8cf69f1b0e6417f92a10e8a331c59b8649102e44dc3198f8d1f2640d46438341077e16dc40c88b3123612940c9816b034e4ab441d8d990c7e4a8c2df8a850cf6186435c52a3a54612fa956c91b0a721644951c2d31d62172a950c40126fd3e3621e87450732331c17f8b372542113c6cc87bf102e3e3489b4cc78f36331a950c2d7087a4a3425f8fab06814a3640b91370f961f3c3e292891b325cdc33d8d8a9a7719241cc874505fe127440c8c871a46164c2b583fd094642bc731863f12e63f941df83df0c1622cc44e9265032e598418b899b01a634ea932c2ff0e8a069c92e82d51d6149763fd8593103a12fc1ff8340a4a7069c25244c18c3606e426052398f3a146440e4eb1873a3ac2916c1b90746104423496caa447484c52a521d853e26cc52052139426299c1c484550626438c668520b870a112c82b8bc0a4131fac9e251fd861640128fdc08b11b947de8d68edf261e541a6f7c3b11bdd47ae392916b0baa2c82016c64d0059479e80c8ff9097d477652480cf1435476633e8910a38f0bf4b7551b181660d728d1c0170cf25aaa8c9d40114910926124824b2dee0bac6c351818046007c2f451778aae365a219c43309e9457692e93c4a2a31f8c6c596e3012945064e18258a27702d409d8128a26722ac2c04b47968e33e427b9102a2633f5c6684f3387ee21b213cc8130ed61db418c85530a9a09e46fa45df9e66177c394512da032449649e8580a2432a9489b8d32a20f441c0d35111910a1602885c9bb0dcd441e25b88b6a1fb172c031891ea1cf12c4a4a50df8fc61c6438b851321ab5254862c2e32c8142e60ed8246a16b11fc6c34f159e2a1322846c8cd0b0141de0a982d0a0e317e445c5061819203446fa4791897e1e4282cc6ed2411415668987fb182541468288e90a0a7521c7f44c379426299c1ca8c36a0a31f24b9149cd874a2732826caa1166a2a8a818c29f14d1406e6618aa082fb05f40c2811ca02b1e0c8c05013953a112c1cc868905fe128c0b68bcb0fa21f3c12a4ff78f923a8a7fac61b01de30d41d18c890c0248ec1a3856104063f2a7f7c65110363fb62b885e29fc75c5454c4fe189e2182c30d8c5b023d3f7e0278fbc9fbb2a4c39f8973106220bc3bd8d490f022a6415f82b5190e348c615878d0f8a084c3df85cb14ce5a7c48d8bfd139229527e5c349068e2d441f0807d02a204c27e3c7cf0b013f160218fbb90f6130a7dcc401077d3ede3df90b49f670efc29c4d0d937a34327cecd1123fa33027c6c67b10a53d860af97069bcf3d3cb338de69ebb130c462822a9e93303c1a04f4596a65af2219c06311fd0dae0bf843302b210ec098939f06d64ed279dc90d06813cae21189370f453ca63c18a7a95e706840cd8af29e4b0b1c5014f2383fa443278fc7e50efd3c5e21390929e0b1efcae34f01acea4a8a410c48510413bf610a902e9daf53b437b4ed5897e3d72769c74d05e53b3617f8a2098d31d0c3048eb718d13b2e25182a3134d3b264fb84a317c2129275bc19b13ed3a9e7358a2e9d4b290489c8a66800b1cac00287c9194220ea002cc830e563a945a58179097a245c2c087c91c12561440e881b02960a742b28623077e00142aa4ea58f92201c1638c529d371f247ea88069cef1efcae3931e976b02741d2915b176939c60f6840313092eb65d68aae84c729241bf8a5c8233046408b82630765395e5579287156939263e695409c8742b487a87eb0fd25bea720c3a3007244c23c8c7930f220d0271fc203202138ee0d0819b29f60d0271ac67d098538ce35988ae9c232c0419f4e0da4a620b2585c62b0c5233545854df58bf20d026e1c4f116461b8c1548b069b5f12fc1a046ff8dfe39dc3734d8f85e21054263405180a23caa6b6c0512445001e00380511d6d35ae0288e329ad3014400397469a3f001c028974480cf014400380669a07001c02891ea99e70144003940299c701448884cd1800e014487e4c45800e01446224951800e01444a84ccb800e0144a804c79800e0144a4f4c73800e01449834c6380a2001c7ce4c5f80a2001c8d14c3180a2001c7524c0f80a2) (q (ReplayFast.packedGroup 6 0x3c64762809115093e46887803316ea284c7c88a2b0e7e1e5440e91c51d8a47d45424f919f22284a887ca771e630e6c9c98a129a3700cc5ba83771e62346c54a8b4914ee0e141cd8a551f372f8c5094d1b96ea00cc79883bb063e25cc68d8a1307360e2453b8a5500562a5c361872528121e5465f87f3103a194c15389e29a372dd40198f311f36295468d8a8521bb1cf4841c79526ba3b127cdcb7500663e44798ca2b073a0e641c38a1314ee48b452a403380662a546b8c8172d5d00ce549906716ea0ddc0194d1b870a0e2453b8275142534260a1869e99fb1b0c5d28c0a96eb2dd45204b9d8cc61a0454e883b107e10f43e4918d152d2dd61ca8a1306fe29541c78a7706ee36740f4c29f14cd04fe1c289730e6e1e5409f8b75044e0c546618b211b0a07a41ad844919962e7467e8d08973b100424983bf0ad2203a5bac13f202e2e7249fc4490b0104fe39b879512e604fc5338a97127e201c68d8f31197e15ac5ba4d1b870a124440b91a9062a3ae4841843d09262a746308a990fc6346c6c5493f8e6e0e143ca893f0b26203c6b88eb9087a124c9468d089ae324fc3e78b9c9a3735c4660828d198f1a044314b9d8e6e2a743ca88170dae32fc5ba855f282215ac36186c51c72201454c893f173a162c2ad4b7592e61cdc3ca8add103a0ffc1c28cbf02962dd484e83bf1186331c5908d1b045a0d6c24984491c0b201c92e880e9a371cdc3ca8d611a46164c49f4b758e6e1e544088cbf103a1b940a58d1a927f1cdc4b9813f070a0d4424887951aee10041ff8e05127e4a6cb498eb916ea204468d86e496eb0e141ad90ef16ea3cbe86e84c29d7346a418a835a9c0b1e54600911b1c0a1b143e3856f0682232c48690bf0ee2072413e493f997e1cdc1c28d7707fe10041fe8795127e204418a86e52822331e69d8b06927f1e5484e87e1164e24ec49f8449077e23241ad8cc7235208b268dc2a70f2a1cdc4b9881103960c5c58786e2928b42744a28b269a2b47d40044b1b982a2a4a4f0c14713c51a9e1ed83e308420b42348c2e705d6443c1ed907706e9125e83b83da8257215449996a92df2213c3f78680816b12441dd829f153602d421e96d5153a43d409543d5838e3d72095c30d07ce0eec24880b52daa2a7421f8a5513c21104221843d071e0cd4617897315260f5424b82ff05fa1a9c515866310a61efc09586910ebe253c61b4691900a25cc34f8f57029235b440943d595260c341f383bb092202d4b6a8a9d087e29544f0843d071e12941ea86630d221a3434988530f7e428a4f0c7451a3628aa353c49705fe0bf42dd8a2a87ab1a9c54980b5087e29541dd84912daa2a742208443185e0e3c18683e7066a0c7c4b984a502820f5451587650ebe20344f08849152d27863e589e087ab12940d18a1302821b5c4b9824f16362a5c75c82a90536201c1ea8d1519953ae63af880d101e39b445588bb28a51a9e54980b5087e29542208443071e0c341f38335185e12444b98a950d4e07cc2dd8141092e1d7c8af880e8b772a4c4b9812b1f364a22095ca930c2a253c50940b587ce0e3c24f830d066a0504729849d199230bc4b983cf192e07240b380b5058a234409588ad115e22f425384b703ee16ec75c4e2b80ba069a6ebc80d100e0aa42b683be9a371cac7be8a97163642cc5094d15816a3cba3eec6cf0cf91bf654b830b1c56375c54e830b210e52ac8b689731a2a089c37e85811dea2bf442146fd9a2a1bf44b98a9d1a360c2c843916d0fba2e1479e8a0310191bf618586fd102534564b98a9d0616421ca55916d1efe3454395820c9a2b12fc2c084b706823bd4453881b15fa15c468a80e49a370c2c84394ab22da0a7c3998e710442346c1068581119a3bd41408afd278e210a715ca9d0616421ca558a77152e45b44b98e2b14561ccc7388221041a12fc79e83409c572a7440b830b0c0e183c5098a930372182c5428603152e45b44b9824f076238ac44780dd01823dfc79e973b21ca0cdc1138324a7270ddc1cc838514562f8c52a537f8c16183c542800914254dee27586dd1336204a8e2c31f12e61e5439b935d150a471452a800914ee10049bd8d3b10354dee02a82a7084622fc58389ad039a204a8e2c3e503c647129aec79503c625cc3058cad103a13c48248c1307ca0a9c2f1935901820cc436486c714822c1c036834f1a76031453b83ad14254d6e1f68d3b103d4d4e533930f88de4032983c9a915354c162f3935901a525263a587e30122499c38b8483046a252297dcf851fcd4bde3be8779268a16b459552e5a4c23b1c5de499fa4c2267a935c08b24d509e6409831b04f14b063e38580a39f473c34052ad854a0efa950c63919314a263af869c8e37354c34b881b103e1c6c2b689ae9bbf2d4c0328ddea4cb22ac89d512f9042213a219d3f52ca1000600780010865426e114844706b53bd631f89730ca20efa67ec1fb103921e62249661093d07ee69d8a2b0ca619444b988170f0220643c2879d0f2a07ec43c9737077e0f7c54a9289118622f467e8e6d1dea290410490370dee1d4426f92ed2006295409f8a67203b449c04a500398b6531a77ac72b130a0ccc816830f2a0608ac385487983f6194c4b986510f3a0f7c45e83bf10f21e5454a87811a7628ac3a6903714823bd44c296c5159a491467e80a10676140454280430bc2) (ReplayFast.packedGroup 6 0x29041bf8393072a29545158a1303723cdc93d8b9c846f12d454c82111536115c5208237145626a48618a94846f084454d84a9046e43d454e4237846e1a24157423788ae2904533830d096a2a641088a9b10b612a44b98c1b0abe08dc9be86b5152a1ab46ed883b07ca0fbc1f8859110da44ca35ac211260d1ab654c8a950d8a1e0c61486a9866a27ac57344b5842201bc54d42af86ee0e941d891c48423084454e84b50952115c157459792e61e6c1a0892511be0efc34486331032165c04486731279165e22b8a41092216042c58b7d002e117c87893a90c36284a00ec01d142515964b9883b107a19441df8565123602247ea92d8896b115c520849112e62a643c2823726fa43946dd8c011be6320c20284b5059e19442b2c17906820efc25f88d70a72546c8f28fe8896b1db43b786d10aca165c79d8554846f12a454e8859109906c622b8a41092216dc0d88a9b046e2a7487284b515324df43c28dbb1802202c8f284051fd23bd446b46a39ba2160225ac45703622a6c11b8a9d09520abe4b9921d0a82299a11bc1b11536084622b8a4110b248ccb548a66836312a442d81b11352214403786a30d521ab41b490932cda57720d8c4571482084452a837f09521a2454e8b75036208dc20b910e846f216c2db93af099606dc35a807710661eb43d88a9926fa376c54a41b18b6e084411b885b060a35240d88e0d055d06c62db8211046e0c0c5a984b503612dd62db8211046e295442d84a903720ec460d84c90b0615dc20b8a670eee3a5454c423788ae216c25489d5082e26a415793be8423216c2db84a908ae29041088a2b2d362a744ea841713524ebc54a82af2186132c54c81b723e201da108cb7510b612a422b83a51836174c026821119c206c454e4211874a306c03a8303046e26a4108826a9837216c5a98d27098e06dc60d41b190b616dc25485cf0ba6160c2bb8017150a06c43a18777099a4df47444b7590b612a422b8a41074e06e408884c91a4e5b2420b85cf153a299c4b08303002e4904267c233012912a622b8a4109520ddc5ba837f07260e5454d8a551456284c42d847122b606e479b8b9d0b6e17442e78a8516a63d143a184cf0f023aa279bc85b0cb2352432b842920c52e760dc8b9d0d7912a692e84a9153a2a6c21e845714821a244b9921d14ce20f423487d114aa0c2c8778cd089533cdc92e8a9d087a12a4891513380e6195c4198ae51be62a62254c85b087a2d4c25486571a493cde92e8a9d087a115c520921322b62954185906d14ce448c1f283351abe43bc7eb8b7d1a3204ec8998f36a75f195c2c18832a0db11ac83651239be6216c891521390b6173c5a99212a4bb2164b1042af952a0bc47be880f101a1e043ca937d153620cc3bc82af1a91484e6f991238ef62a62778cef11539421665b8a9c985b10f42378b8314cd11b67e0809488af484c028831f0922421454e8457152e49746168a55276e299c9d893af087a11ac236883f002e4f1c0bb9122a78f1a248428a9d185a29549db93af087a374466853b7985a29549099085153a4ed6028897308aa0c4c5be90ef1f214ebe9d78a66a76325cc54c937d0f0a36ec6009215100a052c151856b13c54ebe2089085153a484c22b8a9724ba30b452a8dd10d125c5454c87851be6320c22e935d99420952616cc2d22bf2e5c5334c2da426421454e805108ae2a5c8af883d107e1efc9ae8c2d150a4ebc6b18c351456284c0208ae927c14ebe9139504a6bb421454e921308ae2a5c8af8fd7251b1a24668525da4ba3df28afc39f12e610f422c824316b23e442c5956288af484c8428a9d0d12405c5a58a9522be29541cf928d08ae299a946c411169244fc9169289a9d248d28afd085153a484c5a5872b0f9220ec0bc9017152a1a246e88e9322be299a842d353288e2a6494486cb152e32de42c8cb7210a4a3492d5289a5122b4c52a528d8fda005a944d213288e2a643c28859073e11d4b898dd8a4bb1d143a18a2b150a2d1e1d58b46a4272a6c037842710b62a644d48a952426086c92e8a9d12b22ca46a496df14aa20ac1d58a2b255200d454b525d953601bc54c89a9152a1e0c36287c31bb630a4ac9876d1be6320c5c2856909a6155416788e10a71484e54d89a90f77216c0378b291e2e0afc3dd51c5a21e29528afcb4904aa1d84515445788ae457a616c39f1a2a350404a8c2d03fa28aa8afcb4b0f921cac21e845910760db488dc255042a0832887ca6724260c4c8434c2d812a0e7c6a08fc12382078c0ee8a9506e20db491b873f2d4e17f48ad8a99267252646168a96a10714043868a9688e7181c2398a929a371854b9f95fe82ff0e7c8ad84c5037a05fc9fd405180a229541c48a1316ea0e1453b8009150a1d0c68d90831529346e0288a55070a29dc1c48a1316ea00241c38a2b0412346c54b90038e9a2c7268dcd1b00a229541c48a1316ea0e1453b8009150a3cf45338fad0e860e1c01989731d262a74a238a9918021f5c3c287c10ca62f8e501880680a300cc5ba8377221e11cc0288a9517c60e745158209068e0f946dd90031532137ca574be3a21e00cc1bb8a1322362f8c7ef511b96ea00cc8fa910e9f233f5c25f8af488e7182c3078a851a2a284a028d10f1a36299c5ba8f91073a28ac36b831f12e61cdc3ca8cbf0ca2194c7d68051152e48ac6b18b0708e6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9452a86fd0e262a5c09f8a9d2d263fda09fc6fd0e26020c352811514ee28ac52a8a9725522a641248fb3153604fc2c68a948dfb1a9452a811514ee020c515868914ce1bf49ad89c915360f947bd47138d4a295408a8a77010628ac3898a991c0a2a747d98a9b1a7630027d9c11514ee020c5158689083a3dee42a96971fba2a52702c11514ee4df45e547138d4a29540418a2b0362045453b8713153610747218a9d202602547bd828f1b061efc87347138d4a29540418a2b0362045453b8d3b027e2a5404a954f051e1c4cb5a8f5125164892389c11514ee3bd40418a2b0732085464682ff150a53c466c87130a463ed2352c11514ee020c51586a515364d6c69d8a6718022a644118c1d983a316a411c11514ee28ac69d8c0115324d6c5338ef5036225cc54b8823153a33dcb728345183a11fc81587751b060982411d1c70f923cf48d2883d10764a6c7d990348d4b045453b8083145606c43528a9d0dfa10747fa8823152a381454b87c92b061e0464a86591a92082c8c34e0590462a54352808314561bf40d88115083a3fd454e809518b63f04101937d1a0a1772411c08314561a9437e841d153a045453b8823152e316c54c937d2461316e04a8241051e422cb6b4823810628ac35286fd083a2a7408a8a770f9235843c0878318b62a64a4c96d68d4b045453b8083145606c449996970d4a2a6454a952f152d1bf6533811514ee0e6417f8689153a5b5489883d39c32128a041c6fd0412020c1e98a9710461bf4b4b8a9d022a2d8a37ec82307a62a5c54a8e0514ce405c3c0878315321bf452a8e9304462a7237ec11512661bf454e501787a62a5c54a86c3202e29544a795eb207b0e846a05017952a381453383d329a62a5a702c3d3152e1b0c411824f063e3bd408a8a77083a2b2c889821326d20d1c0608a5515820ebc6728a1329d2183c3d58b6f087a47ac62d8b211fb23ae4b06858098b71e043c18c9515320a1e1438d489597078c1028ae71a9240f2411c3d3152e045453b81b11536208c54a813f24d2405c52a8a67153a0e8467b942f1935208e08a8a77153608244118a850ea2572c8c48a671596570c26f84f714264bd43078c5a9047082408a8a771536014430588230f0207ec37b84df26ed208e3058ef5022a29dc54d83d3152e46247a98823210a3812411c11514ee2a6c77a805110460f4c54b8f530c163fbc1048973100e27dc40e83e526d20d1c1a68a55075e03043d58a129047194c2008822a10b299c3df87c115321e9c7784e059dea045453b8a9b00a2462453383d3152e39247f7820912e64bd488e80c107420ebc52a8a13234a1eac4fb8e049ea716fc3e588049c0b3bd408a8a7715363fbc4b98e048f57065c07080fe87a7273c54283d31536437483b8a9487a7273c5429085152a13c41e9863319b10f4e08a8a7718562a643448f4f10aa2a743d58c95106a299cb6a83e5176e33c489881730f7e3d4c1e947ab90aa2a7408a8a7718562a6477a86890f022b943d588271d8a41240f180c125364fac8849113244542164e790778412400a831c6e51826175487e4f4582a2444a79dc21506893cdeba08a129de3028c3bc4e0d90260c44587894ba8d2179a2f0c5e11296248a5cec8f5187d2d8eb498b4a967344a494346fdadaa2d2a352c855171e44ba2eec3a316de1596a749112836319ec54e81150cf204040d88663107e5a4cb6a85650b2f165c2e1c2890129165eb6b8577a0ee0f8a2b2c67b153a04540d881010cc620fcb49837503d308f404a41b18cf63bc208ac1e9153a06c45b1811488af1d143a1872b14562a1459c8a9683d319ec08ac1e9152e045454e81b10f7e115c52084910aca2a5471c8577288e2a622bbcceb0e56430c3c18c290ed6201c7ec948f290a42fa2b2c115153a115c52089a915360a7c9a941e9a10a045622b81b11c1a2a6c2b28785153207a479b8115103e0f94b8a4115973a383454d85651e76115c0d88785153207a479b857723f201cc08a457783621efc706883b153620f44b985650f3a1e6c32983bf10323cec3c28a9900a220dc22b8a4109220ec41d38a2b14aa1d14185845b0dfa0cd429c888d0fca17742f085250d4a2a1208ac79b0f3a25cc32983411032115c0d8878515321efc0f48f37107a20ec0bc857708ae290402883350192030419981b9036225cc40985c303ca17e412786cd022a2a5c1689225272e024a2bbc1b10f7e20f44b9879d0f360efc47684570f0a2a640f483bb106e2904248830b14aa117c16185970b4e15dc9c593949e77115c00e8a409e6f10f48368b4b0fca2a5a77ac7450e861cac754ca2b150a273c54b41e983d22902706cb9d10b620b442d8b9d1a9210a44174b9d8f02159454d81b10f7e115c5208491173a06dc5728b6515322a547be90c3190637cc3c78807194205e41648d27a3f63fa25cec7810aca2a6c42d81b10f7e2e7435e85b7100a26a47be4b9d90b619646a48ae52cba2dd63108a988acb06c43df845714821244344881b21ca20742028564924b16cc00b46b5994a284a356c633226912d65d282548953394487180df06390abe1859086846f0b4c12a4211ae2a299a0d8c4571482084454d885b096a2a640d883bb082e26a492d8a95153a1b143c1937d15ce30a441d81eb03e6448c4be8b17059e244a0d8c23704222a6c42d81b108ae) (ReplayFast.packedGroup 6 0x178c2f284f101822a1486391d10a2a46cc5a889f121163a948368a6680ff007403f809482c729540358a9d052a2a6400e8a93084e181c4b98a97188e1f240b18a2b070e08849438a951a623b7c64f8d850e1e116c31984d915d632ac2f284b901661aaa0b1c06b153a2a5c3e4801d05c22a545a4816285c33cfc06083ab00d62a7454b87c9188e007454986070d86058c5d881e30dca1e046388c9480d7007454984270c0e0a5454c895910ae5aec319960516524bec09b815f152a1e04a8885e314aa13cc27584f1150a00d454b8b210d86078c4b2834f00d60eac51542958ac21d6c18f8295084e0b849be8df31d2a10f45338ea516de09dc58b8a95012a30f471f94e885c300741708295084e15843ad8a9d278a215c4278479002e2e3c54b92a91456276407e42e1852a158418f82e11be63a5421e8a670b863a92170c099003a2a7423b82e0852b007414a42e190ae1f6c170884c8fb7109c4ac88571319158661b8501162a29542b0823b1d3a2a5a2b0c01d186e2c543ad8a550ac20a5654d87850529158600e821b084e078c0ed8f1904161f6c62692270ac130de58a8a551c0630da626c39f186a2d6426280f1037930de54b8b15042a2bc461b8c478e562a5a61bc721296e295258aca5512470e7c8178a9d003a1bf48ad843d246e37cc41e883f1532414428b93389047284c52a84911be610f462380f10dfa29044118a13003a2a4c6f9843d0dfa29041ca8c830cda427c2488973049e0e948be8a67186e3f5c25f88d520a6201c40687890ebd208e00e8a93190619b484f8df3145602048618bbd152a0b0c7ea82d32502005c7588a971aaa2a1237ec39f06d9178642b8d2e86c702540fdc28f293106568158cf7051a4f1209fc28f227100ce8ae8032823340940f8834119fe26ec6cf4083a26e3012019c01d027e08ec515808300660e6454d8cd314ed020e09f823b145608540418a67032a334c53b80b50e8a0bfc520811910a6095c21e836503c631347354195803a2a6c0418a671526065423a8d8b0363454c54c4195803a2a6c1b18a76827f020c533813f14ee334c8178a9b053e290209fc13f06ee0e6c1b880ef142504fe0418a67003a02d4520811910a61214410813f1a2210c490187190a2616a4653877f0f4a209c09c93690eb104fe0418a67016a290408c8853087a04fc6448a12827f007454980b51482068c8f0849f14560f94ae3936903c63c6208cc01d152602d452089730f7e1fb43f78821002e358c0758a2b1426045681a91e117c2397a041cf2719ee1fb49108016803b045453b81b10106290405a8a67027e007408c8cf708fe212491f8c208233045453b8083148202d4533813f0362007404a81191536215487a8b8f2579046600e813f022a29dc0418a41016a299c0d8809514aa0c2c1c792471dca2a640f18d8b2296517a00ec11514ee020c52080b514ce04fc1c781b1003a29540ca8a130c3607ec54d9247228e3b9454c80c103c6178442996e501da06bc08c945f012917860418a41003a295408a8a77071e06c405a8a67027e0654509861b03f62a6c8a380c91dca0c2c54b843d1cc6384440941fb9c8643d485694b3087a2c54a058c3e832b020c5208a550616045453b80b514ce04fc0d880f511de24d41f28a9b1c86215454c95c920462a5430c96de803b04fc08a8a770106290405a8a6708fe04ac54d8823129e007209fcef5022a29dc0418a41071e02d453381b1153a04fc52a86fd032a2a5c3e489231ef634ec0c98a132d1a0374a034195832a1bf40fd813f14aa045453b808314820e3c0d8868912e65ad428a80ef012a284c65289e518ea15bc2f0874b1529248e0ca86fd0c322a740fd813f14aa3bd408a8a770106290405a8a6703621a244b987c91ef6284c65289e50c6615bc35c89230b6e0a9269dc6191a753dee30c80ef1a7702545ef860127a614045dd8374832b1bf430c811514ee020c520813f14aa2a7477a838f03621a247598811253634ec0ca819d19a2284c21e80ef06ea5ad43008215210534ee77a811514ee020c520838f153a3acc94d881107f61bf4344849f094a113c17f8a2b139e2a5c25a8caa8dfb07ec0418a41022a29dc4b98a850e261bf20fdc11514ee020c520838f180a07ec56e47138c160e3c02e83fb1d66034419d830f0622179c2f284f109c605142fc84a511720bfc0fb46fd95362a14305811514ee020c520813f14aa2a7477a838f0d1225cc7028a950e263dec1b6837501ba03bc50983b92d1a03fc79c8197152e3ecc69d86fc9f671f24408830f06224a6c5c487089ef72a6c4b98689022a29dc77a808314822a147028a950e2604fc52a8a9d016a299c21e847d08f637cc4f68a991696422c54b4e05871e4abc2c64d3b822a29dc0418a41071e03740778a132d1a41148594713827e295454e8ef5042a1c4c54c937d16d22d8e7018a968e271e9425791cd01291bf654d8a85022a29dc0418a41016a299c09f8a55153a3bd41c7868912e637cc6648a990b1a2a543d28095051e5344a4c91cd27a61a9c1ba413f953a045453b808314820e3c4b9835113f60c2c2258cc91d6604fc51586fd16c62a5a37ecef5010629043448973139e2a142c68a950d4b49c404a458d8c1613c44f285e719b203246818922827f045453b8a9d0896404c41f4083822a29dc0418a2b0732)) (q (ReplayFast.packedGroup 6 0x16ac54d80351482439484f8dd5053e299c4b983bf0b02374452a802b1b7a28ac3a28f4b0d161ad2302c5ab003a31d45498a9d0c0a44dc9304605803a16ac54d8c75153a24f401a8a4121ca2a4c6ea89730c0a1d7c1df864d0d2d1a1e2378d8a8c0b00745498a9d213e449208cc6050d0e00742d581190c0a05943318a9b0b122a5c01a8a41152625cc6ea90e5107624f484f87bf0b023d441df8a850c9a326208cc60502321a1e3428a9c82332a54331883b0f9e0462302c663003a181454e86870b16208c54a81198b122a5c00e85ab153600d45208a9312e620fc41d82d7053e40948b28dd514ce0efc2c08dcd14aa00ac6de8a2b0232284a411c01d0c0a1a1c2d98589152e162c04e85ab153a198c54d8051152625cc8d793a32b4e2a1410a87210e9a182464c883f107628ac0a2816b0c9a0b5c91c8dae8c0b162454b93c50fde11dc3418bf3109916ae2c48a9710462dd454e86050b5627540c78c1d1e72295466a8bd0983b208c2d589d50b122a5c5ba8035186d2f4660e8a6693ab162454b882316ea2a743028035003a2a4c34385172b4e472c3a68a8513aa326420b86331dbe3a5a2d5ca950b122a5c4118b75153a00d4520801d17a228ac4ea90c3153234ec34385b30b562c6404a4d3b8b122a5c01a8bd110462dd461bca9d13aa307620b8de897a3162454b882316ea2a743028035148230749be8c4714aa0c2c1bf8cd514ce105c5e84c1d8b122a5c4118b75153a181441d4b75a0fe4f124f4c75f1ad61a72411c589152e2e3c54e86051046295466a8a67183a3a5a411c01d0b122a5c01a8b8f0c0a2a744118e4714ce11a420b8c831fc5208e2c48a97074a49144c08a8510462a52302c605006a29041bb837f07260e5452a8f9b1455208e2c48a97003a2a4c6238823153125064a0896890474df44f44605806a162454b866318ea00745c78a9d0c0a2a645ba8c37152a34ec52a8f391456391c5338dbd012a4df41208745104534ee01a8a4118ea0074549866b0cda25cc18590870b0234ec36986d10d6221cc3558d55819231ec15383349a7700d46258a40986f00d452086c5186e312c52a4c37806a29042c48a97003a2a4c4b986c5186e28ac0158c3314cd30de36281f10e7e1b9c63d90210f1e1ac45874b7596ea2a725c7c85720fe2e3cb6746058cc6162454b80351482007469d8a9d0c0a30dc52a8a67188e039a69dc8571a21181601a8a410b122a5c00e8a93153a307453380e715c2309c4f887bf042a140428a9267150a181454a4c75803a181c5494c478476422c8ad918c986f105c60e8a55185b11a4b8a4c1d882e162454b803514820c2c1bf8bd1ae2a2f1e21e906d162b2f448454589806a290400e8a9312e6162454d8b15082e181c5e3843d08de11a48368a9d14aa162c185837f166634641ad8a99044e08a45bb866d09861ac4452887322e62a5476f863315fa329407247d395321b2c3e94bc78b122a6c00e8a93162a0eec37d8035148212443958bc715321b2c3e08b69183a2a7464193d9180619b41698c4b1779307620b8857109a55d49e282e710622e84b5d4bc78b122a6c58a84172e291f4e54e801d152619ac54c87d3107a3abc3b98c6f16d20b4c26b855511c212e25d8c70b0e1e1b342844b8b910e178a59ed0610bcd2c6e27886110d861c942e48c7f198607c40f985e30a5a009c443926c962b2c5454a86c314ce00d46198a40962b162454d8b1510ae26dc3198b1b150a2cf454c87a516762d4c58885851dad2cf600e8a930e6220dc30385c90f8232ec5788c991d821a7c28282c702da19dc495c4b712552c6e58a8a670b122a6c59e8b1b15312cf642b87a516762d4c58884f71dad2c6e01a8e7914812c562c48a9b006a2904533830d003a391c58a8a850ea25cc459a8a98962b00d400e8a671c8e093c54e849115261cc43ef8dcb1806022c3e485c911ba3b62575c2a5060126de42b8b3c931b0b4c5de49238c9a220e432869e8fe724f497247db88061e747764589803a2a4c01a8a41102e44dc2c4860712e63cf487288130bca1b3c36690608b871f2c44145899c2a207a239c81115d601fe06f89b680d7116c5c54035806a2a5c0358a9b00fe4dfc52a801d152625cc2398a670626170c54a87db0f02204c89b86cd20ce16242f285e30a36030426f919906911f6e00e8b1a8b8700746b84473882200d454b806b153601fc9bf801d226e1794060834d187a078c3f98a9485c31e0460a429588220d341a483ab041d084e8369714806b01ac54d807f26fe295418f8491003a2a4c4b99137006a2a7460a93b51e7a207c0b1d4a7135d00d600e806b226e0a5454c8a9b00a201fc52a8a93006a2a1464c86631b1611e46168477042a422c00b407f80d601fc0198a9d003a2a4c54d909f052a2a644b9913708e649847c88c1d14cd01fe0358a9b052a2a6400e8a9312e601fc54e8475173e30d45cb80f11426299cb7286151f023eb49018663278a0b0c89b819880ff2a5c0358a9b003a2a4c4b98c7322bd01ae035821b29aa248a035cf85052a2a640b18a5500d62a7400e8a93084e25cc515838700fe2a5417089a3142602541098a671fae0c4c6e58e51213e158640980df2221084e2138d83051e11ac836821309b32f1c84542e18c660a5454c8427003a2a4c303806b14aa058c03f8a9514560e1c54e831f012a) (ReplayFast.packedGroup 6 0x24600e8a93006a29dc0f78a1303460e6c303848114822a744b9809107ca107477d84a5093e299c2af82c9087a110c21f8a5500662a5c39286c31cbe0bf451583a106de0db406e821501fe1c342dd80cd1119024636b8f7d003a2a4c01a8a7703de284c0d1839b0c0e25cc0488781106a18cc3c1869f1532200c25284a317c210f41084091803a2a4c01a8a7703de284c0d1839b0c0e120452089730122078c620834d018203fc83c86e309e613ac30388130bca072c05d864b00da2c1a048c03514ee07bc509839b0dae2a745908ec50dca3c644358a97150a204471c803314aa0ab4515874f01225934054843f14cd0ab66438d230b2625120f7c01d152612045208a9d0aaa208c4b48eed15361814533841d0e0627b41d78a2b003a2a4c01a8a7712e60bfc6438d231cd612945f482d7087a0684752875f04ee07bc15649ed803a2a4c36b860706920d1c06080d503c63c64b8785e48f1b0e8c23f967b17260b441b74703806a29dc1bb8385068e29540f1803316422a5a302c555104600745498969006a29dc4b9878d14aa18141cc87028c0b25cc00e8a93006a29dc2aa882312d2181c3c68a550902290454e8033152e2c840f193090182330c27584f31c923f6436183a313da0c6418d8fa10c0a1aac32583410b020bf45f449ed953a00cc6d28a968f1b0e14189843f18da127c24e83d1079e3ae40d080b9053223443c68e3a92d31cf4392873f1d51208e54e848114821e042aa801d1526181c01a8a771046204436186c51c7241cc54b8a990c6644dc0198c9514aa1de4533827723b5208e411801d152600d453b86070aaa03d42408a41153a25cc717881312d229544b2831513da111c3cc89d503423fec32593590d3e13ac355853893db181c717849f22d606844eac3df161e22749824969803a2a4c3038e2f006a29dc4b98033152e322461a8215087a2084943849f093a45ac2c5819b03420b2c6d74823806a4e4c53b4703929e28aa302cbcf245625a22aac481148200d453b83e50aaa0e141cc8a55145616ae7af93688aab12042aa8a9b14820f9400e8a930dae2a7401a8a7712e61814319864b0c8e20d43c08f7d0e062a1441183e9054e16aca368f1890471b5c54e8a9b09020f943198f7d106a1e0400e8a930c8e192c4b989a7068248ac46588a912e6208c371896989d627d2411c03514ee204436186c5152e00cc52a843f18da427413f89688e07304c7628e4f0d920a9c5834605803a2a4c30387031c5e1812381c01d15261a9e30394a68c0b00d453b801d152612042aa80f50c0e2a744b985e309e213ac5428605134e0f7c1a0889d0d36034c91580b313ea31b43618a5500662a5a34dc01d1f422a4a302c03514ee007454984810aaa2a6c1f28607153a0fa41558b090b57290453382970dae444c9678b51236628ac1078ea50bde4af454b87ed0a261c7a2aac01d1526181c65485e3003a2a4c01a8a7707fe181c27584e910361e7c83e8b4d0bc9120654e801d152600d453b897309022a5c0198a55061615541c792af2042181c4098e2f000e1b1c83a8b3c8aab120454b803514ee2a542aa80950b562a14b6e8f5114561efc8b845ab806a29dc00e8a930a36393c9388a2a8aab00d453b838f09022a5c54a8a9d016a299c0418a9b00662954185831f12e61e042aa85ab15321e243c38095038a204c3688eb31be916ae3f18ca7059a1de414792730b523d1c4bc8ed31bd515563c0803514ee02d45338555153216263f18ef08aab1e040198a55061600d453b801d152625cc3c48787001e00341c786071d662bf47d18aec8903020c54d8a9d09021b2c2c4872b0f821e1c65d8af1042a2cd401a8a77016a299c4b9830f06220c2c52a847f06ea1a9c13b87730b2a135c8ec85548b1300745498973166a0c44365872b0f821c442e385c11c121db465d8af109ae15540e791d8890300d453b801d152602d4533838f153a25cc240872b1c92162421e847f0a4e29541858c3f1ffa332411385ab10261b3438185f9100a171c1a045ab8e56038c409875f0e0620122c4ca990b56007454e803514ee2a4c05a8a6701062a6c54c872b09020e3c7248973235a157c2c487bf2dca201440381650b8227dc293926b06163aca2c4c03514ee02d45338421235a2bec54e803514ee02d45338af90eee0a342ac8b03002d12060418a9d006a29dc00e8a93016a299c1c789730e561624302843d0902120c23f8527093a127c8b589ed14aa0bdc3fe819b0b16361443946058b121cac54c85ab0c0a1efcb72869b10220c2c3858f3b14a91a6e01a8a77016a299c54d91ad0abe0e3c4b9833305523acc6d28f2a8c0b2a642d5885315362a6401a8a77016a299c21093c5051a3f4a2d5c03514ee02d41084589806a29dc54c80b514ce0f942c485ab01525b922d5c3e5006a29dc05a8a6707b600d453b80b514ce0a349e288528b1300d453b83fb07f20f941c78781153602d4533843d08fe29541858c3f21363194240848313da162c23f8a55003a2a4c01a8a7712e616241df858102ee066c61c88030d35162600e8a930ae2455a0d8c3110cf9020e40b801d006a020c53b4035803a2a4c2d58a9b006a06c208cc43d2e2900d62c48a97023200d452085ab15360a7c53386870c091ad63c08ef08c0b16ac54d801d15263ec42c48a97003a18145498a9d0cda))) (q (q (ReplayFast.packedGroup 6 0xd453b80b514820e3c0288033003a2a4c8e180e9152e300c8ba8581119a041436181ef0eb60b2c1ab830f03d607648b9828086af00cc01a8a77016a29041658973003a2a4c8e180e9152e45d408286c31a861c94601858118ea204c18886ab09a2252a165c0e9152e00cc6558105016a2904810801d152600cc0748a97020a1c94361803514ee02d452091c322ea300c26188c50b020e3c4b982cb0936149c41e870710ea08ac1ab8c3e8937085401a8a77016a0074549803301d22a5c8ba8c03238610f4b49844b1eba0dd41b6824f1b7d0b2e39286c3071e45cc8f581f3062220e437386ab09a22e6a0f7c0e9152e0414392801d152600d453b8033016a29048e19175180616044668051106e2a6466b878f18a640ec3e94105803a2a4c01a8a77006602d452091c301d22a5c8ba8c03098623142c088e1097e21dc63a838f00a2299c41b8a9503de20f421e969308960b2c54c86cb0936284c0d184e90cee314c39880472d1a041233bc22b039e004461d44e9849e1ccc1dc8eba893703bc8698375145608543998c5285971e9404a83631b0e1a443fc41ef803a00cc0f780e920a107be0748a9700a2299c0198cd7153254f404a40e9806a00cc0f79693087a3cdc019803514ee07bc225844d18ea007454980b51482470c4b981a3170e160426188a51fa20b2c57e80e885973f4444380e907f20e320f7c01d152600d453b8033016a29048e1805114ce20f45be87bf03de29541b08a13006a29dc00e8a9312e60b2a1b0c0ef012a356491d8c7685970e3c29381a31bee128c1fc82cb09d221ca0f7c033003a2a4c01a8a77016a29045be838f238625cc18582af199216040f78a13110e30220f7c033006a29dc05a8a41071e0074549830b19920abc41e8b7d0a4e470c4b980f50dea003443940b5806a29dc00e8a93016a284c0d1839b0c2a00cc4b991c303de113424d8a9b170e366c25f83611aa63d9c1a0449b83de10f40288a6716de0c7c752841d006a00ccb4980b52b121774240c1dd012907be00e8a93006a29dc01991c3016a284c028883f107a12040f78a9a890300d453b801d1526068c1cd8615006625cc83283ff09460b2c1b0c9c705333d5ca2e41ef806a29dc00e8a9303460e6c30a831f102e128c24f8c0f0546238c207814b0ffe1a7a05ac31f006600d407a80b514aa5a4c0f78817006a29dc1c280510066007454989730c0e470c5e0883d16fa060c2f2864b0d1a191c765920a83070a6444c82d501a6051c0c142d5816e46c214cc8a1097e3e6416a836083df00d453b80b514aa00cc00e8a9312e62a6c89b86071fde207c1ff8299178102d60f78a9b0746014453380b52a9a157c01a8a77129e28ac1cc8033003a2a4c4b98c35087a460c41f8299a536271a0f7c05114ce02d401a8033106e007443080aa816b253c1d1805114ce00cc41b8035016a10747e540b583de2a52028c03514ee3cc400e8a930c0e120401a8a77003a2a4c05a8a4100a22a6c0198445077625cc9308cf1176e1efc33b869b1426181452a83a31912208c0d0890f00e601d42af8253053212741f483410fb23f4c54c4299888a23ec24d88ab077e0a647a1490f87463becb3d954a9047127c251869f07ca0fa41f58c0f06920d0406085690bd51a6e01a8a77088a007454989730346243c251869f07d20fac165875e8cef00cc01a8a77003a2a4c5db8cf1090249842228973152a19dc0d1890f09460fa41f58c0f1c5a0d0233bc033003a00d453b8a93176e1114678848124c202d45208a130c0a29546448b63003a1bec828460596fa0c4c259800d0de9120601a8a770066111441f803514ee0074549809107d211144b9866d0cd61a3467884a30596221c2c044578d8e143a048c44520ae2eda028c03514ee00cc222801d152601441f69065107d00ce0198a9b090229040488a95003a44dc40f83e50d3608460608c3c806712045208091152a00cc53384571df6157c1f28a9d003a2a4c01a8a7712e619dc509839b0c0a29541088a2b0e07082481e4677953a12045208091152a00cc53384571df6157c1f2801d152600d453b89730aaa29541c28605862610fc63683cf07a2127c24e8299017238ea2aac3a301b1115e54e8457142658dc515803514ee1554542859f152e26e452a85bb986a208407786830269167e3a593671879155654e8745006a29dc1cc801d152625cc3088e4f0b92497c3c087bf106a18cc34f869703360684331859f10a619dc21e8927125e24a457f84bd120a3b4427687cd0a1e149222bc01d152600d453b89730c2a0e6c0d18211145608241a693692d82030452a8a99087e34e463681050f565524251821501be00fc178845704de1d343a88a97150a089c5c48cba842300d453b801d1526068c30a897323c2397c21e8be10d3a3edc81a4033890229040488a95153a00d453b841d042200cc23f8b930f1a2a5ca748a130e56531c8c291131456078c5df8215140108462408a4101222a5400e821114261c0420e834d01aa2d94b3986f6855b1d1412e4211803a00d40488a950902290420e8a7715262b0c1dd881712e603d40d182ad04220a8c251843d07ba53a48898ccd06910ab601a8a77003a2a4c0d180f51586127c72f843d14560f741049572842308443258647134d08460d186070d3e171c35389a6812302440f7c01d2d5d) (ReplayFast.packedGroup 6 0x291c3df84bf01e23b0416382c903220b14520812110220f5a05ec01d017a1b5c4d489b71952290c3198cd30c0e198c2f195db0bca32642f08a4919ae18a431580b70aa6048456a89a5063228ea05ecd1f10ae02f423c8cef2196105c1ee884d109e0b9c0c48924817b215c05e8d2f149105ee10a8a40817b334c42b8475109a16cc3df866306a2204452295d712be00743c1876d12fa1b9413b81d5053615442a980bd219a18ac51d831b04f20f1c13d867d028a130c0bd816501ba2e4a68fcd2108ea347a690c4791a3f331c42b8cc11a0752e44094ca988f232a45218857136e18cc30385e309be333466b8a4916761e9476d8b53082e2c44a764ccd99de105c4c7447988de36546778ccd08f2292466bcb350dea291a23cc47910ae2cecb728dde999b215c6218cc79e22204a654d00d135232dc23794b926ad31d61bb906f1d59319618f839528f60a7c50e4c498482512261dc5911f8609522b6c8070ada2032174cc8905d230d22b7c72d1f65016e02d856e8e8f0bec3a3405980ba016261cc39f2e2525768f6895c986f193c73a4c31902241d25f9c46917e500163c28004825711fc0954ac390ae2b0a603c01f1a3d15be2b78d028e8f1d1c6184b378c7e4e9237fc6c30dfd016602c8c0693ff2cdc4ff488196aa220257bcaf706690abe1bf82ae983b00846eb4c0f902238425f9c3a72d952f9631f96a497af18745f24bd192624b32389c3f51e65015e02b8712978301cc73f4bbf871e4aba5ccc60f25b52e5e32b966c90570b044154b939042423a3a4c7491d611eae3968f5287070e0c3d54b87a2ba45425bac01f20c11e2e2b8878a8a771d247f8407da19201f20abc1570a75063e0c796d296c700845cc4b3d875e5ada4bac75112e91cbe3979688961f008c5874b0780422c1a56ac02315a911c62388d2093a31d3c4e849cd8e9e27321bdc3a106f52ce60108d6c95f30e7c9fd4ac3884e5c4254ec2eb27652a6e3a89520953318d469946db85521b6a3d4c7a92cb52a5e42a969a95273264304864f0c9a439449e8e1910d116f62e481a5116622d443d80430b7a14b443295db0f9a4ab253bca85071e0e5453b8a0e950b28f41cd8a0914ef38944a78abe94cf292c1c78a8094831cac38548d1839e2342515c0ef2499284e1c48a18940b0db41cf83a51c8d27b60fe934692d303c45eb4955a38624f425f4847949618e452146b38aae18ba2d2ca9f0d221a7a2cbcaa1156618e4a1944fd929e51fa267cc8514c9125e35988a687b314444108374875346241b5cd7514d10b9630193ab0a2213f2168c3e1024218bc2a3877e84d34f144238da683df2acc2d28a5e83b348ac31788130d8e270a0c2cd110d020b94a4a4153956e2ab4b4a8c28829f053c4b4814f013a11fc2cb414f88fe09a40a783dd07ca054c13b80930bf633dc3df83a8829f11fc134849703b2054c0a7827703ba061416892bf00e605448ce92f507b2024c3df92bb1a5a1db45198aab20d229220a7c1ef1726053c16841ef88fe3d6c2fd965319ee0e840ec8bf902a60774141836b03de03c426743a9a5762074af3414f88fe3d6c1d485fb2ca633dc0ec8bf902a607740c2814f02aa133e95f85f106ae218a24bd03f12aa125a134c47f06ea133c1344973955a23ec55943d9a78a33da134c47f06ea0f6412381df04d238c41f143d988fe3f32049c47f01260dd41ec8d9101290f6623f809306ea25cc0ef82e307b240fa4b9c47f07c609a49108e3092d357cc04a4093812602524aad03f052601c4168409388fe054c144809282a74a2c134409381e211fc0ec8c9b01260e8c0a98681296233dc0ee8283002e17c44a2921b08320d5c2c287b90ded25165c994e92309024e0a986812962024c4949737278124a68ac801c82a7024c9e2965301de218c5cb8ca918024ad2049c47f0126054c67b809504d20a249e24259803a44dc3154153812611fc12c892902a642ec81f415385a201c40a98d4b205524a63df847f06ea085459587ed16d62aca12cc09308fe09a40ef825906e909a687483da84b3024c9028ab30f7e2adc13b82e70562005c2d9965304d211fc0ec8c9b003a03bc50e825910b22e5c5528e8f1495096650e86cb038a261c1dd8351003a0ee418f860f166a56143b987810aa61bdc12c84df232109a6395847f03b2326c36580dd038a261c00e83a107520e945258a1d1502183c3b9963318922cd418880e8812703c423f8375012633dc50281892329024e23f8375042a2adc3df80930466356451a963b1565097e12f8269193523ee3df8b38913311fcac0884d198e214a43accc1198e362a411c39b143d1f6630785e30bca033458740bd817a154c2a691408fa72a0c761883c8eeb199c398c63519311c1e78a84cc8deb2dd45c7469b9096525c9e24691ab5e29ea346d6652dc919de0d08eb68b5b0354b834577a15e128c5be9019220d14d611e810085630774158426784ce5c2a293d08d04f9126e51395fd14fd10ee31a8a7886f31dd499e43578b66169c35c42cb947a28fc92f8a2085035b944aa41ef82c210ea0ecc1df0aee36420c3cd75103a290c1fe8a78820b27dc1bc84a52a920fe46d740e98aa615346fa40b5a7961df43bc81870b5a5b5a041c38f211101463e39540806b07c48348d010666051c5ee40338a6a045a00ec0b5148200740418a9a803b)) (q (ReplayFast.packedGroup 6 0x27044dc8925148609f40a18a45017a28f42a28801102e1d6c52387252972257c00e8677081e2b9ca4786e3101e15a434a84a3094a31041de46958ad2066c34a86930b0218a44708e54881f19dc4dc89251486050c52280bd147a15144008817148e1c94a5c895f003a1e5c3cc86a703420efc21188e9033606842c08ccb2a06203420786950d263ba2353c143148a1e643cb89b9124a290c05e8a3d0a8a200440b895f003a128c25283bd877a269c31d86a68cef26e44928a430286291405e8a3d148e1c94a5c895f003a0bf417b82ff17de1e5c3fe88030cee4a1c5cd81d11832130c7ae88bd062e0c7426886fe98332494521801d0cd2181c34e4bef85fe0bdc17e8a4315ce1b8c0e581f5117212fc0cd86690c0e576c34c8bab8c762c1a5a1c2d50cf92a1639292010c0e18d42f184eb1fb614244a4890b1202031c25e8bdd291d27064928a43003a181c31a8cfa9373050c68149498a12240c48586ab044a12f2492c27d02862004a5c893326ae200442a92f304f920060a187d5948a1d8eb1e8a4a8c5b37fc8aa427d8286151400e80bd147a29245238a450e4a52e44af8caf29c64a1c57381c7291e01644be8b171756321c0fa85531172230446584bf0bf208ac13e812508860c5c16a80e3017d151605e8a768a7f03a4318434b8d961f5459f41738c4e00720a1ca47017a28f44af8ac90696050c5258173147614fc52480931e061b2cae887111472206c20083ff0ad6108c3b680511b0a595229fc1731476050c525801d0c7e141e313881b07ca14163c08479812a0d8c9e48d8282e7050c52580bd003a4c0c31341438696050c5218ac9148e21544968479149205cc3c08b65026e1b2c00e8a3b12be09e20b9ca4308f2292400e8855125a28ecae483e5017a28f44af83690c6652a41a88173073649545044173a9062cd418c831b15e232ec282822b11861aac2a985070c5218bc0b98f5c8a0b0bfc81a856d17d2163c28f8ed488f32154ae4892d147602f451e87a5126659f451c82bd13722fbc510434b8286290c3df8caf069621543d2967d16862cea1a5ca4b0696198c6578a470f9a1f2c3df80bd147a214c21e8479113228ec9b18a8518324d0223cc7bf0cc6214c21e8a4b017a28f44af801d157e18fc3b1881b0b021ff4a0d434b995e1efc0a18a43003a19ec8568a4b058f18fc8cb41d58dde1bdc3a889bc80a717243089035100a203417b80530a0a0b1c33484c310f6062433b81a31dce50da0c4c69f1eae061e31d89f680a7172440682f7054a40d4308852b0a4a3b9c88b805282872b2405e8a3d028628fc30885c9003a075412781890a5614940c382a5101a3b9c88b82f700a7182434f86690cca18ec0294187803a02f43448186831300740a18a3f148e2b2405e8a3d0d1214141a58187995e061c0c4434b8b9218444af82a5101a0bdc16386690b02221c6d182cb8cee1a7a163c5c90d3a39cc33b418983aa050c3df8caf0312029437b41d5828628fc05e8a3d0d12172451081d50596393c3df8caf0f02062697687768287050c56480bd147a0b1c0c4804b144200fc53b8a47191a08541108a3901de0f643008309812a57cc9e24189803a062418442c7803a06241638309a3c602520a1c01d159202f451e818914ee291c4af81430c060b1c3a8861d1412068c31a92011fb633ec34f80cd0b6e171c29f89f70a02128c2528cbb087a2f841f28a492e2a28ea163c0bd147a288417f86890c0600740c4895f106e18740ea824514120ee42e0835123c227047ed843d17c20f9451d926b193636441844143803a06243448143017a2b24523801d03aa16dc29e85010a2232ec52482c7030f1e040c38024858f02f451e8a2105fe29dc00e82c71496211c431881f26c6217c9e492092c850b1e5108edb03c626f412b8779042a0884b7283451471075651080bd147a2b2469190350f021efc657877910be26f476d88628313137c3038c2482871d4434480af0a8a54941a540bd858e290c30380bd14960b1c521801d1aea1e6c423881f0556050c51c849112be33ec23c866903aa18b41df81891ad6240c2c08e230d3e1fec2e48801147e273c5238229176118b605e8a4b058e290c00e8847103e0f949888f81147611bcb8a41d5817a292c163801d108e207c0a18a39071207540c4c2c71486007423c8669017a211c67d8a4b1aea1e6c40f82ab262206245228143147212444af89af077e114c2c08b83042a08a410e8a4714421f8c9334479803a0b1c05e8847148633ec5258d750f36207c1558781262206245228143147212444af92a11aa61a6451f89af077e0d042298479097e35ac1618389278a2e0c114821d148e28844a48d8a88f300740b281252dca18b20a1c2c702850b26b35884a858f511c524801d017a456452541919c46216423b830318e9050e5218143148a062600e80bd1afa292a0a1c143147e27bc5648a47003a02f45258847103e06440c481d5828e42020c4c0bd1496290c00e88472622207c6ba82ab12be062407780f114125b949018663278a0b0c0cc419188ea39a4a3e418992be02f45258a43003a35d43cd8847103e0aac1a08901077e050c23a8cfb0b8644a45d84143948611d4248895f003a18442e480bd1496211c34f8d752542207c9888cfb03260aac3cd86630cd2050ca608d8b10a6483c1a089af002e) (q (ReplayFast.packedGroup 6 0x1d417c873189f21bda34dc85719a611d434d8a9d24a11bfe0778095026a57cc3fa882110a51a9e27b8efa8cff0e8c88a8e408cef1d3469a95c704761fb44108a008b9b1bc437789bd122a161441490430cb9170611d90268b57089c6b745a19efe0df4072459984ee4302293c2cf0a4d12162af84851d5d15d632489c71925151620e8349068e53a4142425b8e963d4428a825a890b09dc8d683da885f1e243c3834085cf199c38d428587c25144158424781320ac403e41e9883a44e45b794e906920d341d08b508337192cb5941578342066c6d74115879e0f5c5fe81250b0101ce2708abd0f020624039848505d248340ab8223041e07a43df82eb05ce1bf4903913906ee04520eec0c5161d0456b7081c303ba25ec50b8a6b022a28ba0eec2850f0607744c18a3314de0bfc2528be1101907a6242885303d217ec1ba420f813202743f596e682af12149068099013a1e0495d87eb1a5e530499b867b10c60984817407389c21e040c4820f2576055c6978073129e30d46448e41108a490a039c20f25764f142179733003a01cc67b8cdf0f2a3a1453d4073841e4aec6978781003a1fa4b728845068a03c41b783a1048e42e40ef877d0ab601cc38a9186885f34bc4319203173e03c4b72420fa78a1e0400e8cd30266083c3df87f50b1610bc11181c31a5a2af45d785450a3615d43c18ab115462a143844575957a51fc5d78d2d15562aa454f8a170f121e1c65d8b350c6a3f6c7d085e3019a02dc2688ad68a8b0064aae8a990c6a56c2217cabd0f0230d40778c89026a211410a8019105a18cc89a95be841f1e0409993c5157a00744298a971042083c0778c89026a085400c955d153256fa107d3c50f0204cc10785ab085e025406b8f22850b1e0ca64420f90a620846698a97087a1a6c0e18d2d0f0200743aa804b050a4fd4288947f24c616d440985b70b9a45aca1086332cc616942f185e5026e01c498680b7041e0714587428580322af497181dd245e2aa40298a9e83bb1e0c5518a1b23c228ca0e1cf2914fd04ce4998d2f278a334c0ee87e92dca21141a280eb01e20dbc1d090b9048e17740ef877d0ab601cc0e181330d1907769e2885319ee2084a4c80950eee04e4142855900ee4c34a104157a78a13840c492bb0a8a1fa467b920314e22acc55686c3130e4aec3c09499012a1ddc14281dd04a607142a384350b5215642d08c8900ee350409b83a117ba1d540ab89f5151e5a54a1e4545a78a208400b885301e225ca13ec85504f913862a284e1172220822a2ce7d09c3457492c4245981a28720c4c2450286273c0c4427da39e213a0c4c143031229143528245848a1e0405e8189148a28f40c38a430286007413e874b05f2292c7818e850fc6437c44c8a3a85f31d2c4eb427d848a1e040c48a45030e290c17c80bd147a288412287810286062452281871486292c78187e3194e1de44de827d0ab615e437b440f8cc60b1a13ec7e30cfe483c2d4843d086239ac862889926c509160c48a45017a28f451082ff0e8a38940c38a43003a09148aa8a4a848b2154ae483e51965062605e8a3d0e6e062436b81871486257c1228f110cf609f451094e11a461efc2c990ad14962ffc7f2427d94921b5c0a189cf280109160c38a43028600740c2911f1495062636b81871486050ca718795149606163f188552496061466041878286061c51f8189017a29dc3a7827d0a2a212451c82450c3a0b4430080952b564f12168c0dd01da0d7c9028bd4831306240a18187147e09f45928cc6831300740c38a3f028618d43448fa70bc6137c3de418783121e0400e82d11492184405e8a3d12be061c73986110b925c042074187817a28f400e81890f0218441688a4904fa39ec0a186fb12be19a433287430b925454727805118f2061c2618877007a24140218f5483130b4452480bd14ee28f40a186fb003a0624398440f98d21f1401741898c221d0c2e4895f0cd219940c495151c9e31e40288877098624140c3803d0596010c2a685750a56138428741878c6e061a0c4c6650cd218443a18dad149617244af83bd0d3e062478e43bd8f121e1c0d08af3077e4b02168c611017a1a2453b8a3d02861bec4af801d106e1d6c2e482d110c6205c1de86630cd219946c5843d081e45ac31a8a991b461a7c0d08f2a881f545401782f7164d0ef6398801c85a32fdc0a1427d8d12050c05e801d04fa292c43182d1147e4a846d686631a222922168c0bd0d12007413e8847149632fc522886302861d2c7ce931084fb050c00e827d0c6a1f8c00e8b87012a33bc6d9828f15f60b4213eca4904fa02f43448143147a007420783bd0f0215143988a3f2cde3e9c8ff4545828609f44af801d0cd202540e292010c0e18d42f180b709be59bc3778a3f24e21c842e484e3144219f472584c2877b09f440880bd147a050c00e83bd0c0e178c2a2854d09da1dac4ed8a3e8a8b137c4af82cb0f7a28fa207ca49148a575ca71863500a2204437281cb1852257c20780b71f410b2e30885c9059654521e5c8110ee20f2c317440f8c0e13ac7ed8e3484fb09f41dec635003909f613e8a45003a19940a18c990c5228fc2a8874b164a292213ec5c1003a199440880bd147a1cdc13e8ae7101e348c40281cb05fa16643149411175509f600e86d70cca050c3c094e3194e151c31a86288287) (ReplayFast.packedGroup 6 0x1efc3e48a5b065700ec93340bf81322afc05f89a9013202fc11893e70e8628e41ca89631c46093c55f849114ae18442e4832b19321824319814502d606942de89b7116a296c969887b0e9a320c02182630a5a1e9485b432b94ae10f4248866304da587c53040bf84624f9c3a18a3912c6388c1278abf0922297c05f8a570b920a7c6ea90e5064205e41368461003a23b46ba879b077d0c869508a54817f297c21e8ead157e0ddc0dc80bf0642132442c92d3190620ec13187bf058e0072190c17114bd02fe0bc8ead157e06e452f843d1472258c2488377053e439452780bf14c2118400e885911da374c26483bf0abe105205fca5f1472439414f81791c46093c55f8491017e3f547f4845f11be235205fc83914be198c7568abf037210f411893e70e860ddc403880d262e02fc262817187ca05ca05fc5b714be28e414f8a4f1d5a2afc0dc9715013b0f9425d8cc4813308c49f38a391d5a2afc1bb931b0e7a026404e92d3065e06e419c843d0992131442d82f114be1e5481280bf1072201a05fca5f0f2a1cf44b1880f0b8a26e449e832d06560c8420289430dca0d040b88175017e26ea19ccead157e0cbc0dc809d25a6026411893e726361cf4711833910b650d417883051a9220cc3c0880f0b6e349219cc09d25a620fc04e92d3067219c400e4339813a4b4c51c823127ce4c6c52f902512c6388c1278abf092220f43e88b7d097e23542c087950e7a3fa440785c5077e101440e432f813a4b4c04c823127ce4c6c51c839512c6388c1278abf06ee295c1978271887a09c2197c23127ce28e452b85c90c220274969931b0e7a0e54711824f174620fc33684f10a5a20f402187d11f7509c62e486110e7a12441368c990c12064c0a2816b098a0bc4407880d0f321e5c3e889e884db19b43358839101a0a947ea8d26813b08c49f3931b003a027454c8a56813b2afc1368a5f10ae026498d8ead1c4632dca1a83051a920272136c01d01324c6c7568a39157e0ddc40b8d7d14ae06e442c84c908de26e41f98a4e8473199c31c899e813302641f2823127ce4c6c39e8a39072a388c1278abf0ea61bec11c8a570c2217244dc841719de293c37a92d3213e372c7eb84bf098621dc48280430a5a14ac76e850e847302641188753157e08e45a984292db232dc9698abf10b63ab40dc82311c46186c29996f10d76173c00b866306062ddc63a423987ca26e498d409987ca4c6c04c89b914b608c49f3896314722afc04e96d90471027652d823127ce258c51c809d04732c6c52b409d957e216c7568abf0372186c26086bb1afe4b4a04cc2712636026452b823127ce184401f873d1751026698d8e23157e0ddc1978303047209b48798099067231d204cc099013a565a19ccabf1c460c0c04c809d07ca216c2558a5f22563184131432f87ca4c6c55f832f10b626e2197c2311c462afc1978603159e5bc4914432f87ca4c6c4dc931b012a2afc20b8cef04624f9c51c83e5038a0ce41978c5484e30f9498d8e23157e0ddc4dc841719de02540e2823504e2078c19cc23127ce1cf451c896309ca0ce406880c91d8a17e45ee49b99aee297a360c42b09fd19e64ca801c84e7105c9ab426799da0072057c72b1d5a18747118049157e0ddc3a889751ffe02bc280801706062eec13942319c46273c1338ead0462295c2ffd6a1003910e6395905a849b0ddc7118abf1d5a01243a89671139e0932133cead0462295c3038ead0462295c00e843914be18e455f82670366388c28d8963147232fc98d8a9b00ee157c31c8cbf0fb645b42f18063000223fc14f84f50bca00446034439957e3ab413381930462295c7118373263646ac00e8abf0c0e18d434c866313722e3c52d437383662a6c3a884fe84cf08c452b801d04ce030490042679c460ddca3b42319c46012455f83770372187c2ff811f04ce174c60d823114c2216463a84c9060a057420a8438846317fc2e882671c46012455f861f179a06e41bb8231139e03b452d801706060dca118ce23157e17fc2e880490c3e2f34118926e8bff3ab41338e2300922afc30f8bcd06ee19e496985ff0d8208c611880388d83040430f80490372047cb8b815f01b517fe2ff89cf14b519e67568abf03221a0470b45ff8c3e01240dc8373060a14cc9a18751014a09c2299c85b1a921b021b9c273099a1d4442d934284cf187c1bb8e2300922afc0dc811f179a062c4e78a5b0a660dcc59685430a7a17fc96987510cf204049a1808d0606216c93e826686e7388c55f83770ba6174400b837306064b4c046826784e609ac3a8973d2686216c13345ff8c3e0124b8b85430a7a1d445f645339c46012430f8377157e06e45e6818b139e296c28885ff0072005c046837306064924969827303fe14cc9a1885b0d7d26e63618ead0c3a388c024851b12c628e41bb860719d627044dc869f0b22171c2f280d1065e2f6c03186e70ff6242c2758509173526e63038ead06ee26e24e0c6070d3226e60c98b09023d0e4e18f83932d7125ce632881b1495245614f8a6e9133297c0a78a70908f172c33e891c908b19042f14829848620a229ac3750c0214d404a4829aac60dba401c7510ee334d404a4289904243d211ec09505124d8411e8f6501de1dc2400ce3d13e91d063a08cf48ee35ca4b8c83b885f31b443698b74857b2154ae4967d057a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c59f48dd946e26f4685903491b70f948d6849d093e157c46bc19d13ed21fea2786f6903331143f5c6690b011ee6223893e8f6f47742f347b39852286a3a9ca7b03861b8a1e4c3c90c5515762bd855c8dc31d2c3704461a4022a920d6c1ad08c1130630f81b9111e1304396c15f0c951a06927916e8c97187402491a08993216c13196d92d8e174c5a9440b8c96191c20684a711cd102614687eb0ef10d4e6c2832f0d9a19f2197cd850e161c241148b8882471cb40928123024e0efc1ef8ccb1b0a19f436685030e110cae3a68777060b4bb437742359ba220ec29c883c83ff07fc11a945e8603235c4938301010a0bc6044867284271f447e341739ba237347e3883a823337446e6883b0f9e219204ccabf01320dfc1788a3b1c460274525811902e60f9420a8f030076084a178c17301320dfc04e8a4b07ee0fd47118189149a04644af8ead049e2afc2488377060a19443248819139e4f9c3a1832f0fa2280c178880e860b02641bf809d1496388c0c48a4d08aa046465f931b107a1efc195409d9c4604644e7809906fe2afc7118ead013a05cc1f282631486181c0c48a4d102e046437d80f5049e12449f387430b920c143df8f0d06a60eec340871729de1404b0d43539c4602641bf8189149a2afc248824f1d5a03d40b981190df6205c04e83e504c6290c30387430b920c143e787d106a612dc473840900ba102a1a9ce2301320dfc0c48abf1d5a29340b9809d07ca098c6e68a42860b2b84152880d0812238c47488e7120221fc46d8043060214b429580891f05098e42d943510660c146a4411981320dfc0c48a4d1e1e2b24523811906a6098a08cc09906fe06245268f0f148e05cc1f28e93107a046451d435396d20d4c41e417381320dfc7118189149a02743a98173148613243df8f0d1e1e1ddc4e7871725da1404377961a8e7b19e452144c981320dfc0b98a43031219e4526417381320dfc0b98a4b031229347568abf06ee06e442d84c9157e02641bf81731496062439e475381320dfc0b98a4b031229347568abf06ee1a0452181b910b6132439ec06f1e19132641e8ae1087a28ec20b84c88d030264711837f031229346e887211d5a03d41278abf0922181c84f8dcd0986022c43d890511ba010c39e8a471e1e20f4340835317611cf63908e230e9a1d3c98d8ba927cd1a062e48aeb1d8112ee31f801c86730ce425d45bd88aa08c2299c6670039027604e8eac89df1b8c37486c9054e2c1a215c45b08ba21a201dc03b2115019642d8ae500ca37bc5fa8303020102be0dc842b0f65027604e80991c460dfc0c480af09de273cab744ef815e13bc2de82628857216c21587b70b0614ca2dece2301320dfc0c48a4d013a4c6c6f98353139e359452344ef815e388c04c837f157e01bc521801d0312293467685bc815f0ddc55f8e23049e02641bf895f013a03d40c48a4d263613bc52193e7015e1e040178f0d00ca09c430885c92bae373441f8c7910ee010ca4644ef815e388c55f81b910b610ac30d8d4910b614cc5e0858300ed02be9f3809906fe257c7118189149a027498d8781049e2afc2488a4b015e32fc329832e815f4f9c711809906fe062452687d11496257c04e95d726361e041278abf0922206c40e814b09de203c3c08e2301320dfc0c48a4d1496027440e881b157e1244127931b2bae257c057837705e20a9c76242f18ad616dc0a58633148606e4526895f0922278c66a866305e21ae2277c2a314063fa484a84ef11ae1b24b0686e8815f1724017880f0fa232fc327864d14060a8c40e409d813a1e943c080ae85e30bc430d8a428b9f28ec196c9b3003902be04c837f082a292a04ec09906fe0624786809906fe257c7118189149a3ab404e8781049e2afc2488377015e38dc3d281370366292c19793e70ea212ea057ce23065a4f9c3a880ae865b02641bf818904c629347568781157e1d0c0178a430372186c1968805107616dc33185330f721ae2057c09906fe388c756809d157e0ddc25d89cf035a06cc0578a46897718740248461023e005c06d815d2ce11186076927e849b01243a88c4e813b026404e824c88570c141609434849b11843c08099157e0ddc756837f097606cc12693e705e21e94786802e85e317243a186891496217440782f118ad093604c837f08c21e0412687a5182a292a126cead157e12ec71181b301320dfc96987812aa210ac12682f1087216f64e78a46897702641bf8ead08c24b4c3c08e23157e2d9471b8a4b04c63c340028a470e9a00bc9f38049153625d4b3b807688c32afc04c837f148626a452584298f0210568aa801c867301243a885d10c3e223c7108dc0865f1d0c40e8f3d100e37441518a02865b4b4c3e18e23157e0ddc18282c11a0d02fe28b8ace813b0dfc0c44099817e027452b809925a608c65ad801c83232e8c2e4861112c60c846ea90e5107a19b43e8892310d1026611893e71472027452b85c90c220e544b18abf0922007404c8a5f0c724a846ea90e51aea1a7c334879b1ad5026600e823127ce28e404e8a570b9218443a18099072a258c55f8491136e215c3198c990d3e368c33186690d62212c6b587bf054902767568abf037208c49f38743013228e41bb832d14c206444d48a5f0d02216414f8a4f08de13242668ce105e202743df9464865b02fc04c8e23107a) (ReplayFast.packedGroup 6 0xd0210bc98b129e287c381839b11ae0f9c52641f980321d9c28f85c113420d4454887431eea2a0cb19860b14e6262c37d82ed06e2013c51b82ff206a16fc0fc84430882130c2c088c517fa0efc73084a50282051485441f9a06a16fc17f87431eea58cc4c586d70d12394c73584a3215e2cf45fe83df010a09ec16c8217116622f40d381f922c1268654887431eea2a0c539898b1c1e29841898bef146e268459a8ab497df0e1469c831305fe40d44e4821d094616fc5fe96610b01268680181e304124fca2e0c51f15221a2400c87670e8629cc54187bf243e53643e287c713420d441768371009e28dc17f8b3d087a110c25b84c3116e23147308041143e30d42e04b3d85fe262c7298e6b094629340c9801d1b462ff42c08197143e186c0779148934329cc5418e0f14c20e141898d3918da085438f92670a0228dc17f89c91ca6086425190af07d259841c089fd0b011706786805707ce494a28fc0190a3e1d9a176c74d2b8e3ce417685c08a3f26849c087c30a3e25ac531860b1eea37cc41d8d5d1d2a3f5c21e8b3d12c2289c51e9631186a283c00e8bd58cde21b45bbc6412d652cf60bc843d049e3ce49b786cb29462da47ae83191669147e3e186890c1658cc7ba8df310763574678929b087a05e44b3851f2d8640d42df853904aa2cf41df8a3b0c8230d42f280cd1419147e6f98179087a1f0c5e58689129e3ce49b786cb29460954381851e93431d0c9c047678032568c9c08df318564ca23aec0951e7209045ea8d5880331a2400c8983157229fc54692c90e861d74555801d1b46406494d8767149229dc02b8b73096e130c4fb956b116e0fe425281a713ca42cc27181b08ecf007480c8be1192a1bac3c08b65263e1b5409b88070cde27da3aec019151a1d0c53f8ab913061a2440b875d1492015c5df8e051b4640645b983bf253616023aec019151a1d0c964913518aa18cc0608c9522261e040f18ec4803300644d08b77149a262c541936b1522015c3a1801d1b461d7453087672c660d041df83df1166246c5f78ab519762cd428181b097df2a443a18da30d1202549388a3705fe321c81a87810b7e25d41f2849d17d2129495181a692eb20d46a4865900f91d9e3df921f012a25d463b475d8e86368c305805713161b5c344830b19b6204c59a8e7b156a1d74b198b7507be2bb46388b5f117a0f940fb88350f02321a3aec30b13161efc3e287c70ece1da43ae892b0c622fb47bf88f1042a0d049338765146d2fb605c816f18c52dde4d08bef0f86268400c868916ee29d45e5883b14a637cc94d8bed087a05e4545801d0d962e945b491e7102612140e88f5d12322f362e5903496ef007453b8c830cde37cc0bc87c307762ddc1a88bed0a3e2ef453e82d316d1147e3058b2f190619bc6f981790f863dd4b19929b167a2544523834116d232ec59a864103a23d7428f903496ef182c5978c830cde37cc0bc87c31eea5cbc59e8a5106160abc66d8e7b0b02130c25f867d15fa032463d8641066a307415183409343568c00c83bb0f8600745bb8a3f14ea2a245e586c51342294c5e68a29181b253c91e4b77ab7a182c6d191932c2a2cbc641866f167918863628ae70acb07cc0f58ad680330eec20e801d003224b42b2862115062a443058da317c232543c08b6516ee02545ff9271048225d451b871f0f7e321a5bbc98b243e2ad4b1986cb16ee2da25ffc09524e2461410180d5076e0d1a310c41d0d121f0c3108a751796294ca7c8a2917770bfc5b9883b0ce215b481a929b1da918863e1860b1b462cbc5f08c831be6325437586710cde10f43c08b652272201c09b827713ee561453e4019ab461f0c5dd8a75151200645e5862114a52eee6158df3177610f45facc3503d11886362841d15ce078c1a386210bb92fbeb1486a52bed2fb604a9271048225d438f87bf107a10f47e68bd59b7e0db24bac5170bfa25d2375cc9516ca107404a927129e2461410186eb01aa0d1c5b783b7087a20f491d87bf2a092cf66418df302f21f0c5ea4565883a1c84b1495f729e22cf410496570aca40e25f0cd4918e2082cb114bcd979a204c00c8c7f065231525ead29b00ae58cc6d74bcdab7a1b940f981eb15ae304c5464ad7990637cc3e18ca102f22b5a5e0ca53185629725ddca7b15562abc68b8a5897574f243f696a8974729b45378a252552293a5c7ccc9181d16a62d49272971328b4952905c96ef1e045b2876d026e40ec465834096a7339c9ea40c38186037c07f41b1861e06c259fc1252a2d2cb62208f7095f7073419f80130d560bfc49c8ccb100e15b43d1469d8d86184402987cd0b922bec473869c91271bb4449469d82ae1a7c34e863b077e1faa495c675089205dc68c4675925619d258dc3fb17b92bee3cb8c1695e73c2451e4a5594aa29e2575c7211a6a58a256bc527162d2b3e4328d6b1b9e0a9254dca9f14d2295c58f8aa294ab2a9c2228a6893b7077c97b48d7893a127c0cb88d6822b09dc08a49d781525b9494749c18ab61dfa4dcd59b1e3d267e5518a7915424c545164283863a0d6a03ec2832b3201f40984975a7a63562388c51d0e21250e75e899514f124fe5348ef919e10b7e80d8a9e841f2e1c099c20f026507f60fe82de924728441cd8a7491d32184418437195060e6451b42df84663d6c1b8826b03160b7c24548e78d86)) (q (ReplayFast.packedGroup 6 0x3ce45138961147a30d404a8a0f086607145ea8041045e403a09fc01901fe29d410b8481087a1e9409f801901fe29d410b801d047a20ec337848102f21e94305874312d6294422d84c3035e4e641a983cd09be33642f386330192325451e43cd8f4a3b6c37781e30eae082453b8c7b147906be00c80ff14ea085c240801d047a20ec0bc866f14a2116c25b88a70b0212f433187431b4610f43d2860b12d61bec3758541059a29dc51e87e50616005c409800d19b24d644f28633077e283c152861b035e5182006c6d70eb6137c2718edb112a078c00681d30b4108f64b78480842f182c3a1896b14f613c410b83cd1c1e298c7eb845907a620ec00e8b3d0cde4d6425f823d10d90f4e22c8fd7087a13c4305874312d63b0c3e784bf003a2cf4422886d19c61ce451e8d63144d0f3653d8217087a13c41dd83cd06a247c46a488db147a14a441d83d302f22ef41698d6514fa279441484448a531efc76189e5088b0d8450743cd842e13c4305874312d6294422d845d03f220ec00e8b3d0cde4d6425f8341047b2f7440382a11d89085e278860b0e8625ac41e8b7d107e1f4410b8a63003a2cf4338913526b212fc312834117ba338c39c8c131d8a13bc408829b0799085e41f883d0fa23b0c3df8b7d09e2182c4b581f9003a0d843388a0f18aa4d642c084bf018a14a20fcc7bf094103fe00c80ff087a113c222844d089607e410b94ef12ce29947078721071e20ec11e86fb0eae253c506839b003a368c33785810e064e0c02b856f019e27dc60e8336847b20ec39086d70eb61a2440b8a6d1e7200745128da30cde321c25b84c3011622dc46289370c620aac3d14217803207e43d280ff087a00744918217027f0d8c04a823d002e361c09f88292689085e225844d089e1a2452989630c1620ec33784b70b0212fc45b82170ecf2f8464a42178e86368c04c972f00ae0d044fb8c1d07f2085a375cbe10dd518c639086d714da1d34512839905fe321c730856d094a1e8c0208e2a842f507c25241f981fe1134222844f003256f431881f914d629949fc87fe83f356f4225843d03f248f43058a8914a6253c0778c35145238941ba8a3f05fe07c475541f9887a113c22695bd0d122bfc8f88d4911b6007441d81f9165e19bc5448a3f098612f425f8767167a29dc48f84eb16d206c475941f9a3e200746a488db2b7a1a2440b854110522ebc60781f9042e291402b856f1b462dcc8f3834113ee16041fc8c1d066507e627888e70ece07e2607caa9148e13c402b87671c092bfe225844d089e29643ff8a5293431504414c7e70fca20a400b9741077203c46104631803203fc2268445089e1d6c3e78839042612fc45588e1134229ac4b38a6527f213c4318801c9343006407f896f887a248e3df85408c632cf462a935922762f743188d511825236e20e81e92cf651d23ffc4f1003a1d9e5978b3d10764d6433784bf0b8327dc5ee88068a532f742e040ff803203fc240c83d071f1e9424040ff81fe20f20ced0fd101903fe00c838f042e03fc0ce421787320e6c1c28a2f142e253c52c419d842600641c78a890f922aa44bd87d10f9e1efc10b87670a2e0674535928d1b462ff475388d7129e285a0cec97b06c2285c46d819c842f084c4bd87d10f9e1efc52c84a114d64a343028da3042d12862a0809509620a3ca4a438f81fe0e3a22bc7ff0ffa344c22b8c12871f1f443e784b7116e12fc10987c90f7e56f43448529181e25bc1cc839b071e4a342508923129e28a24b7c3510986231443d84bf0d1226844b78a6519a248ac11788f9247a183c4a78045191a28a247ccb3d17fa2bfc24f864111f1303e25b88b7097e1a24607839907360e3c00e84a115160d8449144a18c1613c46d18c5526b2007c5ee81a713ee13bc2504c0f897a247c25f8689134225bc545801d06c248f45088b3d11ae2da40a596b296d32f7444d4b3d89e63f3a44dc5cb13ee203a294c7cf0fa2130c48288c510f6084c44d84bf0f921efcade8689167a2da41cc839b071e0e140218a5309e2182c2948e5b26092da6ade89a114ca2a2c52983130a3d2cf659e8377158a026420e8f6a967b1f3c3e884c3118a12fc10987c90f7e56f434489a112de2a2c529928f1a92147c408899b09d645a24d0c60b09e233445978da326b20efc5ee85d51d891d9e5548f63237a1c7a32ac4f1226a14b49ac85c50ca917064428c128ac304f4317451f86b6204cb2694b5049e1d62240c7bf0ef21ddc97684811db50f4e41d8b850b36344a0fcc2551075067605196d681ff406400e40198d12006407f8ab914fe2a3453792c9264a20fc41e929b27b22df40ce81f91cee28cc1cc82ff1cd6128c85783e91c3255ac25b84ed187622dc29d81a683f32df453f929b107a260ca618a5d062643bc2c081f90c0a13b410bcbfd11ad067653f929b13062aac278819d042e28cc1cc82ff07a607e210bcaab09e220f43df8a7f130608ec4a791ed03f2386425187ff0ffa344c609850125f107e65be929b19a216046d1935915fd06765be883d1306530c52e8e51062643bc2b0860481ff00643b3851f13162a0c5398a910c161d0c2e096331eea26840fc8ab50d960d2c3848b690a06085410b843d088611042c083bf00ae293461a837506da287c06e8377019a067407f42179506262c10b8371146e0bfc7cf90af13ea) (ReplayFast.packedGroup 6 0x298c28d86891be63f5c22c83d2848f146c344824714de4c9467893d90f7e14544e780952d8631dc1cc89f114b9091e3c187c3088107ae4078d2305fa07d2085ca7b1d7e501201fc0190a361a2401f8ab9155e1cdc3c186c50216293483492b9146e13cc4e7921f156a20143848fd910cd042e01f8a830032146c18f810b038f2ad490f8ab9155e1b143c1873715ce4ae472b81c700b248c43848fd903ea242480f403f8032186428d8689048e00fc6968abd263e07ac0e194e3175e0ecc5558ab1133a43e42808a5d088a286c077809517be4f4c29a4445804e32921d9cbaf0f062f2c41e83b325362aa4227824f0e162e942618f5d166a00440d841eb8032091c01f83bb0a360e3c127931f157a34b42228a7f15562ac45248ae7250e07aca4786e3133a3f6487c84eb0a1208ac464890a888b4c7c55e8d2d088a29ec554880510762d2c74d8539119a1db4b19903b0e151116222862114791116344931f088320f494d844f07a720146148b8509e63b5201fc6190776146c3448515139e3f9c1c781c329c638941d98aab14661e643cb82ff03e2505c12e8215007e1c7c3df90350b6e14f426f86e722861b243638b7487671f0c3c187871be64a6c961844f101a2e1476a438f9fce38941c78a7f155629245198d79177e41a40f886af09d620443648b75066d0e3e3e194e1100e126c17e92c30663408456b4247883a0cc400c810b263e2af4696851b0d12091c5558ab10dc620144ce8fd909e6219a1bcc43d17ea4e9a123cdf3087a44e45fa82772b0a4e62085c41d06f2355c1239113068e035c08592fd17be4e8404a424786f2355c20e8285048e04c2198c78106610de620e833192ea0252143c73710d637f40e58ad6842f10748899299068d01f620e8d4900fa02520fcc91916d106be20e8c95050e02d209fcce705e503fe04a88351a921964100918681ef2df494d90191e5e17da034c41d027e128404a828f2679006600c80ff15062a4430581af01ee07e41c78069042e53bc7078757129e287c38189e51499085e1f287a5083a29344f28a1f042e3b6c37781e30eae32e44a78a60842f186c976877726a24e548938039020216c430040699522182c1c783e5087a2a0c10b94ef1c1e1d341b88a3719b20bfc31984a503261d7461a8a1f012a01a46ac85b70bf617c435c42179522182c1c787a5059a107452689e5143e186c04a83630eba1a949cb80170766013c0be41f9803206bc3d280ff1522137c76d86ef0662078c26f86ef15061d341b88a3705fe0ab429194cd11b903de00c81af0dae03fc548860b0e862a0c4c5875b102e085c1c783e51cd628dc1bc8ab503f229cc00e85e701ee29349b596d1185e2cfc61980c9249e332457d40f781820f94a63820914c20e146368b7b093e03dc50f41f99506182c1c783e51cd628dc4c58689003a07e420e8da3149a4dac4f2849d093e287c17e894f094e298445b9489187d0f363a694ee871f3b7c31985e286f32a4466c86331dbe0f9473586a5146d085e00c81af0f4a03fc54884df1db61bbc10b8331814a1d5a10bc4df1db6078c27687a50dae1d0c541898b0eb6205c10b8ce714e60dc451b82ff1cd60ab485783e90a463cac40742178f4a182c54184df1db6339c0f18371146e0bfc73582ad07ca148c76f8be111b906be07f8a910c161d0c541898b155e535c0d78a73042e110c2208331156a2eb447384bf26b22f72198c1af042e383c07f94d7155e2a4430587431316007459e8c5526b203041988a4d2da2338c06489bb1025085e07f81af14e6535c5578a910c161d0c4c58217156a2eb4361838f06f22e6a1c7c6c30c16262c82a83798a064d644008bdc847b0e1469c421781fe06bc53994d7155e2a4430587431506262c00c875b0df6085c11e8a61003a2cf462a935901820cc452696d128860f9c6178ce305ee533c1e74331955e2a4404a82411e4632243ac8a37143e1c742808740847b182c3a1898b070a0c4c69c801d167a2fbc62a93592456204c16a86c7137641645ee909c842f006407f81af14e6535c5578a910c162a0c4c5875b0f7e50ec10b8a61003a2cf462a9359018208f45269443167e27da11ec09504823c8cb764217a8761efc37d8385062634e46368dcf042a1f84593871f1276038c280888520a906be07f94d7155e2a443058019035e0cc437d823d087a007459e8217027e268210bd1350c661d0c305935918aa2a0c4c58a61042e0e142238449149a0c2c67189e50192228446089bb01ca31fc1af81c703e208b211ed4d7155e08f45484331955e2a443058743156a2eb43618b9b250e1e643cb8c7f0a06078c0e38c5501822dd48898a4c847b182c3a1898b003a2cf462a9359047a04fc5268ce313ca03244dd8a1f18fe253c820423da26a18cc3a1860b26b23154541898b14c20e1416a8217149a30fc1858ce313ca22844dd80e518fe0cc443c4217883a32541bc84a0835f1efc0d7843d0a8107e63059358835f2a4455787bf29ae07e40d786b5175906bea1d860b0e862a0c4c586fb003a2cf462a9359027e29349b58ce3019224044dd845718fe0cc424e413f883a316a07fc01901fe25ac53a860b042e120409f94ef1c1e298c1c7883b003a368c0d78757129e283c3818a3d17aa0c341f790b2835f3f5c22c866f098623143a18da306a210f4305896b0df6))) (q (q (ReplayFast.packedGroup 6 0x253c50f40f782d203dc3e4810719e228944a78a0c820f34145fa40f78216286204ec059070a00fc1bb801914c20274562849b139e2b9452d87c9012f357420e8c95040a0d1a02cc019007e0ecc30c8689012e25ac5418a7b01ee0d440b48a7d1d861b0c4ce8d6500b214040838a631fae4e1441e8ba50cc61164300825508ae03bc02f8a0f03cf183c5ea4107877600745b9883d107605e44c640f7812e29ec5418019007e0ecc528810715c2298c00e8b731ba220f441d81790b02130c07b8a7d0d8636046b240f7920a00744b5851b0df6273c034850d144e28f40f880f703cd041e04b8a5114f62a0c4b58019007e1efc76189cf0a2a3bfc51389f1218a298c3bc80690f0228f4a5581f120d2084c07bcc7b1109025e00c803f0766146c344809701ee2abc1b38169156a041c72b801d042a01645cd86c314e6262c91588132da20c6c6448a1f0fb2190419182ff206a08be2c7819c820f03dc00c803f06ce05a455a8097155e0ecc28d801d0f9a1b0c539898b0d12091c9158813149a0c6c0838165045e287c61a82e9091508be221860f032e2cf48f584a3093e1ff417f83eb160e2c820b4c5b102d208ba1b3c09701ee29cc5578019007e29841898c6d1a72037410a83671b4a2ad21b3d6b51dfe05a63f3810081ef025c00c803f01ee05a4994883d16961efc2d88aa882d30ecc94d86190a361a240b48cf1107620f44b38663089e08bc53696810a02166c30082550986150407789050c82283480f860f0bc508be2d8936d2d6905a61d9929b0d121efc3e487cf0b6229b45d7936f003a406410988f90c1e15dc50c82ff0217253c51840f79c1e356c6ae8b4b0cc603dc5358a59155223d463640f796960ecc5be929b0d1203dc5368baf14b60c4c8778cd10426181430788f881ef1efc5be929b0d1214544e796b50e3e037400e82152032467c1098a4f12c6288c47c82ff0c1e15da04bc01907661a2400e809713162abc07b8ab50d8605a41b38e5717360854280810b149a0e0450f860f088a32941178b3d1fb220144038641071a124c831438181de2f7cb4e8374821718645fa85290216322423d875500961fe42e8854286cf2ad4557801d0766146c3df810b149a091e3e686c313161a2440990210622041c1178a1f129e28dc17f8729064e2fa2117c445194a19044f3410b97ea042c23d810082d3025c55780f7156a1b0c00e8019076629840b48e57193e361451b80590d86262c409896506160c8c3ec8a4d143e1074565963482d3025c5578019076603dc55a8a61003a146c67286c313161a24409896506160c545268107089208bc51b82ff1f1a05a4251422f883a2b2c889834701820ebc50f860f0705041e3e58ccb0cea1504355864109d618ac09d85e881ef025c557898b003200fc1d9851500d2273c5268a3703e2505c10a871f0f7e041c64392fd088a287a04bc03f003a00641d9875b0a361a245b990192536130c43d8905048e025c07b8aa929ba2d2c5d8843d042a2fd41b68375148a03740778a170772183c067824f21a103de1a88baf25362dcc80c84bf1232130c46285810a361a241b3883b107a10f45fa80f706a22414462850d045d0d9e5d78b732536406426189050b0223841dd851b0d121efc3e4850d06ce0e2c02f86410c5618a409d855709d617a21b3c351175e2314331810b045f291c0f3822f110a28c463d894f0dba279450c410b97ea11f423d801717be174428880ef06ce16d477184352ba9025e04b8a5921f22aa204bd3dd175e4a6c5b99019097e246426188c5012e20f4225939901ef1b0c6b28541091a204a04bcbaf16e64a6c80c84c3120a16043e488390a1a296c04b8a47061640840f38eb3187e17dc07b888501be0e0204bc8390f922ebc94d8b73203212fc20e809714620bfc8578bdd0215025e41c87c916e64a6c80c84c3118a160445d824f0902183c2bb87fd05fa3ae44d680968903130c43d824f008e0c7c2c088bb0902190478585e52c722862123c03f003201a412385b10f7e341441445b18a2a5412123c03f00d2006412393ad148a2964331844b1739091e00c803f139e01a428a83b3003a4a6c5b99019097e24642c088ab0776146c34485b10f7e20ec41e844b2e5e258c12345b18e3e43143bc8fd30efe1e0409b854721c2226c279863d1de516860f885de8adf1c845c68abc8a8312fc22b806103f114d64008340840b08146a44529883a2b2c9b44503854e16e211dc74f0476512224dd1ef28e22b12246c1c700be2f32240c4bf12322f7444d84f318761ba437186c903d506762b6819c88af160425f83bf17ba13cc661444198f641621c5c7d10f9e084c25f88ab03f213cc31e8f6d227617a2117c38b03e240841179416848f2efc39b86fb003a2dcc2c084bd0986242c28681e7102222147598c7b01920efc36e863d0bd1079e40981b109d6137437386230919071e0e8822a806b12fc01a8f5d23522c6c87f410b8e6e43840fc84f30c7a1ba4b1285e8807f006401f810b15062ae45578a730f061b140f381c72da229349b583e70d524ae20e3ca83063e2abc55c851b2572071c6ed84df0b6e37b4918874f146d079e55c8a830a361a2490f87c5139e28dc557873715721b143c1898b25722b9c27584f303ce348c2e589f51231042e085824707672af44e78fe6848f091c75e8a7f0386) (ReplayFast.packedGroup 6 0x33c455e8aa3153e5b849af963323522b5a096c12d002206ac75e82318cf229e2096c12d002206ac49f826f025a00440d593250461071684f81c4840b3af453f8a7b14c62c5c41e83c71bf907168e1929b0b0223843e18c831be633c4333932925a204fe85f9592825b004443081ab077604b48d380ab0c6629dc11b801d105e0f948d6855f0b0a04fc37b966f038a2bac0f193ab16e6053443f833316aa0c442f1803f180e250c80c929b040a16043c486ab09c62a32102d01913ee0814a8a959f100d08de0088861025a469c31981ab0f02007411b8607040a29e211bc1ab1286178c0d5929b040a199c7638c830d321a5434b420595463be46f99171089628b41768a56829b29246dc8a42825b0eec00888610356081411b82472dc2070ca71860706e218cc57e838112f62aac3c48c830f0e4a6c8e1909f0cce12dc0ab9569115e0fec068812d02990e0630381c30f06260c179437180224a7c102c0110f02355c123848f0409091e1dd81ab071e091c4e793aa848f0eec0d5824706632a7c555826f8a66320a123c1ab048e09bc53f94c50e6e1592137cbbf0e6e411c13782f3977e4a6c8e1909f20421ac4439426f86622a8a123c1ab2bae3c445248a3d14863c34372876d213e37cc8e196330392149a11bc41d105d0816008841d11d100de64e803683ab0c341f38feb185d06be0208f0b020e14ec2f187350ad614d2083c4ed09c614d204dc311161e252a04bc1b107bd012e01f8b3d0f1e0d0201fc641214900663198d4918e2178c14b84eb16e900561c28a60802300fc00c851b102e025c04d801103160054012801d00963894083898b15062ad451b8a732da2293439582ff07ce0cd461980d101921b3c36688810d562cfc665856c820f1a2407f872b0f922d2c5b9938312c2298c512844d23ce0bfc81a8919040903fe5368961148d012e0c581d5012a03fc35395e2802b006401f809b0316004404b8619002a06bc98f9371020e1cac5a5883b087a198c65d93830a0225843008a2501de13a200ac0110136025c00c8619007e146c344818b03aa012c00a898b15062ae455a8a37243e287c365872b05fe183c38485012c6640d42db858f0a7a58b40ce4015a63e005408341d5921e39043d784f72bc500563958b4b10764c940bc86cb174a314c65d821505a612f412a890b012a1424b9485532899004604d8097007e006400a80110f4a200a008c6d705da00440d7cab9156a5b4459a40118a36041c395931f0d122d2c41d932502f21b2c4a78a41174a004411b4107a63e51ca07bca472166286204dc019007e025c04d80f71c1e34fc00e8751158e4e446ae8b7325d62d2cb9687d11d8619c452d8a6d12fe28c41f583e9132245ec3028e510c7a183c06f884281ef1e947a8874b0f7a1f94a8384f70ab653b204dc019007e026c04b8e0f27b2298455c8ab5217a29ca04dc6191ea21d2c28a871d2b1a12bc04d8bdf01e61ec45b28d49036a0d5a04bc03f0032025c3d280f7035e041c9a281d525620d8c3fc41d5848e5c548d6842109ee0bcc0989396812f075401f8019012e00740c5851b0d120dc4137898b15062ae455a8a37243e293439582ff2c6640d465d8af10b1e08540ce83810c82329450f426f8a361a2498f826f0e562d2c41d8b73087a05e41c5821520950e2e6298bb114fe242c22684bc86e3075401f8019012e00740c5851b0d120dc45418ab5146e487cac1878117ae3a1c3b34371883a4c7c1378b4b087a30d45b78367a9d230f2137ca7d14621d145dd41d5807e006404b801d03161b5c28d81d5129e00460088ab9156a487c5268a1f0d961cac4f28ca5166a1c2431e830f0622134456a4011849e0d44344931f002225ac53f8a7d147a283c365872b1696279459a883b16e605e4384831109a22522008c26f0e562d2c5b9844f089a12f44858bb11eba00440e985090e1109be558897f148e286430780cf0bca190431e8c832536254421783410cde246417e8f9483171d2ca79409786ce025c9ba809706ce006428d8689263e0e2c98f826f0e56555487c8a5d144637c49408df3206a0bfc2cd844f0ada3b5204bc18b06ce025c5308ab9156a453c526409783160d9c04b8a7f14a229f48a78a3c812f0d9c98f824f031650c4395955521f2258c52e8df115e237cc2cd929b089e3d74008809686cf006401f87bd09ee46b41b3418b8032186401f851b083a00741b3818b26ea4c7c1b8838b94fe294453e92a7144d0dc698f826f0e562d2c5b993a71dd6113c22686cb197609dc261877309ae50aa137cbcb14b5062e20e87511312082466794e916de0f84a2884b116fe2534a3c801704de062c300853123c640e437c43678e9614544e796e92db500563a894c7041253e40ae86f316ca005219fc127067d091e3d287511ae647da102c56d0b95075620e94f8820f1e9494787791a920754ac38ede81ef00fc3d281af00321d2cb37950709ee46b48fb89bd016902768b8822c812f2d2c94d93a72e5e130c0d88b3480b340647fc929b1eb900fe00c803f0766146c02c8377013a25ac5418a7b14ee025c0b4801d14fa3b0c0838a6301ee183c507894f0b5a32247208ae513b503de3618cab0e12204c2cd867106362f3c2758948812f29dc1bb91ef158e51c44e78ae51d86025a04ec059003200fc1cc839b013a29dc07b83710217)) (q (ReplayFast.packedGroup 6 0x245c48884bd048e41cc84e4217803a044c39b8b2f10d61e0c61482171536293c800937b14c601460288fdb0985085e089801d185213ac43581e30d8a2cf488980c12402179452b86330c822594b7e806d042e28b2089c01110aa0dc4089427992d609e4409922b00ba190497f831b0fb217940f19455141d0dc66f386591e9d044e00882230f022154344801d279a0ad400d8113152e1efc1b8897b15560de46968abd155209e4409876b100a32ec02f935906360c642a9851d15a90de654b827d0fda20821b8c7bf003a48ac59e8b2f0e6e20140f08a7f1bfa30ac614897d063613ac2a8884683c31cdc403801d165e2cf418f917105fa0784519836103c62c1c886864116110d8639b8ae71d8a34b44e88a8c83c321ac6fe8c2903ea0c6c27590708227004442a93cd056a006c1118781003a044c4bd8a7b15562964990838506262cd466d8e7b047a31b409d83e507d60fa4418863318e20b54074862f078a2fb209dc313165a27241e8812720b1044e0088855279a0ad400d811303c229fa089c011003a21549e682b50036088c3c0868906c2044c89a85e5003e48ac2f18b3d0c561cdc275813b024e04944e185f905fa364c0fc4113802219ec08943618022007442a93cd056a006c11187810d120c7c3318113226a0d84a6191ef070a21ac52981e30c3e2b04216909886c344d42f2801f2456178c59e84eb0e6e32840f58a5d2c560c4c63682d5213a05dc71a41eb8e6e48ac362886b100222e448c85cb03d5044e008801d10aa4f3415a801b04460c7c31986410c7a50b441880750b060f9484c86bd03260d84a618ac723de21ac08981e316f50d86915849f094a58ac17f82fd160e21aa15ac22310aa10744188d49056a44e41f0848302610ca657e832886ab45e45d7860714862a7c51685a115410ca62f184eb204238cc03442f3a5da5332176c2110bc902d605180b484df181c52b41a183420fac24f424798ce266a11bd4bf01a506c631480690aa606c44564231915601a20e1c607154504b63c786c52042204c1888b0f0bce0ca494b40698bca44ec315405b812a090463b8eff0e3217f490b8758802304b40088861035601a40b087bf04620044430812d00d205843df87a51676016c0d58679038505863d2882d167605843bc877705662c4403b41c39d2233c453491ad16224072034c05b002206ac0348a7904ce29f20abcd650d8619b4335883d10260d54169830d1779039e32385c7214501a600881ab00b601a40738679002206ac02d806901ce2af45d78f0f0c0e1f241798aa881cf2af45d78aa11d222a7c521929b20421b0c9438b4b174a20ec675844f0896095422b805901a21ca2034c12d002221840d580691e9e18cc3038ec7046d01a6008805b03563a44678883d14d210f42258bf514ad016e096801110c206ac02d80692c0a24843a5874d0102027e3df867881031e943bc8777137a4bb476d4069802206ac02d867901ce0d4402d8011013e29ec30381ab0f9e1f440348a770102007431a92e516b5020651e896b1b9602041868eb52042253c43981f3299501a604f801103561f3c02d8a7b0c0e25ac09688611e9e01a400e863314c6199c5ad862b0c52178c437922b024e134c35540e780b600440d5867900b61efc07341499d1e046434c40e7825a00440d584a1003a199c6ad409f813e016c00886790355027e02d8607025a004443081ab0f7e1f3c0ab80e7046e29dc04f897b148a14cc5db8a6b0292070c17e83f9094a0d8434841498f9e255204fc7d10f9e181c04f87990f2e1fec7bb821302920086011801f0042450c4af409f8fa21f3c3df8607208e091c7fd883f089e12fc17981c300c231a451f92451dfe027c5104247a08e181c336883904260bcc12382fd2a16203a123d047110e178c27884f3147e0efc9228ecd215d08de7a7801d0c66470c8e98667240218ac932912c82af00440d587bf00b6055c09680110356128400e91d3149d08165f3895e82af440400e414982ae221c34f40e78e422e547f3405b825a004443081ab00b61e94b028b3b124220b4521874d01ce29a4a8991ac80b700440d58a7912ee04b44308a9f029220f421e8a550896295c0348a4300b61114ba08a1480b745c402d8a2d248a2a1a0a4c7bf00222a7c39b8a79025a218410285b115b64eac543805b0ff61494280871f237a1c5a02dc7370c1613c42f18633182641247a788110d921b1c0a48a43010627945ba80c900b5081600881ab0fa21efc54f8a7912ee04b452b844b070a08dc10a871f1dfe14045438d130ff6081211bc0112b6a01a4ace42058a36412460982d510222214461851e83873fec1a086471ef104b600881ab025a070c0e78a78838700440d5812d0386073e5e4801c838700440d5812d263e33c40e1886112ee2a8c550961326be24fcb19883d19064a6c65d86cb015610f4227859b097229dc52184c3119a121481d888d0ee63acc26b81b0838b181c53c41c3825a34b455e801103564c7c0e28a7f14f6070c53e8753040a1b5458b897d298a3a6c52083bb039e0a6c48941c5802206ac096931f19e208dc12381c514dd091e00881ab025a4c7c55e8baf046e181c4ca824715564f641bc82f31491091e303883d2c66470c94d909f0b0212f447088871216428c2e4813f155232ec80f85e2827f04fc6144237a63e) (q (ReplayFast.packedGroup 6 0x4eac4e780b6835f587418981a38c0e391454f40b7807a07140e193ab0a36181c54f8a2d0e7e30a472284f3153e25dc61496e109d63584691899b0f8a24742e5409d80222154111867b21ea588401493cd21320ad416082bf0c2612248c38c1125fa063a01ec011007a027405b87a5041d02de008803d013a07640e081a32d2e007405b8b2f14f22a8c5508a69126228b44cf86cb07320bfc3e08cbb15e21e2440682150b1e322450a81af033a07a632083eb17d507661d080d88383004420e847f0f1a40ac4a285450bba0ac41718a00834702740d0c4e1002104561d09118813b00f400e809d016f18d490080b70bc50276008801d007a5a5c04e87a5030634fc3908b2f026629e452b8aa114d2585cab2823d062608243a8822910263b6c543870509be4bb46d185250efa16fc08a4183883a11e2099c7e3194e595c3bc90c51dee0bca089caa314ae2a8485e8a68813b027401e85e30bca02de26f80c1012a4614b5695e2813b004401e9697003a18cc21d86350c8218f44bb8aa314ae336c04e961316262a849af96330d962cd41a089650626232c07493fc813b0044b4b8a57070a25dc37d80b714d2585cada801d062639ec1c28cdb102604ec1f283e917fa20d44e188c30f020f5c13d8769013902de20e8c95012a2d943d78c3d04062ffc88e80d52dba0eda01ec31f0022007408980b7007a07a40c1897b14f62a7c53586350bca3f6c0608d2f170e01cc0998abd155239244138ae5069204dcb3d83a10b4a57b41f4875e830700f40f48113002202dc0c185e5018234bc5c38133104e20943d68ae506920d34b3d83a123660d140e04183807a07a40898011016e0c7c00e863308763d3c31a86410c7a25dc534922b0e6e2e1c0398133154231747ec8cc3104e2b9436181e309e259ec4099369063610cc063c4eb161e17e417e83e917d207e201ec113016e1d6c00e803d018e25ec53d8a9f14b24c845358635070a0c4c900881305aa178c5c18fdb19f6085c76e81d31125031e01e8113002202dc00e8183226a031c4b58a5114c629d439b83130bc6204c27986c30dba29f43f18b250a2a3bfc3a78993042a2b1c513854704ae0bec0ec40c78022007489a81a3167a2cbc2f18fdb09d6031c8d58a53149e33ec91581a114b61b0c409831b0d5625246658b9a8343007452787e30a2a264c2188c230a8e08545638a230c5e153c4e140c7803a068c2f18fdb0bca2cbc3ad80c719f60684361827883430e142758a6d047a31b421f81a1245604ec05983e9161d031e1c28011003a3f6c2f285e3165e2cf43ad88370df61cdc67d827910221b6436e909d050a12fc59380c70b8109e62f184eb0bca2cbc59e88130626091c456891122761aca0f5c2151dfd068e4bb8a5714d2585c1c283130bc6179440984f309d61b0c364823d05aa04ec4dd83eb07d20d020c1c03d022602dc3ad801d0c6610ec31a86410c7a25dc52b8a692c2e1cdc1c2831310261b0c36486c7047a04ec1f283e9106a270c1a0878107ae232c84e827e807b044c00880b7063e007420e80a92dca07ac4bd8a7b153e296431a83852402178c7ed8cfb0b3a09a40f08853157a2aa421e82d5042e068c2688949007a060c19742179022135414141a3870a0b54384870d03060c740d1819b09ce27dc25141eb816e004420e8113003a07ac53c92010182444c0f181e105be29f20f5c113002202dc00e81eb226a107405496e50b3a09a40f08fa910a62af400b843d0bc6162c01184f30bca0304889834903c60ddc13c8fdb0596296c54286c318ba47ac10b42cb81820d241bb82d505950b7e2828c5c8597162c28282858dca2044442838a84f303041a4837714ae2a845c486c323d64b3c4098a15062a03340ee421799e61c220f5c0b70022107405496e5022600743198635087619047a78c9514ae1e0439b838504d207844298aa105be10f436191eb1d72259458741e1883a02a4b72859d04d23ea400b81e115ca11e20f0c41d211602540ed8f45256d02de0898011042e07a418f801d00e602dc4bd8a7b153e2aac53586350bc6078440984e11a59078631a8cfb06360f2c18c854d0aa62b5433e874300a102de18f8073003a20dc05b8a7f154629bc39b86351fb648ac9008cfb03c203040f581e306c231745198b2707323b820f5d309221a0d341f2895c816f007418f80730d8a02dc53182790f82138453e40b7803a1b144098b2f063e01cc1a880b724560c6c0f586351fb60f2c2a985510d56160413d87c70ed907ae00e922b063e01cc3628c13165e2cf461481e109d61f140f540b794d21cdc97f9001240201440e580b7111507a6008841d08fe1e340f442178226004400e821712f629ec54f8aab14b218d41c285e519b6178c7ed8cfb050a4c8453581a117060b541898b351cf604ec35585f907d2160421780e90f8e09ec3b74285803a18d467d8fdb070a17940608aab12f610748898285024218bc315854d0aa6198c7d482b1227210f416a8ad50e86172416583bd0d3d0e060cd81dc842f044c00e8737165e085c1dd922b153618d467d838114fe2974a61962b1fb60c4c47c9073071742742c043818e6e18d42f184eb19f61e0c6fe83130636294433e8050842f00740898737165e2cf410b8a7f15462974a618a6f24023f6c31a841d0182178c67d911309d60a14090862f0aae) (ReplayFast.packedGroup 6 0x1fa41598b308383004400e802910aa57241f2892d007a33bc0c48a772166204c01f8333066a07340f180c90382085c111c7a51db63bbc1b44217807a00440c48a77040a00a442a95c907ca00744968cef003658ac08241c18052004442a95c907ca00f44968cef031229dc19981cd040a0074000875b0d96006c52d843f0209000600884e100010496014803d00221e943f181c10cee329c7c492ec8003004400e803d031229dc0928b2f000229e421d8a511d1e2bf42f1830b19f6137c0e08a7f19b639ec355820f82de078633496610d3105be451858101ca47f2000c011003a00f40c48a77165e00fc01486d7106e000490086351fb603242f184df038205bc52e8cfb03ae39ec40986d30d5617e42c0842f05ee1f1ca8a880b0b8e2b520ebc011003a00f40c48a770c6a33ec2f1920101923f6c597803f106e2044677830d061e38540d881d505ee1f1c252849d0d2610f440584850f12301a0eac87324d6389a0b7d201019200fc185813102dd0706014803d00221e943f18b531db505be31a85e31fb62cbc37d8cfb034605bc3a287431466063e4e78a8c82df137c77389f715b2201caa98a8c82630c2c7ed86351d1e2cbc73d8cdb0d5619f445188ad01ca3164802809d00d100060928a57000205645514001802200f40c4830b003a29dc597803f106e336c0008085010e1124495835d199205bc071853e8003049400089310e86273c54340018022007401e818914ee336c1858e7b10262cbc01f81310aa21f14b19800115fa18a42fc842f19410006008801d165e00f40c4803f00521b5c319863d05f22bb41ef85e7066e0f9445e867d000220d40fb85bf0f024282098c011007a0624185801d14ee39ec597803f0262032457e83350c6618f41f283f9106a0d043c0909d097d0566014803d00221e943f18ca71ea24bb46738080826319f42fc84c3085e4272092c01110aa00a4496803d021b57246a283790c260af45b290cf02b20e5a082c3d1024a0f3c24f849d034e0b1445888cb0bf239ec0ea409785ea482430040298052004401e8105012e071427e884906a9025e01e802914ee00440c4801d102e04c4597803f031e29e421d8a7b14fa38bc57e85e30d861c945ed810d09d630cc2dc80970bb1063e0088029007a29dc09881050312063c00e8b2f007e2a7c5548fdb0c6a2bf42f18abd19f60704009c6cd0d9e1aac0098ccb11fe3b9c56c84f4838300747478a170c6a0d4441b881318663854535950308fe49ac8698ea6831f00f453b81310022062400e8abd031d068601f812c831f2efc04dc03f0106408404d881282630684082c03d005229dc0088189102e04c4082860328fe4eac137830b0c0e2a7c40986c315421f8c28a82d105e9041653b8189003a0814082818f14f62a7cac78a59155218d47ed8cfb21362bf426181b5a49e1f74409418f807e2af459e818f14f210ec5288a7d2402178c18586c317b627ac61985d8820b1f8c0c4801d106e29dc01f86fb040a041453c843b14a229ec747920115322bf42f1830b167a408439b8a7509d62bdc5ba85f9139e0a8c4ff8a26820b00fc102875b031e2a7cac78a590c6a3f6c4098afd0bc633ec0d181050ade56f2082c4d51dce27dc56c8105101a2b5434a81d303ae111c16c41a39b9e2c9a0c7d0210106204c1858a570c6a2efc003408390222cf404190210d8e06065ba9079066d04c601e802900220624098826f0616068a098c011003a00f4014818914ee081401f812b10262fc40988a9f1556296431a92011d1e3f6c73d8cdb19f62bf433e86ab0986228c7cc91fc8263204c36486c71c8a2cf40418b75240104aeac7830b235604b452e4029802200f40c48029126604ac00d830d06f253f2014c01110aa063c30180290cf643d4b108c43050202540c08b970ef61aec2ad8d49219e4cd2014c18f0052004442a8131035f43d4b108613182104c6301801110aa43d4b1081af20464f2404a85a72cd63474b4581b51a92433c0989598831f00a401e8011031229dc00e818f157a2ebc0e08cef21ea10f440981e114f629645548a6b16023324617833f192d078636486c70d8629f452d8a6d07ce10fc09d8d3883832154979418f802200a4696803d0312007401f818590262af4ac7830b062255644f38a5a805300440c281c1003600f4677827d25ae062453b88550cf65884014931909125ad40c7861b10262fc41f38c2f066a23bca9589eb0f65070642a8bab04f906bea598b0283074b5c2ad40b78e2e1c6428b90d4813b19943f5403d802200f404e80a928fe16ec9d540a98c06004442a90f524aa0a240148487247a17448d1409d807a004404e81af28fe4eac0548989016e1e940c1820e815300f4008809d035e07141378385275651fc30181c10152587421f8c6d01ba0784107c6072ac907861d78049023a064c04a91df093d02a60e08011007a02740d7947f083a02a4b72859d04d23ea404a8017256e2c642ac89d70fe2322c967875505c90706008809d035e00f413781c527561f8c0f08eff2c3a085411e41af90aa0dc204ec03d00220274b4b947f275609bc05b803d00225a5c9d5947f1312070c3038aa1145a1b2c58989dc816f1ef427b8efb0b3d027601e8603013a09bc0d7803d0c06027413780b728fe107455e8607153e2a845e896e116420ebc8da40b7807a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86c06081e310d631c462a96bf151a355c68a80d6805300f45578ab90f06298400080290132293495c92ff13d652446389092805300a458f8a72807b00f455e8d2d011e29645548aab16663604578408f811e00f46969357007a34b455e808f077604bc03e8c4b14b9023e01e8689003a00a49a593d90ce2043422a8fd7011d00f60948099040a00f452c8a452b1e3afc5558ae1107a320c22d845d003a19bc01f858111ca049473d8cdb0d5504960008491102e032463d8335054e103201ec12901321a240958cef1bfa292452e8a6f295600f45b98124825704a439b83bb003a2dcc59e812f00fa00fc52e87370132081409594ab1ba204e64098581097e130c4428ce326f631ea097c73714923c34a71886b100e0a8414341298052597c014801d26f219c43378737000204941bb81290d8a29741c38f85146504a6000842729ce0d1c31981e3281e5afa092d3790cc61a240868fd70986023c22a8e5115c2231418980dd0f7e5ad428f408f8e6e2974aac808f0f860f4a086c73714de293c3e18783185637441e940298002216c0148ba6820b000461990c314e628dc1d289c481b700046fe89cd002228cc4e28d01074e4772054c73700022044186807d14de105c0158833237228ca03ec7830c4100f67eb90ef08aa3342019c6c70cf900be3dd821a8053196403e401b9e2e0002008c96126e229ac674886a8003006c00086030052004401789330f4a0494a3f93ab09fa03bc04b83d90a2209840ef81db0efa25e476d402f8022006c000802f28fe4eac27080ef06121bfa017c01b0152000200dc03d0132000401480110312006c677802f038a09bcb0e803302b2181c1f3843f15420cd44c28c3301922e3a019d3ab28fe180c08285150e963d4438e87ed16562a74b79402f803600a401e801110aa57246a28161003600bc0088855035d00be01e802900222154086401b807a000430180290022062400d947f275600bc08287a508124f1404a8db3224e0d8c23c96e519164f242ad841f084203b49cb857909fe036c3009687049a00ca082c26f0616070c3038051966a2a82017c0110002180c014851504b61d2c7a8871d16ca1fb45958421025d006e014801110aa24b2009c3bf08461ee42c088bf06b608740fb4001800200f4008818914ee00a436b801d00361a24009896b087629f490086b115fa178c39584df00a229440178a7f0f4a3b6c37781e3020a0ccc1f2812914c63b5c61983ef0a8e493c3678b7511221aac77386691995041601487a5002200f40c48811061a0414531402f8e562cd43e08cbb061e3b9c26885f915aa10bc0174051807a00440c48a7700361a2400e80130876178c26f8cfb15fa3a3c0008a7d12d600a41858b3514fe1e9476d81e3066607840288a631866493c098c6cf01d31aac0b7405186162cd40bd8a7e802700f4008818914ee006c3448029003a03a474786350bc6137c00980510f4a3b6c37781e3185e0ccc1f28b3b1dbe04a476b8a0d01de15ec32e815502b61a34a4d8779137a28ac09c412988fe097c6c18d0c80a3004401e818914ee006c00e86350bc648040648fdb0d6203a45ab80290dae33ec0d8803d0022062453b801b003a18d400080e919f6004c90080c91fb63a3c3588b571562286473d88130da619f42fc84c3085e0b0c02893c50251004e01e8011031229dc00d801d0c6a178c26f920101923f6c35880e916ae000401486d7106e04c43ad87a51db6029c0f1833307f233ec009863519f6178c90080c91d1e296c0d1816f1dce0efa098c6350bc648040648fdb0d6233ec09881b18e56004e009881282632ac40988a5a82f70f9423c40e9807a00440c48a7700360004014801d106e2044185830d061e1ac49008e8f0c6a2cbc7ed83270bc6137c074817b19f6075416182f7119e127421e82d714822ac450c8edb01de434c85c95fa82f73f6c31a8a5b19f60754395950281d3004401e81890036007453b800124020c9c7ed8b2f0c6a3a3c358830f061a0c2c40888370eb606c4331866501d2075417b87c7119e1294520869314322034094c6ff2bed03a600d803d0022062418581d68037000401e8011031229dc014801b14f229f442a892d2b92298c1f2830d10262cd48168a7f03c6088a00dc001007a00440c48a77005200740e0801b12ee2a84b09803f01d22a8c3d2826902f6204c92781b50252059459f96e514d233dc10bc409278904a645a86cf0bf21aac008803d031229dc01486d7102e332c09490b3042e0cca094c011007a06241fc81290682160417b856c82f700a40008aa1007a00440c4801d007e03a455187a510225104082c409012a0d8c85a80170f7e05ec1a240e9802200744bb803d03121b2c59a8e790f8258cc578944106220c3c23f848501d20d04a258772803700440e089330022007401e818910aa00a4496801b061a57241f28a772166204c01f8b2f06660cd40e680c9020a10f487a41c1800200f4008818914ee00a400e81c112ee2a84b098a570616204c59a8aa3007e426c3d28269047a059459f96e51de229a2134c011005200f40c48c7b0192078cb9085e6847b004401e81890616493c53b8b3500521b5c40b81b5116a130c09490b3130a085e0d38c4115f504a64568029002200f40c4801d07ca0f9c1fc8edf02520f7c31985490c5d05863d281612cfa) (ReplayFast.packedGroup 6 0x1cdc03083bb003602640c78a5d00fa28e20c7c011077602bc0008417031e075e30387370042427c6e88dcd097e12f42c088e3122e05cc09f8a48831f02bc39b80210762093c07a8bc90cce2d6c6418271031d02be39b8aa31df25b84521878f162e4bfc0e48ad680c3018452c80af0039056607484bf11c60492057c01102b22a7a030c01b015e0184118809880c302bc1dd801b002201840eb801d00220004248866716b624f413782478c6a4b92118c001201240445728b512182526483641d78022006c057806102b200720dbc1b7144105ce18586b1102604944424159877604e2030c737077603d40008491102e295c4bb8a2d02b2290c18581f100c21f3c5c288050f2e17620acc001006205644d140619ba21cdc0008491102e0c2ca5581f11a0212fc4c2814711c610341518bdd00c209744078e290a4627fa057c001082e006c008801d015e0264018946f044605663199135150d02be008801d0002006c1d8824f082e03d4057896314ae5a845ad827102b102be00e83bb015e04e6303812f8cce05ca057c001082e006c00880af00622a1c356946e815f006c0088a43061602bc9d589cf1b4a2a82057c011295637444bb8817015e20ec00e812ba9560c2c6e887370cde2cf401f8138815f25dc127873701ea1f3c7488213097e273c4758877150e2b6c021913526b2338c31e865480370044095801b025600440578a9f14b216f453540af802204ac0578a4f14ae427c6e58fd70986282c4b185330c2a20fc00e8635240248ac1e485e3018a3b7433e40af815e00440958e1b025e51fc2998cd5003a05ce31a8dcd046205ca097ca6902c2309c57082150f7e3bfc05bc759016d04ae0958011066204bc0958001082e00440eb8aa3047b0074111c63521b5075e6f987c3087a166458b41d594ba4e7451c412b815e386c0088001025651fc971812f003a199c338866f153e295c6e884c3120a06c421e8b4b15422f1c40882471336589c31184eb0a1a13720d8c001082e360c0d841c19f422044013c02720d104ae095801c836f3c3c4ee8a46825700441dd953d107e10f409581b180022b8c8f894e9052902be01780ae835f3a4c509419f838e204a0bdce93184e394418984551281058652b8a691d262a8200dd3790a66006a094c2050132000424888171906297450d8a49061621048598ca3033e0a9c2058198815f004409780af025200720abc001092229ac51d8a6d0f92055a094c1290cce0582094d47f025105869a5883b0f7e36d2097c01107760074095d47f025218d4333926100d220ec45582128253026454f8a57142a290c586830b20f6328a057c0011f0a0044057801c82232a7c5438b0d209102be08880af142a1dd4508411194861dd451f40af9d1e2b6c4f24065a6f2199c00d4033910a1b8a00dccb514d1004600089a9000201bc00d80110c06183c50f860b152200cc51b80011a2a293455790c3157100ce00084c900ca02ba00dc00113520004037801b0002216c019812903720e9c7de80ef009e2f7c8ad81111f1e4942094c011003600cc000885b02565b6432c812f025211a44c7412f8002035ca88412b8022006c019800110b604ac000885b2a220e7c5b881b701ad04ae5d381298256183c4b08a08806700443018c0d025200041d2885b248a197c01986b70cae306c8ad85110aba16d2094c00108e20402019c001074a17442e98032820b4f8cb5c4033a2b6306a00dc00100de00cc55e80110c06000442d8d2d263e006c08281b927e220ec0d786632db21aea082cd2d0c1e286450389dd1415006e0198d2d0022180c000801b025209cc082412980360044094812e8037000442d83ab003635244158b28825f183c5068a1b1d2a282a019c00100de04bc7f3801102c200cc095937112c23a5451c40338132180c000885b0776105c00e8b730c1e05ec0dc81af13062aac5248a5d1466408418594ab1ba207c440984c318f600ca0d7c7c3190637cc331843d0d7e132c2db8e8882f7286c50b807d14110586000885b15d20eb40dc8b70825f0004037812e82b3273c529412f802200bc04c812919de04ac307860b02b204bc91584b314b905664e78a88825f3cb4409412b94d628ec537873700f904a630180010776105c3078105142e282439b807d1435041600080af04c5004600089a90021036e000842713b102fe189812701be518a054c4c30b0219f41df863d15f900f622a86fb1cf6336c613964d017e400c3fb81e305861102017cf8500010046000806f002100a62788c5519c603244dd4019876656f2008c011155e2ae436280290002216c01781051499004601483510002124400c8ebf155600f45228011157a34b455487091956166c5788df305a605e46198bbc802300a40088fe7248a56f2008c019007a29145558ebf005200043448df31906007421e866f007e02a48c680108153320c6f9817912f60d4424883bb005636f45de8a2f142e3f5416996310e92067201ec029005f00bc000401980521cdc01e80191a5a2ebc98f87370002023c5248ab1186646ec537821508d236f45fc91dd143628cc2f280271961006601e800110b6023c524801d167a04a4546902101b60064054412989e231543db80c11ee5043662a8a8c811f1f0c4358c292b2637cc6418b171bfa0724167829b078e244a01ec0012a22)) (q (ReplayFast.packedGroup 6 0x24f4123883e819b006c3d28027000203343a895070dde081c27b86c109fe3b7c0aa815b134a2ed4b9240cd8002006c0138c470022044431980cc8223036c3338cab24ad036e50a8ca51485033600083a51bba3b7c255971e816f033c9d4837d07ca0442055c7bf1329009e00d8011016e009c00e8001084e01940558545095a0d9c1ee4027803a006c00080b7084e3b7c31987a5004e199c41d8cab19321efc7788d3f03ae4d243a58a52804f006c00080b7084e3b7c31987a5002251fc0138e1b25c6295c50a8a2d126237445b985e30bca137c06280cd1db6078c06d966f150e368c2f694bf09c60bec10c8df481b7295c8148aa11d22095c5a58d8505f6117442140b7803a036c008947f004e053405b803f28fe386c9718a571546285477c8a2d12620c2c8718dd1019e58c45b98e7b1eb202a206dc0db0039044676f81e30c66591c76d40db80361e9401380111c8e027c333883b0f7e02047c481392d41027e008947f142a290c53480cf18e24a7a013c01b01b6027c013801128fe007405bc6671c1604a204fc0270022295c5518a43061601440088a4314ae0c2c50a809900361d34a3f8b0d0d41009e013801100360444a3f80b7013e078c0a440b794723c3c57080b6829302640a4830b0bfd052600d800109220ccc19b83e5028e3b7c319801d0cce0524b50409f80361e9476d95070ea24bb404f877682231e943a68770816f04e400e40278036004452b8a15148602dc0139612816f004452b830b142a25dc00d87a51ba252ac013816115423a4400e929f1b0a2dcc9278633098651fc57e867c804f1d345ec9506803702dc00d8001004e0e7c10d8427002204440b98aab1be610f4626836d05ba0ada0b9c0010022006c013821b03c602dc0888b51005e067c9e78173012a076c502419f8036009c0008111073e02541208c4912d21bf43ac9419001505ce4358a6e816f006c0138011016e05cc54f8111033d02de00d80010436109cb3d8ae528ea02dc5a8809504021df42bd927882ff0ba485c8c88816f000405b801a82e7006c00080270436109c008811102e605fc0cfc001073e2de48e0801d23aa1bf20bfc00100222a84748817b96964a1c21e82150df905ce1cf817322b605fc12182b682e72d44a4c89b9236d055e04a805b027f25a485541118036009c00080b79ebe086a017c00108d2432a013c01b00220004013802f1b7a04fa017c0270036004405b8111004e006c00081571b7a00bc9b841578036253c013413f816e29aa088c0270036004405b80110036009c08880af0002253c09f8a6d02ae32aa09fc0ef027e1f94a7f413f8b621d646c696188223009c00d8011015e29a405bc94f1c8d02be6de8000804f00440138a9f142e2914025c0cf0053480400e40278022006c0008737004e00a402581051c8e008405b8469219609dc0578f0d162e2922057c737020a00840008491102e01f48ee8a331a0232440f888111f4216e42054061872a286a025c011004e000400d8029039e51fc39b802b213e01847eb8dcb0b0212fc47080af02220e544ab8a1b009604fa088c7371b96427c7eb80211d6a0444096c12d143502be524814d027d0186537807d147500a6a3f87371546285452180af072a05ca013c0110e6e006c01481051c8e00840138061016f041496a8a25141a28ec65180cf0381018600084171859009e39b8105004228545218a2d019e34044088027194900a6000801100360e9403080b7188e093c1a8909f005251ec7eb8dcb098623140bd8395061a369450c40298022006c00083a500c251fc39b909f016e311c5d7824f06a200a433681571fae130c462817b061a36940888a1882f73c3c52394b9033e4a1a088c30d1d6a033c85983ef10e100a6a3f8c47107620fc6558f0f0052286418680cf1812179c6188812816f000420b823c80c3093c39b835114864084088823b15423a443618b4b250e32ac5d282d302f23d72017d2d510d500a684f83510922311c5368d6519560b4c3368bbc8037006c52c801100c22a7a00dc01b002200040148031005e55745e0806183ae0072017c001003600a4018873700c203d4008817b2756427c118817b002201840148001003600c49d5909f03e61cdc07a83871b9a374425f8877008607547498ae10f7e097401780b684bb2ea454541f382f6000400d802900621cdc03080f500224eac84f81f30463258c5278a531fae372c27885c90b0212fc296887700861ce45c541f3800200c407a8dcd134618cc08684ce83ab2ea4532417b8002006c014806101ea004452b817b070e3e14516417b94ae29a418981d482e73ad409640298022006c07a8061013233bc39b802103aa00a45278a391d6a3f5c6e5909f204221cc1f781f31a5100a6008801b01ea018404c8cef0e6e00840ea881702e6391c96a8a25147658744c28c7b1c5e1ac4409802900cd05ce00880610132006c07a8cef03aa075c12787370042427c6e890ef097e160426188e3115623140bd8a3b2c3a05ca0ebc66719aa04e20eaca5714d243bc086c4550c0a2b82030c061021a004454f8ebf0cf1063e2e4826c821b018400d80110002063c0ea8031075a04320eac3bb013257e411881d703a908c63038737029a04e40d08a5c831f018400d801100020ec40c78031021b40449d58bc503c60304435810c831f) (ReplayFast.packedGroup 6 0xc49d5402780c2292200dcca50c8218f41be93a9054e0c92006c095027e16c2000c001004e006c213800d12b226a43dd865910ae0dc465b900d0cf6588460885a708ce461a013c01b0002003442b8959158619740af8427005e30f407e401b8002003442b801b19a61a0c34285fb1725006e000800d10ae00bc0c4801b0726009c01489b70c6626a400e8491013e41349008607003e034406780c900de198c01e806480df007467d802f109e10f4037403d8c0e33ec01e409f8002215c677846f1999019652e8b3514b500f634c81e110ca069480288b11142039200dc00d0052006c00089b71352180ca3f93ab07620dcc396888e803700040068857005e00a44d4801b0132009c4db86330312007401e884f109655d421e8c1119de2ee42c5806500df204c74785e315fa3b74037927714b901be0f0835b03a603a2032ca571542453c551403d8002003442b80291352006c4db93c508ee333418182c30cc600bc01386330312007404c80010922413467d86990326133426583b107ca105ca5d92b303c23dbc652886480530034000802920d601bc000800d005200f40c4801d0d363f9ca3f95f90c6a329401f812d00c901be000800d0bc200a2032ca9f1d1e285a01ec001001a00a4835801b8002334c42b8475109a16cc00d803d29661fd4515830324f6555c998403d8bc20002014c027001a00a401e8d2d000240342379356807b01bc00040298052181c0068029007a34b40c486b1030900f60008857005f310c60f93c52d9d00a60068189153e295c6d48aa0804f003400dc6f500010036006801c80231d142e480410a761d1c26f880f160a0ab2006c00d0022009c00d8001084e2a9c1089200804f000400d8011001a2a9c0139511018200a2013c01d002200346e28aaf14c2009c51b83870e6e006c553898b00022a6431a9201167a2a442f18cfb001213ac50f819b018a01b4435802f156a02b467280fb0f3219a40cc402f9572298450f819b018218d467d8a37155e1bec0178a73062641cc91581e103ba068cb17402f800206c4889906d08d61362013c0011f0a006e00e803d0036003400892dd005e26f45268001082e009c5538dc50c6a3a3c2f18a1f09be2fcc37b81b316c900f600e800d00222a9c526801b0c6a3294085401b803a006c07a800d007a2ae45268a61013200441858aa7131637149008635019239ec66d86ab19f6083a01ec027001a004400087a5007a4b7494f86331b8a178c26f8edb083626f42bd94990cba41b45d0403d807a03d401387a5001a2934530809900222a9c00084911b8a0074185898b007e480431a85e3019233ec0f084df19ce1bbc55a80a70ea22a442e484e30d3e03a41128864807b009c0068a61149a00445538a1f0c2a02da013c00d0022006c0138001007a36f496e403d804e253c00d4027801a2abc00d801d01ea0034526801114c20c2c04c8aa71316205c0138a371c8e07c46808333028e371454c8b3d18f6019a013c00d149a0044530830b01322a9c6e28a99240218d454880c903c233ec07a898b139e05bc3918ab4803700740068a1f149a00447478aa6801b000400d800d004e1c0410d40278036009c0068011007a0074000806500a338fc04a403d804e00040068031075a109c00d80111dbe18cc9d594e6801b007401380f5003600440008491007a391c00680510102027c0948001082e2fcc01781b3137a2d9494f86f709ee1972040cdbd14d101460068011007a391c02880811b72070a040c667190604bc52e405181320034008803d1c8e009c07a801b14ae25dc5518ef914860c2c6e88b73107601443388cdb1cf612fc07488e3024a04dc01f8b6504b64eaa006c03d003600340668667010202ac6558027015e03fa066c0111c8e009c0578a68801b004401e8e470036003404080ab0cce32ac09c8a5a81571e943a58f892cde541c3f284f7137a2cc2040c0ab0101003604c801b0f4a004401e8e4714ae290c4988a69061637445b9929f0b9a43bc25f84c3097a238c482800d0a361d2c55092a51d222ec2006c30b0022204c4bb801b27560034543403d804e006c0088001022200f473b899507622a8c2d78aa1166a3674a20403d8222009c000803d1792124407a8667139e033201ec0990222093c01380f50036004452b89771546290c1858051139e1d349d5803d1cf6336c5b9803f1ba243bc0ac41118222253c013411180361e9440181110cce006c3d28011275620ec3df877725da3b6c67381e302923c3a088c01b0f4a200c0088a4314ae0c2c4bb809900364eac543881316e637448778581098612f4472800d079a0582006c8a5007e0c2c3d283bb253e049431981b5001a178a04fc667013e2652066c83b013f1f443e7959f0c12326441f816b028a2192013c01d004e000404f951129d2269400d821b0416080c060839f15a20044066920128fe25dc5518a151df228b44988a690bca20ec31e963103ce37ca066c001084e1e9476f82911ec2378204fc01d0022044472380cd013e04a69b88db914d1027e0138001082e00bc13b82230022044472380cd15463be406d809f1906188c3c0876e8223007400d8027019a004400085af02222f249b2411180020e9420b8469134a00bc6bd8bb529423d6c14940cd803a006c3d2801128fe009c1a8800109220334723809f0cce))) (q (q (ReplayFast.packedGroup 6 0x4f4210dc00116d5084600095d8841f0004af4420b80025842103c001269d0806000964283e70004b2241f180024a720f3c0010e4d077600095b883b70004add41d7800255da0eac0012aa1073e00094da8387000497341c1800253aa0ddc00128ad06ce000945a836300049aa41a580024fda0d1c0012521068600089b4833f000495d419d80023a7a0ccc00126550616000932683030004963417380024ba20b0c0012555057e0008d3682b7000433041598002261a0aac001156d0536000885c8293000452f413f80022a0209bc001149504be0008862825b000450e412b80022aca088c001154903ee0008aba819b000454740c3800210da05bc0011559029e0008a3481370004538403587be3f5416989050069023e03f835e8107020c1fb85f481073a3439286c3174a43ac605886d072101f6000881318660c2c44c406780023d2c4c384911b7a297c18590ef130a2d7c2c08147077e17647d74059846a203202bc79b22c500de0008aad011e2ada017ca7914ae112c4df4021930a051c5af400780020084017800712f62ab46fc8a9f148a2aa430387db22da2bf440f8f3d1c2a06d41ef40359d822ec2003c081000d00860178021148a00045568df9153e181c6028a7b1e2659148b690e51e7a593c01a8aaf152a1a1c3f1840e806b427c93095690a6624f2010c001005e00d4003802114ee02641c9802b053e5912010c007005e00d401b80211fce273cade4037a756181c4e78110800f00040178035000e02641c98395129e2872003c001005e56ec5528987006a007481086070c6a480401f81a1167a33ec57e85e3000e27ac27585b9205a19f41f788ad122245da01ac0011496435c521402f800200bc01a8aad258a00da021c9cb077e2e945c2820d11861b3c81a822a806f189c54a4035805e1a240218abd006a00740c48a77223e000400e8ab315021b0c6758c331026026c538830b0c1e297c50e867b08fe03bc47d8cf6806b0004ab7803515be5bbc541403580022af4ab78a77175e40848278abb1566019c41d9287107a1b0c8ba8ba50896113c12a803500b2093c01b4043805e010c0c48a7700fa000400e95bb15022efc04d860f0c162874547867b0a2a27ccb5a8a5f06160b42021c02f0086015c03ec00115be06ec65f4057800200bc0218a770df6261c55d8a8120422efc94d805714be56a418585f729562df475984bf01160d0446386af0459015e000802f14ee56ec540807d156e2efc4c38689014e05a4547860b00ae304c041858c814f00040178a772b76261c2228a1d02d2253c547860b014d01f68bf807c808700043b1402f805e010c0008aad013f007431f881b288e37fa021c02f0312020442c9447000256ecaec80fb156d00be00084910d1202dc0178abd019a027c4bd8aad15122abc554860b29ba32ac8b6829f21ca3cf441e83df00c6108c25383bf02f221ec49788f3116e06a4055845f097214e4ab483530a561cbc021837f018502ae41e81790c1602247ea82d3101a2904387850b0c7e19ca04fc001005e02dc055809e819b00040178abd016e1244344851b019a027c4bd8aad155e2aa414f916d21ca3cf4a6e8b4b077e20ec0bc88ed01a2117c25c85392ad21c3c4068ff904420c02068c0891faa0672066c001005e02dc055c09907260e544a7957c813f000455e8491175e019c010829f0c1e55fcabe8dbd2aee0334185916d204a02aca5590870f2a3cf41df8a030426201a033c001157a2ebc8278abb15664a1c41e934f10761b0c67591c902f2166c22b8d811d6a2ef2017c0010d1212440178aaf155a019c05b8a8922da43944bd8f3d077e22cc0d4829f14d6027c52c8dd1295655a45b9801c813f00ac6de8a2f0c1a285a017c067016e027c04c8393188e253c91e802e813f019c05b809f01020004547860b0256007204fd5bd013e008414f923d1b7a4fe204fc0012b7a40840a98a8f2d2a311c305809e80cf000405b80d100ce2ab4557812d14b245b40008aad12f6439479e8dd129560efcab48213107619bc00e412d80022ab400e816925764552068c099139a0e4a033c0b7025a183c00e812f223e000428d89871576297c18589cf102628d49918961205a1abc6808c7b01a2019a097c00102d2491495d8fe71af2176c7f9412d816e0074096812b07660082095c001165e00fc59e95bb1576297c0958b73055e52ac1858cd5065212fc4098c3119c504b6000801d02d2491495d8fe722aa068455b40b780021f52040c4bb197d01560408a148043409402a8021016d0156408805482535704a3f41259ad61a7a088c977015628b202ac6c90d8e01540c0410b800229c40158a5e81fb3ef44a7804e81f7000400e881303420c2c3078a5f24aa2872072d1050039033655a86c3204240948b6881306160c445308b0f129e410437340b7a04202da01bc0010d86261c51a9323006d018650c860f00c102de812916d1c1902be8d291e7068102b679a883e81571cfc0f89021204a45b48768c7b06822c3c88540a780022ab454796952042027e0008a352646254c7148b23190a1394816857305562dd2037c4ef1039019631f8ca480c3033c840801c807b37fc20a402f807a37fc0178a1b19022842017cdff072a2074201802f2c9d00f60008a1d2d2a3efa017c0cf0bce30c44098b99061e0c445874029a8fe) (ReplayFast.packedGroup 6 0x15c40d881f0f3a1e1420283f3049904c63eb834b05a1040e127802101663ab4248827f02623c3c5648a43148e28e4a3e8a0910762d2c22e845b0cd612fc2618877120a063c136804717621a4c1ac8102826309fc127802101663ab4248813112ee3a44550961314ae20ec5a5830b02f2116c6e390e500b21e6c02b935c826309fc12780b3092204c41dd82051baa439484f80b914b637446e6833681731cac3e48b4b0172396422d8058826309fc127820505ee0a7c536872b0f9201ac6ea90e51cb20162059c0210166007405e84750262065406dc63f01b5065600e86391036207c3c083e5057e053c6c1819504c20d14b7242bf803a18e440f83f3060506b61d28c7d029e11d415f93c5241d04c600383a501b202ce13f80b301ff3c3c39e40b38166391c010827f06a2124407f89771d222a84b098a2d142a20ec5a5817921ca00745b98dd3177a3f54169874901a103fe05980211c8e053413f8351092200d407f9067058100d639587c9169620ec336866b21ca375472c92e3006a2ef205cd09f0e561f246558e590cda063c1df8bbd12060b4c5d840b384fe02cc1978aa081670d44010849104ce286430a829f05a900860d681370262052418580b9072604ac1b3924f000e029c9548155004a08841af931302ea1cac088815901ea124401083bb08f20cf41f28d85066a02cc24b8f98804300740ba813702920c2c00386d702b203d404d8e650c0e0da431d802107e233ec0f28335016603a21b4c45102b21d7c1b486370a96220a1b4c45102b23cac1df89e91942114a1b3c1370726001c053812b25520554012830b04420d7c06e931302ea1cac088815904fe09e46018dd11076361464f870f0b02198c36685010d561804059861d16be1d5c73743559b7a05ca0d6c0b901ea12440988e23035a20dc00e80bd06aa25dc550961314ae28b495280571ce20c2c989829f1b8e493c211806306be23cc4858175067a118c38780891b563e5c28483618a4220321aac0b90262124407a81ad017a0c0600e8639103e0fcc202881b0f3a1e1402b8607040a093667d824c835b388c723827f035a290c4bb8e911542584c52b8a2d254a20ec5a5830b1ce205e422d8dc70e1e0834446805704a906b6180895f1e1e2b245238a39144220ec5a582210cda19ac22d84c30b0224147c98e59035a2ec41df85c90693193c684881e8603388c1808a5b14620c2c6e88dc71ce2373484f83379f622642180c72b0f922d2c41d866d0cd637548728e59035a081401a8868835b19ac33687c90c221a3c66e826d09862ef41108905176104c6b668dbd04fe02e4a728f1b169502e64a78099035a02f405c81490222181c095801d0616493c0ac80f50c6a2bf44098cfb03c204c205cc1ad017a00744a78099000e02e44bb8aa114ae015c1858dc721ca0f7c18083338c7e2bf40da43018616371c00e805712ee439403188ff07be1b5c305863f0d0203240da40b981720eec0d680bd003a253c31c8607040a374c6ba84fb103e36b467d879b049b018c2538917115e480470a85e31b2e05be76e8556817306b405e894f01ea40c467780bd003a026431c8607040a0c0414f8dd309f636b45278a6d03c233ec3cd924f00c60efc48b858102de155c80280b90c5d06b64a7824f092209fc0d6815904f204dc088812b02921cac5a5830b08ba116c41d866b0b0209b46c2868b0d1e2bf440986cd0d5506b624880f5129e0ccc1dd827f000e093c0d6895f1e1e2b245218a471076181c5a58e5904da063c2db868b147e093440d881f09be26bc0a385ea835b124407a894f0666053413f80990762093c0d689771d222a84b098a5716960c2c22d843d1b8e439402c855f1b1e15b202cc3bf140601620d6c94f04fe181c102824f01ea12440d695f71baa439484f833714b637446e688650532264219bc7c9169632ac72c818f0856294a0d6c6071baa081400380f509221d44024861d035a192440f926108063cf44348d6b05861a7c00b85b72c050cce13f83370666066419fcb4b02550cde5238a391d2628ea199d03119de09fc04c833305ee0a7c1028a6d0e561f245a58dc71cb243942154333853e5872198ca6b1afa29a2197cb4b065310f4a22423384661192192cf811b9633f2188ce8f02590c2614f8a6c860706846528a0c860342441b542f7949e0a7c51c42f581e211f41b742f3815e16042b8856711563bca172c065143d0b8e5cc89ae85bf3a6405342dd966a05520d4c8b303510b66299871a85ab0b5400e42d788d2511216ac6670c721fcc5ad4091947a290c09b8a3b26c602449c642d19aea18e40f08790859711a41ed42c5988616749e4920904010b062348dbd246a0f6c6bd82db09950afea4984712ac500060009006857b00044b942b780021182122c00104890ad60008c648567000453342b18002519a151c0012afd0a4e0008596851300049994287800251aa0f7c00103dd054e0008152829f00040a740938002024a12cc00104b10a160008874850700048904281800255b213fc0010ac509f60008aee84f700049cd42798002413a139c001243109c6000957c84d3000424c41bf800206fa131c001212d097e0008f6884bb0004ab3424780025caa121c0012b51090600096ee847700049ed423580025a42118c0012d3108b600096948457000489e42238002)) (q (ReplayFast.packedGroup 6 0x537c1a480e88097012c013827f0922032cb1492e301b6034452b8a87142a28b46e4821f03521832068c0d11ba252ac0c340d1a13e43945058a2301a2294a06dc04b0206036c00e41038096032c7008351004e391c13f849105a903462e48f4b030e19b444440cb8096008400380271c8e053413f874b1ea214543df871d107a0bac21e818b076a43143838d7b07c60c0a025c0271c8e09fc07a8021000e12440258b61016658a487280d114ae288c52985c9064206447a58179030d02ce00e805584b61e048aa404b81ea00842488dbd00aa28944b387450316299499685c915263d2c3368186804f09fc010804b06ee0264015894f248a311c4c0947b2b7a009c0cf82bd21c24b2c99f864d213e1c4c6f9404b849e008413f8491000e16bc025895f148628e46e6909f1ba212fc46a88d31476273c51f85c90e8602243df8f0d05c23bc2025c27f0096008400385af16c24394081830b1ba252ac0c38a15019602ca0c3d0e51baa03a684f80e882070a7c01085af0922295c505861505a9012e13f8021139e001c2d7849116c243940258743150e294c84f8dd51b9a0abc074c5811f620efa025d0e516c2273c07a824f00960346a5582af1b9202ce00e807f96e6015c6d7404b94ae294c2e4832104da0642010c02101d24c3c02580d1014e04ac09b80b3025a1cac0ac827901f620ec41e817900fe040c0a4407f872a0c2c110820d00fe3dfa081c04b01f604ac09b80b3025a0e5413c883d0e5620ec0bc80e90776034405380070dae0084344849106a200747fc8bbd1faa3a6c16982570ada0aa4126860f007d03a602580d1026e026c0b9830d01d10346068824f009604ac09b80b30e5600843448491261e09e407d810302920abc6c28149107a04dc096883b02f2001c36b815904ba4ea400d82a704aa07dc5c288bd11b20222081d30f020603ea068c04b026e026c18680d101d3012c0958021288e0b72068c04b04f203ec41e8103033102ce01080d1261e0344025813701660e4c053812b0e56008413c80fb1076198c30d8dbd029208846d88f7e81a3012c05980a7025600840b9894702924aa4a23815481670084068930f009603ec13c800701ea04ac395813702b200844a7809902922d2c41d830b02f2116c6c280b3019a182c00e924f16e600fc0748d5501510346025809b004206e4025812b0c36253c0a48e9301f62164068867b0592175a068c3b10981012e02580d1013211a46de94450209034606881b682eb241c31581270bf1040e194883c81a3012c068839300960b5c04c40d1809602641c9894f056902261528fe91019012e01086890922040c025895f124a2b245238a4d1e1e00145a5883b02f2007402b8b73011228e4035858111c2463c06883bf193e1914366881f0aae1582068c06b097e246446a858111c2130c02b8005030e3fa4322880d103e172c09e83530c5e003c2ab408996e6015c5a583bb09220d446de8bbd1412089474d860f0c7e42043ce8b990bc6031460340618f92085c41d404b80420074025806114b6040c9878ab50616015c5b98dc721ca3744a55899080970084081930f003a01841dd868909221cac02b90e51ba6012c0688a372cf2262c5308221077e0c2c1ad88ed120605d4231833d011236ac7cb870f06c22ec2068cdd321ca015c3e48b73107619c4068830b00d62d3c6d740d192c6288c1df80ab91da0652025cdd321ca015c98780070dae093c055898b14c20f7c185924f0096287c0598a910c160cca025c30b077e1cac113804a8157093c6e990e50e56015c1dd86d70d1212443e48b4b16e620ec338826112c62ef41df80d1124e02aa130d0e504c1024e5a5872b0f9220ec0bc90e51e7a45b4049830b08b62d3c12a8761030d09861858b4f030d024e4b1821f042d01860818dbd00c2040c6de8021000e024c1a883bb0dae1a2424890e505ae00746e9805705ca093639587c916963fe441d8671177a08941698a4110221b345a7834111be06540258a06843f439479e916d077d085e0bc88ed124e0bc422f4103820606de0108925149a257c2e741038042040c14f90e5177229b4512801d1ba6015c1df81b719de293c5d182212626511c7bf8a7302ea3fe435141b78e56015c1a088cb077e23b4344849106a2065453988592e6611d433d8851122a1efc3c28af1207656120cac72b0f922d2c41d867108be337410f80d11f2e148438741038042093c00e8103061233bc248872b00ae371c14f90e51772293c0c38a73288e24543eb87850f822f8a0c3c72b0f92374402c4103803a0084184824f09221cac02b829f21ca374c5dc832f14e62164b9984750cf6214448a87bf242a3c945784093ae66024a059c3b103721d4419c864a811f09cc6c48025042d012e21183df117e0932010c08f026e0084096804b0221023e010849101663ab4081808f148625dc550961314ae28b49528a1506160a7c73893131b8e0d7c07080df067a327c6c286cd0cfa0f7c3cd881b0ad64792047c103004202cc756819512be061c5238a39141229345108cab036e0884336866b1022023a0cac0b30601040e01080b31d5a001c36b824f0206007405e819512ee2a84b098a57142a015c185924f1b8e439421183df077e22fc113824d83ee33fc33e4227844e36141af80e1199506560598607040a040c00e8639017a) (q (ReplayFast.packedGroup 6 0x2792030ceb3007e204425a404382f2056403183bf111a24e42c08cbb0f46328201ac02114ee0d4401a802112be2b245238a3d1e1e471c5a5844d1e7a46940214035805e008401a90e500c225fc53e8a31137e0ff4abd8f3d043e0bfc3a289cb04262e144064061a1ca1f243958b4b00ca0ff46028add16aa15cc4e591a5170a2e9481a806080cb0084872896106a21a244b58a2722da087c055801c806b093c00386d7005e0084872803512fe29f41fe8f3d234a253c07b83df14320c3c45e81f7014100d6872824f06a21a243958b4b129e00d41fe8c0515ba2d542b989cb234a2e94030cb39205900d65a58021053e25ac507821f00ca0182017c27f006a00bc033c02104860cfa017c27f004229dc01a804121ca2d849ee802f1baa19b40748dd125362942020c021148e5cbc5a5403580ce008453b827f28fe4b8c0488035026e04fc088824704f2470c94d903522e21ac47d2875e806b093c010947f00820eec9718cbd0e6600d45218a3d15e60a6460191c713962d2a01ac021077229dc9718351252a43943e48b4b19561e6c21e836d042a290438788111b8e223494d803514f10246a3f802114ee4b8c13f8091026e04fc088812b048e09e409691c32536300c13195610e561ac425f80e710ee2b640234091804201041dd92e3197a02445648a43147a3c3c504918f1cb24a6c2ba4091804229dc971929521ca1cac3cd809114f2285449a89d310222e92048cb4b195605e48728dd501724a6c0c340898f0a2a8a033c08901ea008453b827f0122056409b813f022204ac13c80a70e562d2c41d860701ce1134227866b0b0212fc358925f00cd024607f8091004229dc94a90e50f3602644bb8a791d2240d441d859113a5026633c802121ee3b0a048c021144e43dc5164089804209fc869843d107a09e47488ec321ee3c3a020c021008201ee0d9812a8083008453b8091053e5804534402788263792010c041004e32dc0104041811204dc0208099015a0e4a033c9ff05f60efa020c089020a029c07d813702b201040a4830b2956374400e8b7300ce04b412e860f13ca07b40f2803f1dba02a2033c089020a029c07d80410292374409b94ab0e8a00745b9858112c205cc010800702b2009c0dc861b01960334027860b1b4600fc1df82fb03da019c5af82ad04ae16dc0608523042a045c66c92932bc901060108089020a029c09b8173000e009c03d8469025a062c06686170082277c06e8fcc820b00840818006817b11641c84089804e00840448099015a0e4c082807b2cd102b601085af000d0226044801d015a2934504895f092202f2056c01d011202b4172815b02130c2c6e390e516c204220adc065141504660ff8094811300840038027092206e400e80cb0112257c5268a3f00ae26cc31f91550c4e182c0b140898042009c00381b901960074056808913162a44530830b00ae371c14f90e500c6129c48b88af0c7e182c2f18c010bca3b746cb80dbad462cda044c021004e001c0dc80cb01b6258402b8b7321ca374c5b0808902133744a55807e8113374c5b090e5094e22bc031891714a6182c31f86270bca178c60080888197186c06540db81f2036a081c9cf0d4903e631f8b732302087c6e894ab0b01036e4e783b10c36294c31f860b0bca300440d80c114ba1e0408490ab065503463058a5281974bf43a58f510a2a1ef412d90ab2b1613dc0ea815b06ad02b60108007004e124403d80ad1412257c526801d017b26cc02b862705c64552056c021004e001c03d801d00ca255c50f829f16e618fc02b881f1036101420187850316018c253923d122e22bc84085e30113365c193816e80f716bc0c58fde804f00740138137022201ec18840859b9e42c203dc085003a009c09b807b02920c2c0108099000e04440ac849101ea012c066861104be1d0c31a8da3007e33ec34f81e1159d021613f8027026e01ec0a4830b0042026400381110df612440428287025a427c6e88dcd098612fc48288d5015a033412f87431d423a0405380890f7e499c10a8f7f06b603e40c78608815b04b413f8007026e0524185874b1ea214544e787bf1f0e1c7405381731f1620f40ef8da0810b09fc010807b004e0524088849101ea0214066801d0cce3264304863b0231021613f8111139e0074723813880f700842708027022204dc03d812d04fe427c0108395000e0a1c37d85af014e1d140c580cd04be010466e8ea1121612f433680ac80f700842708027129e0d52013c027017a01ec00e808500ca2852042c0d100f6008401380bd0196380400e8e8f0109032e059800680f7008406880cb01ea009c05e801d2756081414f8dd321ca021452b830b00ae0d0484088130c7e22a46cb82f91036151c03d8aa2810b02f4872801d1ba60a7c1028021092218e46ba8dad0f360efc06d82c3010a4f146b5869f0b9239743438a6481b718e467d8581013a1a6495089f902d6346452940d18042138401340cb804e0084003804b8e9602547a885150c3a2fec3f693c52de9009e0138e47009602641c994270209012e0138e4704fe0084025895f148628ec5108745213e032c50480d1147e172402094df1e96346c444866d01d10346003874b1ea214543df871d0c9220f4175881f087a0f940c5914c8197290c4af8021000e36f40598a39147e37446e686110b92) (ReplayFast.packedGroup 6 0x3fb403e4035800e0e7ca7c913f068e03040bf90810c1e2832017c7c9231d00860108035005e383c01f8aa916962aba01fc021006a00bc707803f156a29cc5418a610d861c941f683130c4e466c4b2943f18c20f3c1e888d1170500fe0108035005e383c151803f12fe019c53e403f804200d401782a31c1e1c945d78e8d007e0c94030806714a100d6010812b013602dca698148805f00840178689006a2aa45578a6b12f6296401f806188aa0c4c0328cd4806b008401a802f0d120084030897f14da26cc5368a5b08aa0c4c0878065a10e2df40324061a1d6020c3928baf00c1020e3618725287e2ebc248802100f6007403ec0130c4e2784840407b800e4fe43078031141900be0038021005200bc5548aaf153e29ac4bd8c72805f00840178035956a29cca698a60805f008401a8a6d1542296c74686491f0237348b28ec7062600ba01ac0210d861c944cc8e4d287e2e941518035064a295c93a831300cb43bc12a4021804203ec03d8007016e04ac07d827902f50086010806515522abc9948b4a80cb00840328a73150612ec5b34065804201944bf8a6d14fa4dbc033c3ed16ce466c3288e8d176e33c4abd8f49093901963928baf00c2008436187251c9a50fc5d790eb14c602bc00e4021800e00843448abd00ca2aa45578a6b12f61f7ca6e89b3169620ec21e845922361bf2032c06514da2ad44bf832c80cb1c945d7806714e61e54361872528120192033c725175e018415140658e4a1b0ca1f881d19860fdc0334021804204ac07d8267022100860109179175e01f403293011b6e1b0c177879f0f4239345d2806105de29a40d08a632c3a271c622407d802600848bc8baf092201f45578a9f1bf2181c16c407d802600848bc8baf00fa2ad45538a731b8a28dc26d85a30d8650247c084a7113e48ac40985e50bc60c6c1c080d280fb00848bc8baf054601840d8406789d614d2010c02105de1e54980406595421924a194021800e124403295c5025209d4971806700420072033c7251542305432486df0bc5019613f8baf0546070463981b080c3020c00e403f817a020c7fc8a59269a0c4c22a8c270c0a493c254403581062a84333810e805f421c4c8402180262abc54f8dfb003718e41734013863e001e0038189149a008451e929b026e257c8d2801d2032189c1ff807e800f00d40178065006a018400e803f02920c2c010813f02b229dc00386d710263acc00d80cd1b46019c3b2834100fa1b4466d82f90bf22d7c00987c50b7e40d2009c3410026038c478407d82b20efc49d824f004204fc01786fb1e5642740ee8d230b261f82033c02f000e00d408180a68037008453b8035027e00fc0a4830b1d66018407d801d102600bc0ac80070dae1d2c28a804b164a1c74096825d02aa085465281cd0da23dfc31e801b01be2d8a030c035005e0184032c7450e86029c4e780cc80c300d401f8149004204fc225830b005e056453b80071d663324a55883d0bee1efc10982151ea20efc38f80cd09da1714280860b0a4900fe01a802f00c200fc27080fa80c31d143a180a7248a033201fc351006a008409f815914ee001c01786fb2536019403080a705fe00745b99019097e16042618877118a3984033803f00fa0fe41df8da30c7a3294022407d804229dc00e8035027e406494d8b73097e21dc1a8802f000e019403080a705fe1bec26188c51cc2019c01f88b1094a062c0668775270d019e305860f00890196010813f005e026c0e18f0519e100d6072803480c3571c5668d4d1e71010e94d807e806b00840178a77000e0a7c531803514a2007411a810910363004541878114fe329c20487e3050a36cc2d493c8806b008414f8a63003a08d4313881b18020f943c08a7f005e008427080b4805f00bc0108035157e001c033812b0e5601840a18043004a1b5c0a4830b166a493c40980650d9e0c2c3958159130a21e419a80c90d562bec665965880cf018401780e5028501860108035157e001c36b802f0286007409f8a7d12d6294418580571b8e43941ef88fd046a0ccc0da860b01921a02020c12f058900d6017804102561cac01a81430086001c012806100cb0f941f38479013501860178021008204ac3958143008634bc097867b000e018404d847f19ee023cb72834501e20854520870f1022140485980970c3604b2030c021005e0104095872b006a050c00e80430eb6056453b80070dae0c346198c2f167e493c8598335025a03244a782df15f5010e095802f028609cc111821b0e0a01f2020c02f0286039401ac02f0042050c09f829f14c6053c00e82350a0d00be0108035157e001c36b802f01f6293455a898b1506298439583fd061621e440f89851b8e439456e909b0f36010c1ef83bf1b0a22f42c081f704425c6c81a402f806a00bc344804100ce019401a8067008201841fe8021157e1f2439591c7169620ec40f844b089a1944329896307be0efc4468add117a14e438490350db640b2032c021157e29f4528829f01f2024a030c97f13f6296a01ac021006a03ec5268a8307fa366440f404391ee39b40a283be806b00bc00386d7006a04ac13c883b1696198c21e872b0d12010c09680ef0c360dd479086008087008409f813705662d2c22681790e56183c067806100ca010c17e83f908720aa419d40658c1e05e461d88050ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e404b8149033a0c4c3a88b3502aa009481b4097800e04fc096812b0c1e146c39581590d12076405382ff012e09cc0aa8223206a58cc1174097800e19ec30c8025012a080caf186f109be14bc29b85e30bce025c31980c101e21ae490d8c3c8173004c00e812b0e56056405b81ef0d862cf491580731026330c7ec831b018d027e003812b288e09cc0aa8b350626052477e821a80a7001c010802d013204ac04d8053013e02b40678149033a0c4c1d78b3502aa4fb4b1b818109f102b6009812b016e08b40f780731985027e003802d00420264095809b00a602b40a48313033a262440986c3016d026600380cb013202e400e80f500ae027c31f862723023004a19881b0556033c11580e31d162d9c57a831307be29d448681b50c162f942f240e38026189c31f881b0556298c9fc91a50bca129c031889f122e2f9406940cf800e253c3ab867e817302e400380cb8132027c00e863f0c4e06ec1f2860f05d902e6003809f131203d428d80990dae008400e80ad01723eb431f91811d0a3cf43138e8b286629441f28063062630f447f80c10d0102e604c8a6d12ce298c5278a250e56469479e8c8f044248e41df91be813300b401094470042027c05c8099003a032c02b8fad0c7e46047458c0107be286c5588a5d062602fc0da40cb803a456453740b9804200b4029c053015306e442c867b0c36119ca9185d6814318fc3ce881a813f007487d802d013e0082029c007001209d44a3402d80420074016805302b2026c088812d050e028409f82470c6a3f6c0cd8cfb0d3e3f0c76440a1825604440ac801d0c6a0adc2f18cfb018a028404c81490626493c0da81e10156114426140a1800e04ac0ac80b703de0a0c91584eb205e1aac10a89030a12350a029c007005a007405c8053019618e4a3f82ef0f02028410488030dee137c66c80ce8143008400e80cb0c7202e49c482ef0f022d04054812f014234bc42f822b0f7e4824751843d0401032e05c812f004229e4534897707da26c452b8dbb1a5e2a8a05cc02d003a02e497180cb154229a450a8a871f5a18fc5cc8cd9020e1b3c5b640cb800e02e402980cb01c31d5c04840cb800e00745a080e100a502e60038053005a008400e947f22aa4b8c05c8aa114d228547d68af50f361e145cc8627210224341ef83e501822f9489f9531036902e628d86d70922007431c8b41055603947c0809911a61e6c48083bf07be23f4065872b0171032e52d83130bc63b7427a40b999f6170c2f1901f27d213d204cc007073e0362029c02d003a0cc455e8baf28fe06c48aa8dff0eb601e431c8f8116820aac84085e30ae20d041ef890d17ca06d418c8b4d0786134c8f9402d8042007401681590256044439580b9027e04bc04c80cb019a014c3df8273004a217a065c0071312024c0ce4099805a02e409f812b0e5604440ac8021003a02dc04c80cd04be34ac34e40998132026a05cc007005a04ac3958111013603d4010801d0922181c31a82b70bc633ec05c80930292002418980cd03c2097c34f80850282219205cc22d013302b40f7402d800e008404c80b90196038cafb8757275653c4177878101264eecab28bb3005a1ea4182829081c7032c09780b90132008400e82ef0f02024cab286392712001c30e885f2dca025407682032bc6025c29786f0819702e404c80cb0eae038a073c69f0cd235aa072c9671e7a01f2071c007075a5c72065c0070172008404980088173004c04c8021003a45e419890fb015e03249d5915500e6032a057c007015a002204cc007003a02bc05c90fb04124eac177878101321bda05cc007015e007405c820922aa1e0437b84df000e00749d591550f02082443e80ce81c30f944ec40cfa7ae3b3a05cc0af2bee008400e80b906624eac8aa80c9019701e45d7801d0c722d047c083f5195a2a642f18107193217241df8a591022021404e40c9951235f454340b9800e0ebc23a8b9f1eb600e2057c007003a09d44c490fa815b16ec00340ab86262e0c1ae80e1063902a6149801c814328947428a26812353c404a402d803a0a4c01680a12772207c5b38f81045634f40488a74814318e4089402d94c6293c5378a6914ca0ea43eb802d0f2618e45a0834b1f72206204cc4df20bd024e2aa800681230c4c098408f94d62b4c52c40218042023c09581b301f5023e010801d011e0074048897f136629b2048c01d004202449c789670e562d2c02b91c7089a02ba048ca6312d626ca047ca731d0a2a0a038cbdf011900d63078a188043001c0108035025603ec00e8279169626540cc8071022100d601a8ab5131629cc00e827f00ae3eb4047875b0c7e2bd43138e8b121a0f941ef809114c20c4c9278813036a1b3c09381752d4647ca048c007227e0304840860f00ce287a047cab525be2ae490f881d2b0a1b2c1e088128107001c88189d880f7001c0dc83ad0c36047201fca5712c6006a01ac035003a02f401f934b0cde01d41899087021a12fc44b8af480eb258c4d9403f800e008401a801d007e01c61cf846d00cf001c8fa80fc807f0534032843d007e11549a5866714ad00fe003839f007e3c0403a86fd1cd22d640788d41037a08249774065907a2d6c7484061a8fe420201fc007073e01c4212945929f254a200dc013003500d64b384910042007431f862722aa0f94155803500f6) (ReplayFast.packedGroup 6 0x2c01480c681ff001c0058491000600c407880290131002e003801b04fe002c6b1401b84fe000c07f801b006e14cc9a5410383ae0e24138401b800e006c10480ff00060ddc6a0401b81fe040c248827f03823804afb8baf00360072081c00706f609fc0e08abd175e0a8c6e5851b06a2093c23880110b1606c43ef84bd1216040c05b8279040e1b0c6b2901f07aa1b9a081cdcb1f21006e333801b056103fe003894f0052124413f809901fb04ac0cc826281f30e2452940f7814e0e1c0a440f182920e2409640e3a3ae001a070c0a7073a04b2068d439070a034206fc13f070a052200ac0151505037650b839b14f502fe4118a82817328641cd8a7c815b04fc1cc80a6813b001c001843306ee05fc404801c812f28bc1ce8a16810b28641c48a5a80ef000c1bb80671dc6001a02dca0d0712293a02aca2d070e295a01bca5707122852010ca2d073a2852008c0072ac62be2006c0070e9a0632001c0370dae003400e8003013605640108055019a13840a483130e86016c0538da3002204fc0af828905fe272410e8bef094642bc1f48bfd2cc216043e285bf1e56348a008c01d019a182c27081490626124465b874302b2044412f82b70c6a02140f0869f19f60504008886480b7001c02a802120ee00da02ac007004200dc006801d0006026c0ac805500961d2c28a8f5113de0554096871d0f7e052410a831319b639ec05f86ab02be2e0c5a38453014e2f4c2a887452c621e046508890806f0084001800d006e016c066809b09c205241898077027e057c14484e1029202dc09f8215062600740ac86fb102648ac10886c7027610c41f583e90a0238741ef8b4318a901de40980b704224f0c141405b8c16033201bc003016e026c010800d09c20524189805b00ee025c01b4077800e000c0108009025a145404d8149062602dc00e8159102648ac10886c727861f8c77f899302220854862854721b22e0c3bc80df08a20a042be888500ee027414b889080b71d3c59280379bfa0552006c0030136008407d800d006e016c0a48199003a03ec0098b7d1fae02f441e87bf0b022d6c0668c271ca227c410a850124ce029c0278219015a04fc17f85771cd60fa44fe40ad800e0374088874302b201ec0968ae901be33d427186aa80b7001c01b8003001a033407d809b00421bec1a88115014e007402d813f030a0bfc3a18fd716fa02f45ad808b118e53d42bb405b800e045407d805b0017489c005405b800e0e7c5ac86fd186a037410a81bf18a2091201bc003001a03ec04d8021016e3f5c01b814903320c4c57090ef16fa1efc04588c70a3d00de003800301f6026c0108037027e33c43df805a806f000c07d803701720082016c0070742253c02681fd0129003600180fb00420034016819917863d42016c0210316003600180fb01360084016801d000603ec04d8021015a003409f91d302d20442006c007073e0032056c0b702aa084413e896d1be500b60a48ae1184e1efc0f54003800600b401080ad003a45543c084e101920382056c0ad003a189c9de8007004200b4001801d0c7e206c05687812cae1e6c9c4875b0c4e0aac8c089b301e2038a048c091000d03c605689b314c6289494d82ff2066039680c807e815b02b4001802d0042039400e93c322aa03860038013003a1e04270879b25c24c5c0659657062618fc40f82ab07ee1e1454689831466241c1ef90811d9e243444e88130bc62f940f184e301c103962148491005a007431f862710360aac0728785000e004c01680030042595c745863f1036189c15591810f36241c4d9890d07be28dc548889d0c1633648408ecf09c6041c5f281e301c3038433e40e5a7f20392070c1d3046d032e3c292c8815b001c2488021000600b49d580ad003a18fc8aa881f0f021384155965701ca0fdc06480890f364c5c18981e10196225c6d68cfb151a004451940cb9b5a260c72e8124819304cc00340c789220262056c02d09224eac04cc01d165e0262001c03d000643ec00e409fa7f22994a878a6a80a72d148704003805a008400e80ad0eb202e400187e300a61c62001c02101720074001809e8173001c1cf8156815b008401695bd003a093c62380ab00061f8c9e180c9275618fc8aa8815103e01e41898e8b058e368c1558cfb0cd22a642e480852ad1000e00e8003132d02ae66f8013103620740a595bd14ca29ac79e84f109dd0156003874b0fc61ea46f58ef70e2e094c28989c0805b007401080550059025e3f1851509c22fdc6da8eff132604bc862867b0ef2362c2be8182805b007487d802d01660082016c021005a138400e8515139e18b400e87e30862014e8aa90c50f6900b62148007004200b40298ae9003a18fcb2785e309be59ba029c053003a025c00380210a2a02ac3a586f104061b82055c9970042027c4f88074813f337c8aa409984fe006c4d98a68812f273c010400380ea26cc0018e5080a7001c010802d09220e7c57492e3003a014c3a5971c80a700840b4827f22aa006c03c402d800e008401883ad005a00f4003874b2cde429c378402d801a008604c8053025a04ac04d8159005a008400e8097019a027c09f8da303d202b40a48289062602fc92781b501560f7c8b587aa815b001c05681d901c1025e003809900a604b404d812b005a1a24010801d0a36027c09f860f03d2)) (q (ReplayFast.packedGroup 6 0xeec088814d027200540a44011800e0eb42088b5d08de43045a882db069e131406a89aa8013001c005800309220044916803100110046003800b000612440a680150062004400e4015800e0eb42088469098e0b6c165400b800e000c2088275001602dc0668021003a11bc00a803e8043001c001827500160334305822d016e0564ade824f075a104424883bb01f600746d1823126b203041a781e303ce3b1427286fb02161e645ee8dd100b224043e787fb0a1e344a00ac8590e75004631f800307764eac8aa8cbf0f361e744bd807c8017001c13a84910013007431f80090c165732004c63f00060eec65f85e312f62a2427680a100f9000e003800306ee0024005843323de0044a6394f902ba030c15c82330129004600880030012002c04080dc8023002c0048003027e0e6c096400b8016000c004801506ee004406c8ac6802b001c0088009000608244c4801501be0334a6381a50c1617ca00ac0070022262410480150042001c00e863f00060ddc40f83e522ce0d3a010c00901a2000a00ac007001200bc008c009003a000c00890fb01590046004801d0006253c06f911f295900260018377001600440048e1b01b2001c00580110006002470d847501c20ddc00a88592e6630e40cf8dd8802b000c0088009012e038400e8d7d00410026008800b000600b4004809301ed0026003802d0022002c00e800306ee005400480370c7e00f442c81b919b2207c26f83e505765c2c37b403d800e000c0088015001200dc305801d0c7e4f7c07a849100aa336495085c922aa207c6d180230cd21e741fb8124805b001c008800b000600b47a080f6805b0044005801d000600b44a3863f197e56da016c00b01ea1244057803c8023000c008802d01e20134003801d0e2a2762026c003005a0044978801d223e03c2016c0070016007413a802d00b6013406680a9000e182c1048111056e18d406085e326163b3c26f87810f4e31ac67c8272809b001c13a800b0152013202dc007041209d43908b1c809b001c00e863f04ea4eac016881f07ca459c942402d800e09d4005801d005a02dc06680a9007f2a64088402d800e09d407a8491001600b465b803d803a4eac0f9863f22aa32fc3cd879d00f225ec54485c925423a2c073402d800e09d4008800b0152007404f93ab0c7e18b48aa8cbf0eb61e6c3ce8079155229644bd8a89011e048c46986cd19f65c12008c00700060ddc00a918b000e002c8f48abd205e085423a8d67278a0044907802d016e04ac13991ba805b002c6b3847500224f14907803c802b001c7a0800b8006002c00a8433158e038c001800b002a02b404e8ac6802b001c005800306ee00548f780bf005a0824a6394f9022a06040ae80b901860ae401f804d2bee13e413593ed042a314c8f6403f800e000c005801523de0dec016c003001600548f7802d000e000c005801523de00fc6b1921728264c64321403f817e09041cd8270802b001c0018377002a4464001800b129e037c04094ac802b000c005894f002a383c3e983852676296a017c209131253e40d281810e61006e3959210801b11b4003400b800e000c1bb801b08da002c001800d27be3a0c017801c806f28a41c38a52805f03dc03a89b3070e256a006c0e300ce006c005800306ee09fc0038e67191203bc6a78e410cfe10f400691cc8037002c001801b01c2020404b401b800e002c01b80310eb2013c00180f71d064f7c1bb802f003606e430d807b023e0254076801d007e145c38b87bf15c201d201fc007002e565cad28e130686131201bc067003500be003801b0d12002c00182a300ce345474180f703ae08ec1c380368037002c248800300360384a3f8098803709fc00584910006006c9d5802f01ee015401f801c805f006c005875904fe000c1bb8e67087a20f43df802f244e1c5a017c27f00060ddc733843d00ca007200dc00704fe000c1bb80311cce03bc6a7843d001b2e0409a400b8922000c127800b0d1200bc00d806f1f9203c402d800d25e201dc3ca8cbf0e6e146c40e86530ca20fd48708fd714060efc403880f12361f3c2e54077802603c4ade92f10f2a32fc40e86530ca213bc27880f9092901be0038275005e006c006806f02b2026c07d8149033202dc11680cd0626182c41f8dd116fa007405e8da3226a4d6425f862506820f5c14e8d5e80df001c13a802f20ee001c0098275049e56f40378a73155e535c3ca881d197e0fdc32884ee80df001c13a95bd049e02ac029832c805f093c2488003003601dc06395f700de020c7e480852696016c74587df035e1f240178f3d12c620f41df8a030a72203202dc05b0005020e001800b003601dc063808301fa24a455c40fdabee4d2c9ec8f3d265e00143c28dbb12fe29b465087128107001c30d82090372020c3d386f70afe161435c809502020a2c4f640c7800e08241bb80311a8101de003801b00161a2412780030546075c0818275005200dc037c0fd01f500de55e8baf1d1601bc01b8d0e80df004c55e8aa91e7a13c43ca806e806f004c4d98ae119aa115474587df29ba334436190eb02ee16ac6e1402984762a4200dc0770017006c006800b000600a4078803721ae4bc201fc239071200fa014c00701fe56f4005827f049e03d401481f3018e04440cc80cd045a097c6e58b7d1fae3f1429640c7800e) (ReplayFast.packedGroup 6 0x2e31f80290c7e000c1dd800b103e178c20083ff0046420440d857100c6129c48b88af1b2e134c06d40298002183c65f8a16801718fc005881a803f11ac14680aa801718fc00183bb103e178c15580230ae201f2004c67108ba20fa000c00b0002076c00f87450112029a000c01d005a000400580090052037c09f80f5000600bc04480a703ba0bfc3df80451ea22c0c2ce80cd025e02546d1867b006e4e844298517087a1c7c7358039042a1462017c003000200a4005812b002a002c0168001005e029405e8031010a033403780c10c16055411187110bcd00b600587810062029c00e8009027e0bfc000802901be056400183bb005a00540648065009602540aa812f019a03743c387890c3619ec30584df09f215fc2c286b926b2064c03a84a4802b00540b040318002002c05280bd0dee021406684df0182182c2f34001801600a4004813f0062029c01d81dd1a461efc2db8009001604fc17f80b701be03d4001801d008a1674097861b0cf6214c21e93c90946064c35c80490256378c00080950aba073c0fd40498bde330c2b48038808b052409f80fb04864a6c88085768077002c01880a7001200a406f80b70292000c3c0819f0f2e1e6401c843d0486011401d812a808b0b34142403b8d8609a464f40398012002c09f82ff02b2000c1dd8e6b215e01d2018c031049e0024005802901be02dc0a4813f02b2000c01c803f0256273c0328153025e1f8c33d803b2792214a01fc6c31fb22c84661881312ca13ac18a86ed0d5622fc3dc85d500a900e600e800b001200c4127802901be02dc0a4813f01ea03ec1219019253644045b98b4b107a15dc045812b0f7e0bf445f88c7139e26b428f40318052002c00e802d0006067c3c080b700621b0c2c4812a80631e040cf8029001600740168031000602dc3cc87970292056407a896510260c540619359045a187402440318016000c301860b00920332016c00b0292002406f813f01ea03ec121929b220220f43fe85768053002c001802901f600c403d8e67087a2d2c701812a805300c40a7847f06de025cb7290b50071007e55e95f7017a006a005c00b0829005612480930129002e01487810016096c00e87850f361e7407180150192032c4c1863f00e5005600580290f02096c0018009003a1e743cd87850c7e207c1f29181007e02d4065400b809e006c027802900161d5c048400b8006007c014800b0f020074027863f103e0f9428d80150cf63ea404a824b013e00dc06e939f00b2547200ac0030012007c014800b003a03d40278ac70c7e207c8c082ab0d121e6c029801508020f7c253887b116e0114016954901ca2ad46478a36802b002400a8a8280a700245288a610802010e80c8042809f00a400e8715018d002e00580ce805300748aa8029003a007c0018781033e0b3403c92fd06c6005a014c415005200740018781033e18fc40a881f07ca0aac02784792ae1013e55e800900a654d480c8401009d01e631f819f0eb61e543cd879d12f60944039c03f103d01260178049012a36cc3f496e5279205f49cb404f9ba201fa014c01d003e186c0018031129e002c03d8e6701de01cc17a804f08fe023408d81010182180428b80290c1608c200fc01d003e4552032cb910b3a4f243f793c5109d007e00f8065003a18fc40f82ab01664eac5978f3d0f0a00fa032c01d22aa00240978003033e01e416281ab003a199c31f8065001232fc9d64089805e02b2032c0e3003d00fe07a85e5028e018c1ef8917113a2f9401f401f801204bc00180e7003a18fc00f8ac700ca09fc162859d0f7e022430391550f364c5c98e878519f63eac10591a51fb628cc3958d31088e55aa044c08922a9019600f801d0c7e000c1dd80eb22aa207c07482ab0bca178c8c08065028e15c4225808e803f039c00f8009000600c406c8e6701aa06ac21e87571e0e4f62074c00914a2258c52b8f4d24c23eac94d91a501d103ae00481c504de112c41e86071d21039e00f8003018e029405e83e5103a207c3c086f70f0a4bb480e8e06803f00240978003003a007c162862c803f18fc00481ab038254d43338607240220fc61b926122aa007c226879d00fd001e08a800681bb578c00340d58cfe001a069d4f9000d0346667800680e70ba40034013802601ca063d637000d030e00989d4817b262400340af852a001a056d119000d02ae8608006815344fc00340a1a30a001a04fcc3d000d0276183800681372d74003409995d2001a04bc0eb000d024eaa78006811f004c4f1408596f6001a041d2f5000d02067e0800680f732240034077802626ba03ac013134d01c620c800680df387c003406b8026222a033cb49000d017e67c800680b70e7c003405981aa001a02ac01303e901461a68006809b0d3c003403f8026034a01ec411000d00de101800680630e8c003402f875e001a016c1a702da059c3154021a34a40648aa8627055618fc8c08003077611349cc8ff905e5005600991550c4e0aac31f918100060eec5288a7d002a2c2c0358ff900be19c42c088e5080d005600982ab00060eec53e8a5113c601ac7fc8b0b028e04f433885e90c5e00463c585808017001c1d18c891cce03bc17a80708013001c0018051000e000c1d6800b0022002405b8015037248b4018804f1fc2033200ac01d0006002c008800901f6))) (q (q (ReplayFast.packedGroup 5 0x19bc02b803712e24a6c01a8021169500de9ee867100023b0c5288a0f12d6463c6e8803300fd00d69cc8e631321004600e80310002000c1dd84910c7e189c8aa918105563cf45b9807700fa051c019813d0c1600b42f48a0b23e62d2c6e8845d002100c6005801f001a00dc54192df006200d440e40378016003400f93d9263e00dc01c8005234a002c00f8983231e010c00e400d8002016c0064039956236ec2499214806f29f40028a7e803f0004001801f0f4e0254038808101260d946c1403587ca034a013c627004e4202015c001032e11241c1849f004f0f9406080d0803f02541b194bd01b9004e001803d00024a24054400b803e0004005812d0006004c1cd80e101e206b409f4013803e007400580b7000204b43078b3d02b2000c1dd8033002605540a7819f03e2068c6158dfd0292072c275937b062e35a42fc806d123a0a8443b8047100e203c3e287c70b96130c31a92828027004c00f80030fc6009c015858b27925604142402b8016007c000812d0c1e007405b8b3d0026000c013813f005600cc3f18003000204b40ac83bb09c219ec58181491e4e362c00b843d162a235c408850300e9009e04d8cb70d0e048433182588027002c00f80b702b2000c0958027027e004c0aa814f033e052498a803e8067183c5bb4013801602dc00f812b003a1b0c4098027027e00ac01a868902b200cc7ec87cb0026081c94381490b3616541108965064618a2019c00b003e0004096860f0072009c09f801d106e02dc0ac8003077612fc2c080370066017428d8540807302dca478ce50026052201bc4b70cea115c457864100d100d6361801d000204b43078b3d000605641dd8165010e5b9433d885319ee10f40a491eb11ae259418a807502961f62015c01f0082000a013c0b7000600f423783db04ee40540008003013653a4237803d004e055200fc00b000204b400f813f01f6183c05b8159253600ac344801d20322dcc59e84bf0b0200cc28d8b7703f100ae00580fb000204b400f813f0222351c00e401f801603ec05b80030776007c0aa81f1034609f4ac98c831be60b3c14d81c91225007e01b8003007a002c07d8001003e00e400e802b029200246e88b73097e160408080332d6a025480592b68067002c000812d0c1e02dc0ac822d04624d640628bdd006500ae001803d005600d201cc00b000600f407d823d022100de248800b016e04ac36180fb00060eec158827904c61c240bc859b1aca47246c08bbc806b000400192350596016ca748b510099002e00e862d003a1d6c0054027804e360c0574031946e2ad498a8ab8805f0004743402d800200d2014c0a30139) (ReplayFast.packedGroup 4 0x5b92002c00b000a03ec00780070012090c008400980020014096860f000e052407d8dd1001e056400580030776019c053801d16e604e40198009097e160400b815504f6320c2179631100a30ec1df4007801e0004002812d01f605640058007001a029c09f929b05fe005c0aa827b1be6320c81a96330ada14e41df80330039003e0008005025a03ec0ac800b000604ac007814901e209e4131824308ba019c053822113ba0834239870e801f001409580fb0016004c09f8001025a45d41a880030776007c0aa86cb18a631bc5998ba5089e022c25e84c3118e242c59a81d100d6071c00780c50176451428440119be6005c0aa4005801600040088377000a02b470d800d08650016008800b0002008405f80b923de0014013c01f0015001600291ec8043000400180670026386a008c011003a00848ac8ab880430004971802100ae000c1dd80271b7630043e1814b005d009e00080030776286c02b8026805f463c04740118016005c00840278c4e455401980768043000497189711f56010a00bc0030002025400f81ff0102024c147823f076e027400b803d0cb64adc0a880a080230044018800b00020074010802f004d00860088003001600c400e805714c22ad44c583bb0922019c51b8221005e48e403e40118062007400893dd0ce2)) (q (ReplayFast.packedGroup 3 0x2c00b8007800a0074005800100060eec0038159025a04ac3078009027e0e6c019800d02aa053c13986cb15e2052401596330452317c1078773289610ba006c00b000e00940008003003e005404a87710102099404940098002000c002800b007a026ca74809e800f000c002801d001600040038009029e189c1f280d1018253a41ee8483279203cc030800d17be48f2006c003000a00740048007029e000431383e50016459c0684009800e000c0058001004e05c406894e92e69001e0018005261e001c0018491003a00041dd947f22aa18fc9b9879b103e178c5cc802300ed001e002801d000645543c08ef10052) (q (ReplayFast.packedGroup 2 0x2a004c007000a1c8400080090132007431f80b11035002e02f85870106002c0ea80d68017000c08c8006801300640024007800a002c002801b003a001c05280090c7e189c1f28b0900a1002e395812a80130014395802c800f2af4002c00900060014006814f000e002c000809501020edcb6e9270801b) (ReplayFast.packedGroup 0 0x18001000a1c84003800903b61d140538771014a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h56 h58 h59 h60 h61 h64 h105 h107 h122 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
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
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z2871 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z876,Z4012,Z876,Z876⟩,Z1497,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u7 Z293 7),Z3372,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1028 u5 5),Z4100,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1575,Z2418⟩,⟨⟨(R Z551 u140 140),Z3642,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1184,Z1746,Z2606⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1380,(R u70 Z1946 70),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4032,Z907,Z907⟩,Z1517,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨Z315,Z3422,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4141,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1611 u64 64) u160 160),Z2462⟩,⟨⟨Z580,Z3743,Z580,Z580⟩,Z1270,Z1806,Z2647⟩,⟨⟨Z755,Z3948,Z755,Z755⟩,Z1403,(R u71 Z1988 71),Z2771⟩⟩,⟨⟨⟨Z161,(R (R (R Z3236 u59 59) u64 64) u191 191),Z161,Z161⟩,⟨Z939,(R Z4054 u109 109),Z939,Z939⟩,Z1536,(R u42 Z2336 42)⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,(R u70 Z1103 70),Z1632,Z2487⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1309,Z1849,Z2663⟩,⟨⟨Z790,Z3968,Z790,Z790⟩,Z1433,(R u56 Z2019 56),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3315 u120 120) u124 124),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,Z4076,Z984,Z984⟩,Z1557,(R (R Z2380 u106 106) u109 109)⟩,⟨⟨Z480,Z3559,Z480,Z480⟩,(R u71 Z1146 71),Z1694,Z2560⟩,⟨⟨(R u70 Z679 70),Z3908,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1909 6),Z2704⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3988,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2135 42),Z2832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R u56 Z2882 56) u184 184),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z886,Z4016,Z886,Z886⟩,Z1503,(R u42 Z2236 42)⟩,⟨⟨(R u7 Z297 7),Z3378,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z4106,Z1041,Z1041⟩,Z1581,Z2435⟩,⟨⟨Z555,Z3649,Z555,Z555⟩,(R Z1213 u120 120),(R Z1768 u43 43),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u60 Z1385 60),(R u70 Z1951 70),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3200,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4036,Z916,Z916⟩,Z1522,(R (R (R Z2297 u41 41) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1616,Z2466⟩,⟨⟨(R Z601 u5 5),Z3753,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,(R Z1823 u164 164),Z2651⟩,⟨⟨Z763,Z3952,Z763,Z763⟩,Z1409,(R u71 Z1997 71),Z2786⟩⟩,⟨⟨⟨Z187,Z3257,Z187,Z187⟩,⟨Z948,Z4058,Z948,Z948⟩,Z1540,(R u42 Z2341 42)⟩,⟨⟨(R u42 Z431 42),Z3506,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u7 Z1118 7),Z1636,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z651 6),Z3896,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1318 u89 89) u122 122),Z1854,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z798 1),Z3976,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1440,(R u56 Z2028 56),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3319,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z4082,Z992,Z992⟩,Z1561,Z2386⟩,⟨⟨(R Z500 u43 43),Z3603,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u71 Z1153 71),Z1699,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1356,(R u6 Z1918 6),Z2713⟩,⟨⟨Z852,Z3992,Z852,Z852⟩,Z1483,(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2927 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z4020,Z896,Z896⟩,Z1508,(R u60 Z2240 60)⟩,⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4112,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1587,Z2442⟩,⟨⟨Z565,Z3665,Z565,Z565⟩,(R u57 Z1226 57),(R u107 Z1777 107),Z2626⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,Z1389,(R u7 Z1967 7),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4042,Z925,Z925⟩,Z1528,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3469,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1622,Z2473⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3767,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1286,Z1829,(R u60 Z2655 60)⟩,⟨⟨Z775,Z3956,Z775,Z775⟩,Z1418,(R u71 Z2003 71),Z2797⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3261 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z4064,Z952,Z952⟩,Z1545,(R u42 Z2346 42)⟩,⟨⟨(R u42 Z440 42),Z3522,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u7 Z1126 7),(R u1 Z1644 1),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1322,Z1866,Z2689⟩,⟨⟨(R u1 Z806 1),Z3980,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1451 u61 61) u157 157),Z2042,(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3325,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4088,Z1001,Z1001⟩,Z1565,Z2398⟩,⟨⟨(R u107 Z519 107),Z3610,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1163,(R u42 Z1707 42),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3916,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1924 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z860,Z4000,Z860,Z860⟩,Z1487,(R u107 (R u105 Z2200 105) 107),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3178,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z900,Z4026,Z900,Z900⟩,Z1512,(R u107 Z2254 107)⟩,⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),(R Z4135 u109 109),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1598,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z576,Z3689,Z576,Z576⟩,(R u57 Z1234 57),(R Z1795 u97 97),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z746,Z3944,Z746,Z746⟩,(R u60 Z1393 60),(R u7 Z1974 7),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4048,Z931,Z931⟩,Z1532,Z2332⟩,⟨⟨(R u1 Z379 1),Z3488,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4161,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1626,Z2483⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1294 u58 58) u154 154),Z1839,(R u56 Z2659 56)⟩,⟨⟨Z784,Z3964,Z784,Z784⟩,(R Z1427 u124 124),Z2013,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3300,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z975 u148 148),Z4070,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1550,Z2371⟩,⟨⟨(R (R Z471 u73 73) u106 106),Z3547,(R (R Z471 u73 73) u106 106),(R (R Z471 u73 73) u106 106)⟩,(R Z1132 u151 151),(R u1 Z1656 1),Z2547⟩,⟨⟨(R u70 Z673 70),Z3904,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1339,Z1881,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R Z814 u145 145),Z3984,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1462,(R Z2061 u120 120),Z2820⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3352,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4094,Z1013,Z1013⟩,Z1570,(R u107 Z2413 107)⟩,⟨⟨Z532,Z3632,Z532,Z532⟩,Z1174,(R (R Z1741 u97 97) u106 106),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3924,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1376,(R u70 Z1938 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z870,Z4004,Z870,Z870⟩,Z1492,(R u107 (R u105 Z2207 105) 107),(R Z2857 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z2875 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z4013,Z880,Z880⟩,Z1499,Z2223⟩,⟨⟨(R u7 Z294 7),Z3373,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1035,Z4101,Z1035,Z1035⟩,Z1576,(R u107 Z2425 107)⟩,⟨⟨(R Z552 u140 140),Z3644,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1194,Z1749,Z2607⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1381,(R u70 Z1947 70),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z4033,Z909,Z909⟩,Z1518,Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3424,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4142,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1612 u64 64) u160 160),Z2463⟩,⟨⟨Z590,Z3749,Z590,Z590⟩,Z1271,Z1812,(R u56 Z2648 56)⟩,⟨⟨Z758,Z3949,Z758,Z758⟩,Z1404,(R u71 Z1991 71),Z2778⟩⟩,⟨⟨⟨Z162,Z3245,Z162,Z162⟩,⟨Z942,Z4055,Z942,Z942⟩,Z1537,Z2337⟩,⟨⟨Z424,Z3500,Z424,Z424⟩,Z1110,Z1633,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1312,Z1850,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z791,Z3969,Z791,Z791⟩,Z1434,Z2022,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3316 u120 120) u124 124),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z4077,Z985,Z985⟩,Z1558,Z2382⟩,⟨⟨Z486,Z3598,Z486,Z486⟩,(R u71 Z1148 71),(R u42 Z1695 42),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z682,Z3909,Z682,Z682⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1912 6),Z2706⟩,⟨⟨Z845,Z3989,Z845,Z845⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z889,Z4017,Z889,Z889⟩,Z1504,(R u60 (R u42 Z2237 42) 60)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3380,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4107,Z1043,Z1043⟩,Z1584,Z2437⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,(R u57 Z1220 57),Z1769,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3937,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1386,Z1958,Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3204,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,(R Z4039 u109 109),Z919,Z919⟩,Z1523,(R (R (R Z2299 u41 41) u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1617,Z2469⟩,⟨⟨(R Z602 u5 5),Z3754,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1280,(R Z1824 u164 164),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z769,Z3953,Z769,Z769⟩,Z1412,(R u71 Z1999 71),Z2787⟩⟩,⟨⟨⟨Z188,(R (R Z3258 u123 123) u125 125),Z188,Z188⟩,⟨Z949,Z4061,Z949,Z949⟩,Z1541,(R u42 Z2342 42)⟩,⟨⟨Z433,Z3517,Z433,Z433⟩,(R u7 Z1120 7),Z1637,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z653 6),Z3897,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1319 u89 89) u122 122),Z1857,Z2676⟩,⟨⟨(R u1 Z800 1),Z3977,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1445,Z2033,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3320,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4083,Z998,Z998⟩,Z1562,Z2390⟩,⟨⟨Z506,Z3606,Z506,Z506⟩,(R u71 Z1155 71),(R u42 Z1701 42),Z2580⟩,⟨⟨(R u7 Z694 7),Z3913,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1365,(R u6 Z1920 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z854,(R Z3997 u109 109),Z854,Z854⟩,Z1484,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,(R Z4023 u109 109),Z897,Z897⟩,Z1509,Z2241⟩,⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),(R Z4132 u109 109),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1589,Z2444⟩,⟨⟨Z566,Z3666,Z566,Z566⟩,(R u57 Z1229 57),Z1778,Z2627⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,(R u60 Z1390 60),(R u7 Z1968 7),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4043,Z926,Z926⟩,Z1529,Z2329⟩,⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4156,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1623,Z2475⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3773,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,(R (R Z1291 u58 58) u154 154),Z1831,(R u60 Z2656 60)⟩,⟨⟨Z777,(R Z3961 u109 109),Z777,Z777⟩,(R Z1423 u124 124),(R u71 Z2004 71),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3263 u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z4065,Z963,Z963⟩,Z1546,(R u42 Z2348 42)⟩,⟨⟨Z442,Z3524,Z442,Z442⟩,(R u7 Z1127 7),(R u1 Z1647 1),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1327,Z1869,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u1 Z808 1),Z3981,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1452 u61 61) u157 157),Z2048,Z2817⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3327,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,Z1566,(R Z2404 u43 43)⟩,⟨⟨(R Z521 u73 73),Z3611,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1168,(R u42 Z1710 42),(R Z2590 u113 113)⟩,⟨⟨(R u7 Z701 7),(R Z3921 u109 109),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1373 u123 123),(R u6 Z1925 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z863,Z4001,Z863,Z863⟩,Z1488,(R u107 Z2201 107),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z35,Z35⟩,⟨Z902,Z4027,Z902,Z902⟩,Z1513,(R u107 Z2256 107)⟩,⟨⟨(R u71 Z312 71),Z3413,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),(R Z4138 u109 109),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1601,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z577,Z3690,Z577,Z577⟩,(R u57 Z1235 57),Z1799,(R Z2643 u113 113)⟩,⟨⟨Z749,Z3945,Z749,Z749⟩,(R u60 Z1394 60),(R u7 Z1976 7),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z4049,Z933,Z933⟩,Z1533,Z2333⟩,⟨⟨(R u1 Z382 1),Z3489,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4167,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1628,Z2484⟩,⟨⟨(R u6 Z638 6),Z3820,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1295 u58 58) u154 154),Z1846,(R u56 Z2660 56)⟩,⟨⟨Z786,Z3965,Z786,Z786⟩,Z1428,(R u56 Z2014 56),Z2804⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3306,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z976 u148 148),Z4071,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1552,(R (R Z2376 u106 106) u109 109)⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3548,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R u71 Z1139 71),(R u1 Z1659 1),Z2548⟩,⟨⟨(R u70 Z674 70),Z3905,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1344 u59 59) u155 155),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2700⟩,⟨⟨(R u65 Z821 65),Z3985,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2128 42),Z2821⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3353,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z4095,Z1019,Z1019⟩,Z1571,(R u107 Z2414 107)⟩,⟨⟨Z534,Z3633,Z534,Z534⟩,(R u56 Z1176 56),(R (R Z1743 u97 97) u106 106),Z2594⟩,⟨⟨(R Z709 u143 143),Z3925,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1377,(R u70 Z1940 70),(R Z2750 u125 125)⟩,⟨⟨Z871,Z4005,Z871,Z871⟩,Z1493,(R u107 (R u105 Z2209 105) 107),(R u56 Z2862 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z4014,Z882,Z882⟩,Z1500,(R u42 Z2234 42)⟩,⟨⟨(R u7 Z295 7),Z3375,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,(R Z4104 u109 109),Z1037,Z1037⟩,Z1578,(R u107 Z2427 107)⟩,⟨⟨(R Z553 u140 140),Z3645,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1200,Z1752,Z2610⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 Z1382 60),(R u70 Z1949 70),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3198,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4034,Z911,Z911⟩,Z1519,Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4145,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1613 u64 64) u160 160),Z2464⟩,⟨⟨Z596,Z3750,Z596,Z596⟩,Z1274,(R Z1820 u164 164),(R u60 Z2649 60)⟩,⟨⟨Z760,Z3950,Z760,Z760⟩,Z1406,(R u71 Z1993 71),Z2784⟩⟩,⟨⟨⟨Z163,Z3246,Z163,Z163⟩,⟨Z945,Z4056,Z945,Z945⟩,Z1538,Z2339⟩,⟨⟨(R u42 Z425 42),Z3501,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1113 7),Z1634,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z648 6),Z3868,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1316 u89 89),Z1851,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨Z792,Z3970,Z792,Z792⟩,Z1436,(R u56 Z2023 56),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3317,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z4078,Z986,Z986⟩,Z1559,Z2384⟩,⟨⟨(R Z496 u43 43),Z3599,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1150 71),Z1696,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,Z1353,(R u6 Z1914 6),Z2707⟩,⟨⟨Z847,Z3990,Z847,Z847⟩,Z1481,(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z4018,Z892,Z892⟩,Z1505,(R u42 Z2238 42)⟩,⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4108,Z1045,Z1045⟩,Z1585,Z2439⟩,⟨⟨Z559,Z3661,Z559,Z559⟩,(R u57 Z1223 57),(R Z1771 u43 43),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3938,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1387,(R u7 Z1962 7),Z2759⟩⟩,⟨⟨⟨Z88,(R (R Z3205 u122 122) u125 125),Z88,Z88⟩,⟨Z921,Z4040,Z921,Z921⟩,Z1525,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1079 u150 150),Z4151,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1620,Z2470⟩,⟨⟨(R Z606 u5 5),Z3756,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1281,(R Z1825 u164 164),(R u56 Z2653 56)⟩,⟨⟨Z771,Z3954,Z771,Z771⟩,Z1413,(R u71 Z2000 71),Z2788⟩⟩,⟨⟨⟨Z189,(R (R Z3259 u123 123) u125 125),Z189,Z189⟩,⟨Z950,Z4062,Z950,Z950⟩,Z1543,Z2343⟩,⟨⟨(R u42 Z434 42),Z3519,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1122 7),Z1638,(R u57 Z2502 57)⟩,⟨⟨(R Z656 u142 142),Z3898,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1320 u89 89) u122 122),Z1860,Z2677⟩,⟨⟨(R u1 Z802 1),Z3978,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1449 u157 157),Z2038,(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3321,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z4084,Z999,Z999⟩,Z1563,Z2392⟩,⟨⟨(R u107 Z507 107),Z3608,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u71 Z1156 71),(R u42 Z1704 42),Z2583⟩,⟨⟨(R u7 Z695 7),Z3914,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1921 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z856,(R Z3998 u109 109),Z856,Z856⟩,Z1485,(R u107 (R u105 Z2197 105) 107),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3072 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4024,Z898,Z898⟩,Z1510,(R u60 Z2242 60)⟩,⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),(R Z4133 u109 109),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1590,Z2450⟩,⟨⟨Z574,Z3668,Z574,Z574⟩,(R u57 Z1231 57),(R u107 Z1780 107),Z2639⟩,⟨⟨Z742,Z3942,Z742,Z742⟩,(R u60 Z1391 60),(R u7 Z1971 7),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4046,Z928,Z928⟩,Z1530,(R u42 Z2330 42)⟩,⟨⟨(R u1 Z373 1),Z3471,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4157,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1624,Z2476⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3774,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,(R (R Z1292 u58 58) u154 154),Z1835,Z2657⟩,⟨⟨Z778,(R Z3962 u109 109),Z778,Z778⟩,(R Z1425 u124 124),Z2005,(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3293,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z972 u148 148),(R Z4068 u109 109),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1547,Z2353⟩,⟨⟨Z459,Z3545,Z459,Z459⟩,(R u7 Z1129 7),(R u1 Z1650 1),Z2511⟩,⟨⟨(R u70 Z668 70),Z3902,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1333,(R Z1874 u5 5),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u1 Z809 1),Z3982,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1453 u61 61) u157 157),Z2059,Z2818⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3328,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4090,Z1003,Z1003⟩,Z1567,(R Z2407 u43 43)⟩,⟨⟨Z527,Z3612,Z527,Z527⟩,(R u56 Z1170 56),Z1716,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z703 7),(R Z3922 u109 109),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1374 u89 89) u123 123),(R Z1926 u166 166),Z2730⟩,⟨⟨Z866,Z4002,Z866,Z866⟩,Z1490,(R u107 Z2203 107),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4030,Z903,Z903⟩,Z1514,(R u107 Z2258 107)⟩,⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),(R Z4139 u109 109),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z578,Z3691,Z578,Z578⟩,Z1237,Z1800,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z751,Z3946,Z751,Z751⟩,(R u60 Z1395 60),(R u7 Z1977 7),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4050,Z935,Z935⟩,Z1534,(R u42 Z2334 42)⟩,⟨⟨(R u1 Z385 1),Z3491,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1100 70),Z1629,Z2485⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1306,Z1847,(R u60 Z2661 60)⟩,⟨⟨Z787,Z3966,Z787,Z787⟩,Z1429,Z2016,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3311 u120 120) u124 124),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u148 148),Z4072,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1553,(R (R Z2377 u106 106) u109 109)⟩,⟨⟨Z474,Z3550,Z474,Z474⟩,(R u71 Z1142 71),(R (R Z1661 u41 41) u161 161),Z2551⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1345 u59 59) u155 155),(R (R (R Z1903 u69 69) u97 97) u109 109),Z2701⟩,⟨⟨(R u65 Z824 65),Z3986,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2130 42),Z2823⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3355,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4096,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1572,(R u107 Z2415 107)⟩,⟨⟨Z538,Z3635,Z538,Z538⟩,(R u56 Z1178 56),(R (R Z1744 u97 97) u106 106),Z2598⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1378,(R u70 Z1941 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z873,Z4006,Z873,Z873⟩,Z1494,(R u107 (R u105 Z2211 105) 107),(R u56 Z2863 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z884,Z4015,Z884,Z884⟩,Z1502,(R u60 (R u42 Z2235 42) 60)⟩,⟨⟨(R u7 Z296 7),Z3376,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4105,Z1039,Z1039⟩,Z1579,(R Z2432 u109 109)⟩,⟨⟨Z554,Z3647,Z554,Z554⟩,(R Z1212 u120 120),Z1758,Z2613⟩,⟨⟨(R u71 Z726 71),Z3935,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 Z1384 60),(R u70 Z1950 70),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3199,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4035,Z913,Z913⟩,Z1520,Z2285⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3427,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4146,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1614,Z2465⟩,⟨⟨Z599,Z3752,Z599,Z599⟩,Z1275,(R Z1821 u164 164),Z2650⟩,⟨⟨Z761,Z3951,Z761,Z761⟩,Z1407,(R u71 Z1994 71),Z2785⟩⟩,⟨⟨⟨Z164,Z3247,Z164,Z164⟩,⟨Z947,Z4057,Z947,Z947⟩,Z1539,(R u42 Z2340 42)⟩,⟨⟨(R u42 Z428 42),Z3505,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1116 7),Z1635,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z650 6),Z3895,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1317 u89 89) u122 122),Z1852,(R u56 Z2666 56)⟩,⟨⟨(R u1 Z795 1),Z3975,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1439,(R u56 Z2025 56),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3318,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,(R Z4081 u109 109),Z990,Z990⟩,Z1560,Z2385⟩,⟨⟨(R Z499 u43 43),Z3602,(R Z499 u43 43),(R Z499 u43 43)⟩,(R u71 Z1152 71),(R u42 Z1698 42),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1354,(R u6 Z1915 6),Z2712⟩,⟨⟨Z849,Z3991,Z849,Z849⟩,Z1482,(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4019,Z894,Z894⟩,Z1506,(R u60 (R u42 Z2239 42) 60)⟩,⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z4111,Z1048,Z1048⟩,Z1586,Z2440⟩,⟨⟨Z564,Z3663,Z564,Z564⟩,(R u57 Z1225 57),(R Z1772 u43 43),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3939,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u60 Z1388 60),(R u7 Z1965 7),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4041,Z924,Z924⟩,Z1526,(R (R (R Z2301 u41 41) u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4152,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1621,Z2471⟩,⟨⟨Z609,Z3757,Z609,Z609⟩,Z1283,Z1828,(R u56 Z2654 56)⟩,⟨⟨Z772,Z3955,Z772,Z772⟩,Z1415,(R u71 Z2002 71),Z2796⟩⟩,⟨⟨⟨Z190,(R (R Z3260 u123 123) u125 125),Z190,Z190⟩,⟨Z951,Z4063,Z951,Z951⟩,Z1544,Z2345⟩,⟨⟨(R u42 Z437 42),Z3521,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u7 Z1124 7),Z1639,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3899,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1321 u122 122),Z1863,Z2683⟩,⟨⟨(R u1 Z804 1),Z3979,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1450 u61 61) u157 157),Z2039,(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3323,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z4085,Z1000,Z1000⟩,Z1564,Z2396⟩,⟨⟨(R u107 Z510 107),Z3609,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1158,Z1705,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3915,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1923 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z858,Z3999,Z858,Z858⟩,Z1486,(R u107 (R u105 Z2198 105) 107),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z4025,Z899,Z899⟩,Z1511,(R u60 Z2243 60)⟩,⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,(R Z4134 u109 109),Z1057,Z1057⟩,Z1595,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,(R u57 Z1232 57),(R u107 Z1789 107),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z745,Z3943,Z745,Z745⟩,Z1392,(R u7 Z1973 7),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z4047,Z929,Z929⟩,Z1531,Z2331⟩,⟨⟨(R u1 Z376 1),Z3472,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4160,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1625,Z2482⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,(R (R Z1293 u58 58) u154 154),Z1837,(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z781,Z3963,Z781,Z781⟩,(R Z1426 u124 124),Z2011,(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3294,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z973 u148 148),Z4069,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1549,Z2369⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3546,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R u7 Z1130 7),(R u1 Z1653 1),Z2541⟩,⟨⟨(R u70 Z670 70),Z3903,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1336,(R Z1875 u5 5),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u1 Z811 1),Z3983,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1454 u61 61) u157 157),(R Z2060 u120 120),Z2819⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3351,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,(R Z4093 u109 109),Z1004,Z1004⟩,Z1569,(R Z2408 u43 43)⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,(R u56 Z1172 56),Z1731,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3923,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1375,(R u70 Z1935 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z868,Z4003,Z868,Z868⟩,Z1491,(R u107 Z2205 107),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4031,Z905,Z905⟩,Z1516,Z2267⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3417,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4140,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,Z1269,Z1804,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z752,Z3947,Z752,Z752⟩,Z1402,(R u7 Z1978 7),Z2770⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z141,Z141⟩,⟨Z937,Z4051,Z937,Z937⟩,Z1535,(R u42 Z2335 42)⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3495,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u70 Z1102 70),Z1631,Z2486⟩,⟨⟨(R u6 Z642 6),Z3825,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1307,Z1848,(R u60 Z2662 60)⟩,⟨⟨Z789,Z3967,Z789,Z789⟩,Z1431,(R u56 Z2017 56),Z2806⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3312 u120 120) u124 124),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z4075,Z981,Z981⟩,Z1555,(R (R Z2378 u106 106) u109 109)⟩,⟨⟨Z477,Z3557,Z477,Z477⟩,(R u71 Z1144 71),Z1693,Z2553⟩,⟨⟨(R u70 Z677 70),Z3907,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1346 u59 59) u155 155),Z1905,Z2703⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),(R u42 Z2132 42),Z2824⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3357,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z4097,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1573,Z2416⟩,⟨⟨(R Z550 u140 140),Z3641,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u56 Z1181 56),(R Z1745 u106 106),Z2604⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1379 60),(R u70 Z1944 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z875,Z4011,Z875,Z875⟩,Z1496,(R u107 Z2214 107),(R u56 Z2869 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
