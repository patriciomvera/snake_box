import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2472487 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277079) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15503777987) (lf 57731139264549)) (node (node (lf 647199) (lf 3195205) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 131956831289446) (lf 4094009381) (lf 4094009381)) (lf 14966989007) (lf 16175145129)) (node (node (lf 1253527) (lf 3309933) (lf 1253527) (lf 1253527)) (lf 101716973625493) (lf 15101272277) (lf 7449960495)) (node (node (lf 6375596055) (lf 16643981317) (lf 6375596055) (lf 6375596055)) (lf 95509714816837451367415836) (lf 139103322218653) (lf 208915598770268))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 136350717116456) (lf 15503515811) (lf 15503515811)) (lf 1044953874094915720) (lf 129757943210180)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (lf 3154468903) (lf 15101206733) (lf 1941613)) (node (node (lf 101715631349909) (lf 3252619) (lf 101715631349909) (lf 101715631349909)) (lf 3825639465) (lf 16711950553) (lf 1974385)) (node (node (lf 2214830105) (lf 14228185172) (lf 2214830105) (lf 2214830105)) (lf 12819325087) (lf 123710025195679) (lf 7382745150))) (node (node (node (lf 1237127) (lf 3260715) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 126456320278586) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1679437) (lf 127558852591782)) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 46734814781461) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 12765570287405265141786) (lf 9445818464107210014896)) (node (node (lf 6644097059) (lf 16912539772) (lf 6644097059) (lf 6644097059)) (lf 5570617411) (lf 12986944728738600452128) (lf 3260675))) (node (node (node (lf 1417361) (lf 3522869) (lf 1417361) (lf 1417361)) (node (lf 10994736881380318609451) (lf 128657491050586) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15906513101) (lf 15638257893)) (node (node (lf 99516339626131) (lf 3457381) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 990910679573102740) (lf 139104127590605)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 4094124085) (lf 68725987057693) (lf 141303956185273)) (node (node (lf 55528894341157) (lf 15302008932) (lf 55528894341157) (lf 55528894341157)) (lf 117111747289283) (lf 8302034753247350751392) (lf 3260685)))) (node (node (node (node (lf 548871) (lf 3522841) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (lf 15637995717) (lf 59930430971973)) (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 14966972615) (lf 61030211084387)) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (lf 103366442524820) (lf 1843417) (lf 132507192090855)) (node (node (lf 12819112095) (lf 139271) (lf 12819112095) (lf 12819112095)) (lf 139100905971885) (lf 9298167940976811278492) (lf 1711436585126035516))) (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 119858847760436) (lf 26940786663461) (lf 26940786663461)) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 1450129) (lf 3424597) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 8855446076609906966672) (lf 62129722712109)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 1794139) (lf 13577312605488510992464)) (node (node (lf 123705863954589) (lf 15033491552) (lf 123705863954589) (lf 123705863954589)) (lf 4228325409) (lf 14967070879) (lf 141304224686305))) (node (node (node (lf 9739988966106397196292) (lf 3211569) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160357) (lf 138550948364346) (lf 128105521160357) (lf 128105521160357)) (lf 7315497035) (lf 62129454243941)) (node (node (lf 46730922074131) (lf 3342687) (lf 46730922074131) (lf 46730922074131)) (lf 7583703085) (lf 51132995510293) (lf 132507057873125)) (node (node (lf 2214830107) (lf 1089543) (lf 2214830107) (lf 2214830107)) (lf 1116994424494424216) (lf 1810525) (lf 9445818463007429755056)) (node (node (lf 11208532131) (lf 11275477032) (lf 11208532131) (lf 11208532131)) (lf 13624729795) (lf 123710025212113) (lf 3416479))) (node (node (node (lf 1679493) (lf 3522875) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 125359358771296) (lf 102816082649251) (lf 102816082649251)) (lf 1695823) (lf 132506789404841)) (node (node (lf 117108525703317) (lf 3408231) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579237) (lf 122060287819926) (lf 1957999)) (node (node (lf 14832378013) (lf 14630469637) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 105181121531399715726917660) (lf 136904768684216)) (node (node (lf 88255274414894044227608580) (lf 15704662122) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 15369674949) (lf 9445746396616225063072) (lf 3211535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 15637995657) (lf 13134568226422340206660)) (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 138555109113976) (lf 12685025453) (lf 12685025453)) (lf 1712209) (lf 61030076801067)) (node (node (lf 48930482233353) (lf 3457393) (lf 48930482233353) (lf 48930482233353)) (lf 12416508055) (lf 1777817) (lf 132507192058031)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 6510338139) (lf 141304224653501))) (node (node (node (lf 1220741) (lf 3375401) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 128654940913716) (lf 26940786647049) (lf 26940786647049)) (lf 58829979607107) (lf 13208364209916567371814)) (node (node (lf 3422724115) (lf 3178841) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 6107586627) (lf 68726792478797)) (node (node (lf 50029725442067) (lf 3187075) (lf 50029725442067) (lf 50029725442067)) (lf 8120639513) (lf 51133398278171) (lf 13577312605488242360368)) (node (node (lf 1008894837821505680) (lf 15436144742) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1441185969646010400) (lf 53332690051153) (lf 141304157569248))) (node (node (node (lf 237585) (lf 3227955) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 126458065109076) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6241755205) (lf 62129454243881)) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 12544200348022960848916) (lf 139104127639781)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 34638576115755) (lf 68725718605909) (lf 203416228479026)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 55530505150531) (lf 123710025113761) (lf 3547567))) (node (node (node (lf 918828892453732484) (lf 3408193) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 5302214727) (lf 136905372803301)) (node (node (lf 7822122132367603810436) (lf 3359083) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 29140480991253) (lf 14899789974) (lf 62129856897103)) (node (node (lf 1302559) (lf 15301640197) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 139103322218715) (lf 2072795)) (node (node (lf 99517413499043) (lf 16644186232) (lf 99517413499043) (lf 99517413499043)) (lf 56630151012419) (lf 6778806307) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 125355600674856) (lf 127005338443943) (lf 127005338443943)) (lf 15637979273) (lf 13134568226422339960868)) (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 12396716465226540220432) (lf 13355929156955920744490)) (node (node (lf 84628054252200188107210760) (lf 3391859) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12349390998) (lf 123709622493337) (lf 1080995317913796782)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 516127) (lf 6376087583) (lf 901214))) (node (node (node (lf 188423) (lf 3522857) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 116560715481146) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 981897982156300482) (lf 131407277777063)) (node (node (lf 5570256915) (lf 3391835) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 51133264076883) (lf 62129722662957)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622837) (lf 12765570287955625001034) (lf 132507191877809)) (node (node (lf 3422855203) (lf 16107233392) (lf 3422855203) (lf 3422855203)) (lf 4765294659) (lf 53332555800609) (lf 3195139))) (node (node (node (lf 630813) (lf 3391797) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (lf 13758980293) (lf 66527500738601)) (node (node (lf 83418980732527781374738436) (lf 3309923) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 120960776315076) (lf 132507057823949)) (node (node (lf 6241624093) (lf 11274616837) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 53332555767885) (lf 206716307046456)) (node (node (lf 55528894275619) (lf 14630920282) (lf 55528894275619) (lf 55528894275619)) (lf 11953940561512599404548) (lf 141302345474257) (lf 3227913))) (node (node (node (lf 253959) (lf 3547567) (lf 253959) (lf 253959)) (node (lf 7315234859) (lf 131956697071716) (lf 7315234859) (lf 7315234859)) (lf 7449731143) (lf 136904835899561)) (node (node (lf 1252017190627065862) (lf 3506539) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 11363464596172608782356) (lf 66526426865689) (lf 7449960551)) (node (node (lf 6375612447) (lf 15704342533) (lf 6375612447) (lf 6375612447)) (lf 8389107757) (lf 123709890928845) (lf 1794235)) (node (node (lf 125905692598437) (lf 98966247473176) (lf 125905692598437) (lf 125905692598437)) (lf 1695943) (lf 7181459523) (lf 3227925))))) (node (node (node (node (node (lf 548869) (lf 3408153) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 125354526933016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15503843527) (lf 59930162520133)) (node (node (lf 647215) (lf 3227973) (lf 647215) (lf 647215)) (node (lf 7315234853) (lf 136354877866086) (lf 7315234853) (lf 7315234853)) (lf 16040730831) (lf 16712016041)) (node (node (lf 10671546515) (lf 3342701) (lf 10671546515) (lf 10671546515)) (lf 103915996881045) (lf 1777877) (lf 7449927759)) (node (node (lf 6375858207) (lf 16644087928) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 139103053717709) (lf 208915598770236))) (node (node (node (lf 873787397950718084) (lf 3195173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 138549740404776) (lf 15503581351) (lf 15503581351)) (lf 1044953874766020744) (lf 129757943210148)) (node (node (lf 663569) (lf 3227987) (lf 663569) (lf 663569)) (lf 4228243499) (lf 16174948557) (lf 62129722712165)) (node (node (lf 119309428007061) (lf 3375481) (lf 119309428007061) (lf 119309428007061)) (lf 3825639449) (lf 15101272217) (lf 62129856946257)) (node (node (lf 6509830173) (lf 14630469639) (lf 6509830173) (lf 6509830173)) (lf 105015844126878) (lf 15101321423) (lf 7382745150))) (node (node (node (lf 1368199) (lf 3309867) (lf 1368199) (lf 1368199)) (node (lf 101716705222823) (lf 128655343566906) (lf 101716705222823) (lf 101716705222823)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 84672462880915) (lf 3211615) (lf 84672462880915) (lf 84672462880915)) (lf 7583703087) (lf 51133264076869) (lf 110016382146554406048989228)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 14967087323) (lf 8892402629997261095088)) (node (node (lf 3422904355) (lf 10200743953) (lf 3422904355) (lf 3422904355)) (lf 97322144410151951708749891) (lf 12986944728738332016672) (lf 3293443))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318601250) (lf 131956025983066) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 117108525670547) (lf 3506533) (lf 117108525670547) (lf 117108525670547)) (lf 11289668610479358230546) (lf 14967054487) (lf 139104127590573)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 68725718556749) (lf 140754200363224)) (node (node (lf 88253503491431971867082756) (lf 15435874321) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377182403) (lf 9445746397716005191840) (lf 3293453)))) (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 136349643374616) (lf 56627600613411) (lf 56627600613411)) (lf 14564335815) (lf 59930430971941)) (node (node (lf 1695889) (lf 3211591) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 16040714439) (lf 61030211084331)) (node (node (lf 48932092846103) (lf 3375473) (lf 48932092846103) (lf 48932092846103)) (lf 101167217803412) (lf 16711950553) (lf 132507192090831)) (node (node (lf 14966595743) (lf 1187847) (lf 14966595743) (lf 14966595743)) (lf 139100905971869) (lf 9298154428528259072156) (lf 1711436585126035516))) (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (node (lf 31339370061863) (lf 123157382692916) (lf 31339370061863) (lf 31339370061863)) (lf 50033081278531) (lf 1892455)) (node (node (lf 1712273) (lf 3473749) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 6107603027) (lf 68726792478821)) (node (node (lf 7969822190145161576584) (lf 3473785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 52233044189259) (lf 13577312605488510992432)) (node (node (lf 123705863954585) (lf 15301640199) (lf 123705863954585) (lf 123705863954585)) (lf 4228259873) (lf 1008928926708908190) (lf 141303956250849))) (node (node (node (lf 9740061023700435124228) (lf 3244337) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222793) (lf 119860995244116) (lf 101716705222793) (lf 101716705222793)) (lf 5436448837) (lf 66527500755045)) (node (node (lf 46731190509587) (lf 3375457) (lf 46731190509587) (lf 46731190509587)) (lf 7583703081) (lf 12544200349672429731908) (lf 139104396091627)) (node (node (lf 1946378261) (lf 1106053) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 53332555817045) (lf 811091)) (node (node (lf 11476967587) (lf 12080021521) (lf 11476967587) (lf 11476967587)) (lf 111063963566275) (lf 141302345490653) (lf 3449251))) (node (node (node (lf 1417373) (lf 3178813) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 126458870415456) (lf 129204361715875) (lf 129204361715875)) (lf 5436465227) (lf 16712016103)) (node (node (lf 117110136316053) (lf 3424615) (lf 117110136316053) (lf 117110136316053)) (lf 31339638579221) (lf 14899937430) (lf 62129856929895)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 105181121531399715324264476) (lf 1153058409375531192)) (node (node (lf 95119098552483) (lf 16107044881) (lf 95119098552483) (lf 95119098552483)) (lf 125908377247941) (lf 6913040483) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 116559507521576) (lf 11342766243) (lf 11342766243)) (lf 14564335813) (lf 13134568226422340206628)) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 62128917192783) (lf 13355938164705535475786)) (node (node (lf 84626873552489231146975240) (lf 3482023) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12819161239) (lf 16711884953) (lf 131407411994831)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 6510338127) (lf 141304224522429))) (node (node (node (lf 1351813) (lf 3408169) (lf 1351813) (lf 1351813)) (node (lf 57727649128485) (lf 131953475846196) (lf 57727649128485) (lf 57727649128485)) (lf 12175256455500821782594) (lf 13208337187768711561254)) (node (node (lf 5570207763) (lf 3227993) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 6107586579) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 52232909905995) (lf 13577312604388730732592)) (node (node (lf 1008894837821472912) (lf 15704342535) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1441185969377509408) (lf 53332690051105) (lf 141303889133792))) (node (node (node (lf 368657) (lf 3277107) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 128657088397396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7315497029) (lf 66527500754985)) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 12544200349672429617172) (lf 130307900350669)) (node (node (lf 6241394717) (lf 1187973) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 51133398294557) (lf 2039929)) (node (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 55531042021443) (lf 141302345490593) (lf 3383707))) (node (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 138553498501216) (lf 3288703019) (lf 3288703019)) (lf 6375989323) (lf 16175145189)) (node (node (lf 7822230220957683957892) (lf 3391851) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638464533) (lf 1777753) (lf 62129856897071)) (node (node (lf 2214846491) (lf 15301910628) (lf 2214846491) (lf 2214846491)) (lf 4094074925) (lf 123709890977949) (lf 2072763)) (node (node (lf 125905692565667) (lf 16912449553) (lf 125905692565667) (lf 125905692565667)) (lf 1468216364241534982) (lf 7181492323) (lf 3490067)))) (node (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 126455112319016) (lf 15503532199) (lf 15503532199)) (lf 1044953874766020804) (lf 130307766132933)) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 15101206735) (lf 13355938164155175485482)) (node (node (lf 84628054252200188107194376) (lf 3424627) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104465954029718) (lf 16711885013) (lf 1080995317913600174)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 4228341807) (lf 12913153249393756454942) (lf 901182))) (node (node (node (lf 319495) (lf 3162411) (lf 319495) (lf 319495)) (node (lf 89464347790445215167578120) (lf 119859250413626) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 48933972369429) (lf 68727060930637)) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416524441) (lf 12765570287955625000986) (lf 141303419347153)) (node (node (lf 6644080675) (lf 16643981319) (lf 6644080675) (lf 6644080675)) (lf 5033730115) (lf 53332555735073) (lf 3219847))) (node (node (node (lf 630829) (lf 3424565) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 123159932829786) (lf 58827831861283) (lf 58827831861283)) (lf 15906480331) (lf 66528037642281)) (node (node (lf 86321931657363) (lf 3375461) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 120960776315028) (lf 132507057823917)) (node (node (lf 85837127663781805736280084) (lf 11275378728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834533905444192282) (lf 68725987057749) (lf 206716306915384)) (node (node (lf 29140078370853) (lf 15033171985) (lf 29140078370853) (lf 29140078370853)) (lf 11953940565911115702276) (lf 141302345474209) (lf 3178765))) (node (node (node (lf 385031) (lf 3490115) (lf 385031) (lf 385031)) (node (lf 3288703013) (lf 136354743648356) (lf 3288703013) (lf 3288703013)) (lf 7449862223) (lf 15638241449)) (node (node (lf 10268893331) (lf 3178861) (lf 10268893331) (lf 10268893331)) (lf 11363446580124630417428) (lf 66526963769369) (lf 61030076833871)) (node (node (lf 4228112411) (lf 15704563818) (lf 4228112411) (lf 4228112411)) (lf 8389107741) (lf 139103322218709) (lf 138554170359994)) (node (node (lf 125906229469349) (lf 102264782405656) (lf 125906229469349) (lf 125906229469349)) (lf 15503843527) (lf 7181459491) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 126454038577176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027382981) (lf 59930162520101)) (node (node (lf 9961593105864873607174) (lf 3293509) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315365933) (lf 138553901154406) (lf 7315365933) (lf 7315365933)) (lf 13893198023) (lf 9150666052579048063144)) (node (node (lf 1237139) (lf 3285391) (lf 1237139) (lf 1237139)) (lf 846777897163456660) (lf 16711885013) (lf 7449927727)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 139103053717661) (lf 208915598639164))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1044953874766004360) (lf 127558718357668)) (node (node (lf 1187977) (lf 3375445) (lf 1187977) (lf 1187977)) (lf 7449468971) (lf 132506252353741) (lf 68727060930667)) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639541) (lf 136904298930329) (lf 62129856946225)) (node (node (lf 6509830169) (lf 14630838362) (lf 6509830169) (lf 6509830169)) (lf 4228358193) (lf 15101321375) (lf 141304224751857))) (node (node (node (lf 1630343) (lf 3522861) (lf 1630343) (lf 1630343)) (node (lf 128105521160359) (lf 131953878499386) (lf 128105521160359) (lf 128105521160359)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 51133264076821) (lf 110016824881924623630434348)) (node (node (lf 981871590655615122) (lf 57349) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 14967070923) (lf 9445818464107209818288)) (node (node (lf 6644129827) (lf 10201735192) (lf 6644129827) (lf 6644129827)) (lf 13356277955) (lf 12986944727638820388896) (lf 3326211))) (node (node (node (lf 1286277) (lf 3391803) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 136354072559706) (lf 96218878664867) (lf 96218878664867)) (lf 15906480325) (lf 136905372803303)) (node (node (lf 117110136283283) (lf 3539301) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 14966907031) (lf 9298226494919463764140)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 68725718556701) (lf 140754200363192)) (node (node (lf 88255274378863047984037892) (lf 15436226662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295867589) (lf 9445746397716005126304) (lf 3326221)))) (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 138548666662936) (lf 56628003282983) (lf 56628003282983)) (lf 15638077639) (lf 57731139018789)) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 136355548954736) (lf 15906218155) (lf 15906218155)) (lf 16040845519) (lf 59930565173323)) (node (node (lf 48930482233365) (lf 3408241) (lf 48930482233365) (lf 48930482233365)) (lf 103366241058964) (lf 15101272217) (lf 132507192090799)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 1135011022429847708) (lf 9298167940976408625308) (lf 17249050845))) (node (node (node (lf 565253) (lf 3227943) (lf 565253) (lf 565253)) (node (lf 26940786663433) (lf 125356405981236) (lf 26940786663433) (lf 26940786663433)) (lf 58829174300739) (lf 61029942616163)) (node (node (lf 1543675923) (lf 3490133) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 5704933443) (lf 59930565189709)) (node (node (lf 7969822190145161560200) (lf 3506553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825541145) (lf 52233044189211) (lf 111225344864161882050265136)) (node (node (lf 123705863938201) (lf 15301927012) (lf 123705863938201) (lf 123705863938201)) (lf 4094042145) (lf 1843297) (lf 141304157634800))) (node (node (node (lf 11342651529) (lf 3309873) (lf 11342651529) (lf 11342651529)) (node (lf 6789194545579406164104) (lf 123159530176596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6241787981) (lf 57731273498665)) (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (lf 91882494582086001678942224) (lf 12544200349672429731860) (lf 132507057873101)) (node (node (lf 6241361947) (lf 139269) (lf 6241361947) (lf 6241361947)) (lf 34638710399027) (lf 68725987057755) (lf 811059)) (node (node (lf 11476983971) (lf 12080783412) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 123710025179345) (lf 3482023))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 128657893703776) (lf 837765199746654370) (lf 837765199746654370)) (lf 6376005711) (lf 136904835915945)) (node (node (lf 117110136348821) (lf 3457383) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 14497136790) (lf 7584211051)) (node (node (lf 14832345237) (lf 15033171973) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 123709890978005) (lf 1153058409375531192)) (node (node (lf 99517145063587) (lf 16107315312) (lf 99517145063587) (lf 99517145063587)) (lf 8412670172895966150788) (lf 7181475939) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 119858042454056) (lf 127004935774371) (lf 127004935774371)) (lf 15638077637) (lf 13134550210374361710628)) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 62128917192781) (lf 13355938164705535475754)) (node (node (lf 84628054252200188107210772) (lf 3539313) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12752191654) (lf 15101272277) (lf 131407411994799)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 516155) (lf 6510338079) (lf 1153060608667254972))) (node (node (node (lf 1613957) (lf 3424553) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 136351522422836) (lf 57727649128457) (lf 57727649128457)) (lf 12175328513094859710530) (lf 13208364209916567142438)) (node (node (lf 3422740499) (lf 3277145) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 12470404363979179180050) (lf 68727060930661)) (node (node (lf 50031738707987) (lf 3375485) (lf 50031738707987) (lf 50031738707987)) (lf 12416622761) (lf 52232909905947) (lf 141303419363565)) (node (node (lf 2617548835) (lf 15704580202) (lf 2617548835) (lf 2617548835)) (lf 1441184869865881632) (lf 53332690018385) (lf 3162371))) (node (node (node (lf 630801) (lf 3309875) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 131955623329876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7315628109) (lf 66528037642341)) (node (node (lf 46732801187861) (lf 3539297) (lf 46732801187861) (lf 46732801187861)) (lf 797232803100295312) (lf 119311307415701) (lf 130307900350637)) (node (node (lf 4093878293) (lf 10200743941) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 68725718605901) (lf 66527500640313)) (node (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 123709890961617) (lf 3178761))) (node (node (node (lf 385041) (lf 3473729) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 126459138850916) (lf 3020251173) (lf 3020251173)) (lf 7449731147) (lf 132506789388457)) (node (node (lf 1237015) (lf 3441003) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 66526963769429) (lf 7584211023)) (node (node (lf 2214846487) (lf 15435874309) (lf 2214846487) (lf 2214846487)) (lf 4094074909) (lf 121510733455565) (lf 1925339)) (node (node (lf 125906229436579) (lf 16912621692) (lf 125906229436579) (lf 125906229436579)) (lf 1630403) (lf 6913024067) (lf 3178773)))) (node (node (node (node (lf 1597575) (lf 3277089) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 128654135607336) (lf 11745419427) (lf 11745419427)) (lf 972891882010476680) (lf 130307766132901)) (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (lf 4228259887) (lf 16174948559) (lf 16040960235)) (node (node (lf 88520954929301) (lf 3506547) (lf 88520954929301) (lf 88520954929301)) (lf 12752044182) (lf 14564368537) (lf 1080995317645164718)) (node (node (lf 2214846489) (lf 12483354682) (lf 2214846489) (lf 2214846489)) (lf 4228341791) (lf 15101321435) (lf 770110))) (node (node (node (lf 581639) (lf 3195179) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 123157785346106) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1053962173398221003) (lf 130857454854342)) (node (node (lf 10134659219) (lf 3178845) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 51132995625029) (lf 68727060930605)) (node (node (lf 102815008792731) (lf 3473789) (lf 102815008792731) (lf 102815008792731)) (lf 16711622825) (lf 12765570287955624935450) (lf 132507057660081)) (node (node (lf 2886000675) (lf 16644104312) (lf 2886000675) (lf 2886000675)) (lf 6644342851) (lf 12986944728738600517712) (lf 3227907))) (node (node (node (lf 9887797121271134814212) (lf 3473717) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 125358956118106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 99516071190675) (lf 3391845) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 118761551593620) (lf 139104396091597)) (node (node (lf 10805813403) (lf 12080021509) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 53332555767837) (lf 1693419987324829752)) (node (node (lf 55528357437477) (lf 15033573472) (lf 55528357437477) (lf 55528357437477)) (lf 14295802051) (lf 123709622460577) (lf 3195149))) (node (node (node (lf 647175) (lf 3539267) (lf 647175) (lf 647175)) (node (lf 4094042157) (lf 138553766936676) (lf 4094042157) (lf 4094042157)) (lf 14027448523) (lf 16712081641)) (node (node (lf 10671562903) (lf 3195245) (lf 10671562903) (lf 10671562903)) (lf 11363464594523139899412) (lf 1549291054346960920) (lf 61030076833839)) (node (node (lf 6375596059) (lf 16107044869) (lf 6375596059) (lf 6375596059)) (lf 68723570810925) (lf 123709890928797) (lf 2072701)) (node (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (lf 1892551) (lf 106993846205060452603936802) (lf 3211543))))) (node (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 128653061865496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14564253893) (lf 55531981545509)) (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651620) (lf 131957099724906) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16040714443) (lf 1925227)) (node (node (lf 1302679) (lf 3309935) (lf 1302679) (lf 1302679)) (lf 103366442524836) (lf 14564368537) (lf 110620845065368920025317422)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 139100906021045) (lf 8265136760400524181660) (lf 1711436585126035516))) (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (lf 1663051) (lf 129757741613220)) (node (node (lf 1319057) (lf 3391829) (lf 1319057) (lf 1319057)) (lf 4228243495) (lf 16175079633) (lf 62129722712141)) (node (node (lf 7969714099905612644488) (lf 3424633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 16711884953) (lf 62129856716849)) (node (node (lf 87046200935750735069642768) (lf 15033171975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228358177) (lf 14967070927) (lf 141304224751841))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 136351925076026) (lf 101716168319113) (lf 101716168319113)) (lf 6241755211) (lf 1908841)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672361) (lf 48933972254741) (lf 110016824868412175078228012)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 87650737709102135901454371) (lf 11274616849) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624713411) (lf 123710025212121) (lf 3350935))) (node (node (node (lf 1417349) (lf 3440955) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 138553095848026) (lf 129204227498147) (lf 129204227498147)) (lf 15906611405) (lf 16175145191)) (node (node (lf 99516339658901) (lf 3359079) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286643) (lf 14899937478) (lf 9298240007367613317292)) (node (node (lf 12684894365) (lf 14228168788) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 105180088500219139439820828) (lf 140754200232120)) (node (node (lf 88255274414894044026257412) (lf 15704342545) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15369609413) (lf 9445746397715736690848) (lf 3162383)))) (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 98967321215016) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14027382921) (lf 59930162274341)) (node (node (lf 1433735) (lf 3260743) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 138554572243056) (lf 11879686309) (lf 11879686309)) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 48932092846101) (lf 3441009) (lf 48932092846101) (lf 48932092846101)) (lf 846777897163456660) (lf 2040025) (lf 132507192058063)) (node (node (lf 12819095707) (lf 10200743943) (lf 12819095707) (lf 12819095707)) (lf 1135011022027194524) (lf 1826911) (lf 16980484317))) (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 57727649128487) (lf 126455917625396) (lf 57727649128487) (lf 57727649128487)) (lf 58829979639883) (lf 13208364209916567371846)) (node (node (lf 1812111379) (lf 3539285) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 5704933395) (lf 59930565189677)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 51133398278219) (lf 13577312605488510795824)) (node (node (lf 725166411895472272) (lf 15435874311) (lf 725166411895472272) (lf 725166411895472272)) (lf 1441185969646010416) (lf 53332690051161) (lf 141304157634784))) (node (node (node (lf 6198790635083801870468) (lf 3195187) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 125358553464916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7315529805) (lf 66528037642343)) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 12544182333624451366932) (lf 132507057873069)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 34638710399019) (lf 51133398294605) (lf 679987)) (node (node (lf 93469629776035) (lf 12482723857) (lf 93469629776035) (lf 93469629776035)) (lf 46734412128323) (lf 141302345490641) (lf 3514795))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 131956428636256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7449747535) (lf 15638257833)) (node (node (lf 6641530511650192507012) (lf 3539303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834773) (lf 122060287819926) (lf 7584211047)) (node (node (lf 14832607389) (lf 15033475168) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 123709890977997) (lf 2072811)) (node (node (lf 125905424130211) (lf 16643981329) (lf 125905424130211) (lf 125905424130211)) (lf 1630279) (lf 6778806339) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 123156577386536) (lf 11745435815) (lf 11745435815)) (lf 15638143173) (lf 13134568224772871192612)) (node (node (lf 1695919) (lf 3293515) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 12396644407632502292496) (lf 13355938164705535279146)) (node (node (lf 84628054252196339615170568) (lf 3359091) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12752191638) (lf 136904298930389) (lf 1080995317913796814)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 516143) (lf 6376087631) (lf 7449862207))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 138550545711156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 120410416455883) (lf 13208364209366475784230)) (node (node (lf 3422773267) (lf 3359067) (lf 3422773267) (lf 3422773267)) (lf 12819226791) (lf 1744981) (lf 62129722662989)) (node (node (lf 10404224882845128286226) (lf 3391869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416622745) (lf 52232909840411) (lf 141303419363537)) (node (node (lf 2885984291) (lf 16107044871) (lf 2885984291) (lf 2885984291)) (lf 1597507) (lf 53332690018337) (lf 3187075))) (node (node (node (lf 368669) (lf 3375413) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 136353669906516) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027432139) (lf 62129454227497)) (node (node (lf 83417800140907063963435012) (lf 3260771) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080961229026328720) (lf 121510330671253) (lf 139104396091621)) (node (node (lf 6241361941) (lf 10201636888) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 68725718605853) (lf 206716307046488)) (node (node (lf 29140078338083) (lf 14630469649) (lf 29140078338083) (lf 29140078338083)) (lf 11953868503918561476612) (lf 141302345474265) (lf 3211529))) (node (node (node (lf 647185) (lf 3522881) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 128658162139236) (lf 4094009387) (lf 4094009387)) (lf 6375989319) (lf 16712016101)) (node (node (lf 10256524826167014998022) (lf 3457387) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363464596172608782372) (lf 53332287332377) (lf 7584210991)) (node (node (lf 4228128799) (lf 15436128358) (lf 4228128799) (lf 4228128799)) (lf 8389107765) (lf 139103053766869) (lf 1925307)) (node (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (lf 15503777987) (lf 6913024035) (lf 3195157)))) (node (node (node (node (lf 1335443) (lf 3457315) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 131952670539816) (lf 127005338427555) (lf 127005338427555)) (lf 1044949476048404616) (lf 130307497435301)) (node (node (lf 270353) (lf 3260753) (lf 270353) (lf 270353)) (lf 7449485359) (lf 132506252353743) (lf 1071986469458493610)) (node (node (lf 101715094462613) (lf 3539315) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 136903762026649) (lf 1076488969238724782)) (node (node (lf 6509830175) (lf 14227767303) (lf 6509830175) (lf 6509830175)) (lf 12819325103) (lf 123710025195727) (lf 7382745150))) (node (node (node (lf 1122439) (lf 3244331) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 125356808634426) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1053962173263995074) (lf 130857454854310)) (node (node (lf 10403094675) (lf 3277149) (lf 10403094675) (lf 10403094675)) (lf 3288719401) (lf 51132995624981) (lf 68726792429645)) (node (node (lf 102814874558611) (lf 3506557) (lf 102814874558611) (lf 102814874558611)) (lf 16711622809) (lf 12765561280206010400794) (lf 9445818464107210014928)) (node (node (lf 3422871587) (lf 16912449543) (lf 3422871587) (lf 3422871587)) (lf 5033746499) (lf 12986944728738600517664) (lf 3252619))) (node (node (node (lf 1286289) (lf 3506485) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 126458467762266) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 117108257235091) (lf 3424613) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 120960574849172) (lf 139104396091565)) (node (node (lf 10537361557) (lf 12080685108) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 68725987057741) (lf 1693419987324829752)) (node (node (lf 55528894308389) (lf 15301640209) (lf 55528894308389) (lf 55528894308389)) (lf 15369543875) (lf 9445746397716005191888) (lf 3244301))) (node (node (node (lf 385055) (lf 3178821) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 128658296356966) (lf 7315267629) (lf 7315267629)) (lf 14027448519) (lf 136905372803241)) (node (node (lf 10671562903) (lf 3244397) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608667668) (lf 1549304248956297240) (lf 7449960527)) (node (node (lf 4228112407) (lf 16107217008) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 139103322218701) (lf 68726792364093)) (node (node (lf 6641602578041397330052) (lf 119856968712216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13893165251) (lf 1876069) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2472487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9525fdc711043e18fa5fcc72107fa2a4a5f0c40317c12fde200863d09e21c44387810701312fd623183ec97e718944b948f18ee2164453247d38f1224d43e988f1122e1a4c299875097e30fec31e4bef8a0e13b25f6c58f16e31ba43cc486190c22dc43ac4beb959e1d5a5f4c74905621cfa5f3c7c9124a1d5a5f2c21306312f8e2d183f909dd2f86387863c97bf15ec5d2c3e909c12e6e4bc86ab12e12d6e5978924969f01340944b4d868a1d9a5a0c5270ed1251e29387668833106427048a78056009c32882cb0481216657488da900f25d458a89708f9f082431a410b83f619d4311400181ea042c4a3898100020cac0158029004e1d6c492892d0f921f3c42c880705fe0bec08d83a70e9e06945a7896c8f7f07ec33a81758d92188a000c94713020cc44ae810b01ea00a40138001128a1d6c492892d0f921f3c4538807023605d40d280f912da1ffc3df87eb168225d45a689650a122e6a5a8c46d17492d360d2896d169a14041c884eb063a168c5ad4b4196820e4418e831704120cd45a8895897bb0ff42114b718fa224ba3f8c02d00522dc23e3c0850f8e1fc25a5c36d06a9251e07a8b4b0a1e251a5ebc8a7127223324a3c94f128e0c8c196895d12b22ddc578821709da13ac244819701312f563a784ce9697143c5a5817f0722042c07a894d000225141ca839712c203e45bb87ff063a25743df87eb010a11a45ea8ba112ea2d6c4b681a5176a0ddc3b989849697143c5a54bc187de13c25a5c0f516952e8e19c8768960b1b64038410b8216260407a84f912ca13cc5a580f5129a00044a2817f072e03e43ff87bf15ea13ac3f583fd0b1e2e8c04248398fa220e2085c10b160a2f025adc94f128e088c5ad4835925220d25e0c4f317812c1607a8001128a2f5c0bf80f90ffe1efc3f584f3129a25141cb808517aa2c143cc4b5b96b60262582c7030dea25d44be8b050f5625b25edc197056e0e8a5ecc33d0d061da25ebc4f316952f562c784ea97a72f3c3c24bd18e7618a258ac02d00562c5236fc3e90c411b7636e86de979f2aa442d4bcd955222a25e5c6ef179317ac3174bc78bd618ca5e2c5eb0dde19243184bc3843618fa5e0c02d0056009c3b38763067a191c33e866b0cee25644be897512e20b2c2f582410c2a2efe46e8832977b1c143cd4bbb87fa18f25dcc591176f1bbc3cc4bb5805600a4013811b05fe200e5cf880297670adc04c4bb1915217145d7c7cb119d2eb6332876297570ce43b34ba9973e21c25d3c5930b862e962378798974725d45d0c7030f312e7e49c8858973b14242754b9b96ba25a45ccc59d09d5237649c88dc8dbf1b7c0384b97925a2e564698806972719f43b14b0589ee2c125c8c3fd09dd2e3e37c8636971b0f9426c4b8b8f96249a405c93110152e26493892910e52e1e3ce847b0f352e1604281390fd22036499880c97071ad43248ae697030e443ce43038606189a5bfc6f70f352df63d3833916f714843b34b7987d601c25bbc339062d20de1b387848f9b1f3441b4b758ea2215c4a1891687c30f8426c4b738dc601c25b8c55b09a52dbe3818b6d8b261e625b5c58f0f312da620084f096cf1e145b2c92516c724e449b4b618a0a1da25afc5050ecd2d76016802915ed2d6e2d284ea96b3143c3b14b578d062cb25aac68316552d4e2c8879c969b06945a6896c96a3194c015802715e72bcc11e4b13962620da5a0c94d128a1e743cd847b16812d3e0168029124a1f2445384cf12ca2d362808b4b89d62d262c7879c968f1ba43cd4b4586c20d4a5a1c6830ec92d063828084967f1f444304b3d8a162bba59ccb39114d2cee42c8b398f922cde492875a966b249449c885905f52cce19a8318915b1f3c45648e18c2a133c455c8e1122622aa598c8ad11a6217a597c939114d2cb6287876896570d0c3b44b298c2a2c9e564885c964b17cc37c862e96471bbc3cd4b1b8bd62c6a590c6b512e12c7e3178b1d95d2248a58dc02d00561854567875c9633249c494890e962f15343c24b158bd61852589c91312552c461ca83ae961f0a9c3cd4b0d924220b2585c35310c71f4c4314b0985b22c1e015802905f52c164b28b0387fa2bd2579caf3106d2c0632f876295ff146c3b14afd87fa1902446c92111192bee2f9875095f30fbc3174af78956133a57ac50309d92bce3e6892b0eb92b36566885895e30ce418c4aef8f561d8a576c811108324144204aeb85b20db417b4ae99286239a573c5eb0c252b9628284ea95c70a6c12e4ae1912624c443f4adf8c4a188c23286db00e12b4e2458ad295bb17b4351869495b717b4355869295b317b43558ab30d262b5e49a8ad5928623c2569c2bb01312b462f6869a9063239c4a18830959f2374566c93912492b2e50080d3145523b648988ec955f2abc0084ac98f9a2382563c4f309992af600881e115792b1628884ec95871fa43ddc05d0f761f72560c7b500212afe0088abd80ba1ed449887da957719543094ab9810a125c55bc7e71262226a55ac6b515670ddc3c14ab187fa139a557c0850f7224cc3f44aad8fd20212555c78115531f2c49d4aa7867604aa552c10109d92a8e327875895430ff454fc21b0c812a7632a87589537193c3ab4a99945e193c5194a9794a2193c52a4a9587d21362549ca9314f62a0c3248a8c95272a4c53a864f14f12a4e32586551501) (ReplayFast.packedGroup 6 0x279402f895306720cf44e680ef1392301c26e893b079a24a466988df13c217ac3268c98990302240438953131a100401182210ef227441d1883706ce0e5418a8937063e24e465c4ae98d6a2f2c57487808e3b1d1c02f80630e3a336466a87571922163464089e519b7140c5584c918e8e02ac0538c910b0e15b44ea87470bae13ac0808c71138933662c3874709e613ac08089c509f613e44ee856d13a933564fa8549124a24e449b8587106e32fe3bc89d0992314242f34c818c9627842818cbc97bb04044e2478d8d6a1e0238ec7710b0f1d1c05580a700be018c65f871d0b0e162c3c685e68e3b32fc4ec87470e3a15ec4ee8bdd13da16445588c8097bb32fc3a38ab117ba1e3438e4bdd93ca1c742bd89dd13b216443cc86cb815602a437486f90e8a1b2c4f448eb922221d23e4c66b0ed11c7638e89e1197e1d1c05580a700be018c2a489f50b12179c5ee831f192227b435a8781127624a44758cd913e23354273876907de2f2c4f2866d13920cb419089c50f92273266ccc9f17b932463d58c9f13e12f763a380ab197e029c02f80630b12179c38e8bdd19aa32444f84cd593c21eac4f68649191932465ee8647015632fc38e89e1014a192c6484bdd8e8e02ac65f80a700be018c2c485e713ea1c744f0854917ba27c43d589ed09ce1ad41f78781127624a44758bcb19192f7638e89e113ea15243ac8925127224dc3c088370d5632b44e847eb96ca1d6238eccbf0e3a017c03185890b1627644fa87470a921fac3a380ab014e179c3d6867317b91fae05580a70bce1eac57284e707de1faa416c39106291fae4f68cd513a21fac65d8cac8fd727b44c5809b19b22794377879b0f32060c1cb8597010a1fac490882d195a1bbc49e891311ee24ec49488eb0d4a17cc5c786950c5e06f4328820e99b30224045865f0ed21ddc188871b0c7d335e32f863e99ab0e543cd86e90dde279432f863f06221da2669c67717b932f63238bdc8e3b1e3438e4c919922108a38ec71d197e27643a380ab014e017c03185e70b0e32f44f68cd317b932f605580a91979334e669866113c9334e05580a70bce2ee44ee4cd18b221e62488c91312212f761f480ab014a109238eccbf0156029438e89e50cc22f72666c75716b6132a38ecccd0112022c315871c999b32fc3a380ab014e017c03186d7199a161c667c6730dbd33363d485e6997f142465f4ccb83f633263318624998f1a8c662c5ed0c25330e3f58084963f2c7c3ab4cc18cba188265fc05f00c6140c2c34cbd8dae1d12468c8d311a132ee3528780997321c41d84ad795ae1a5265bcb650f151f2605380a5068a147c3e44cb58d42188a657c36d0f093296333867313ca17ac4f04c6d953a1ad45554ae995d224d2485c94312151f2e1f489e08f9303ac096474798da1f2c4f88c9f0f9232bc4f687cb13e2163c05580a90eb2191c3a387cb194a32d23e4ccaf13da32944fa87cb0b1e152405580a9124a1f2449b87990f021ba43508745196b172c3d74cb395561d62657c58f0f3a32bc1ca89d08f97329463685050f961da43b385cb196319f43d847cb98da141465289f50b1e1524045808706720cf44e689c906ee1e1449d87cb11be1e643ce86e9072a274465789ed19621eac2a185aa996302ac05487630c8e19943a2867113ca1a8464d89e0995f315c656c77713d132ae2df878516c62332654c0a7014a0404653c33f02553296636808b010e15dc2bd85aa99471bac2f9862e9943031464e4c9f814e029418f8331138a0404283812a97df04045f7492789f6249a64ec3cd09b9326e0ef8ae69933077c30a4b4d8a262d3264bc4f50ead32563d28c938cfa2d62648c3fd13c9323e5db8c8d93ca322e05580a519130ff4335850f0845321e27a8a9a990b13dc0d285be9907034c17d4c81976e279263fc92911d531f6335876298f713e40698b3996721332636cc6d0b1e31e63b989d118ef0e543ce4c75818a1342639c101025531c627c83310eb531be02f8953020204140784c6d80c6017c2c6859d0b152ebe05380a5063e0cc409589c4924f0cc40d2875b0b7e2ebc4934c6b86be1e12634c1df05fd319e165823e98cb0b2c3954c638152029419e8bfc8e8f2dc43a34beb97d6184a630cacf0c25317e110864498bb08843204c5b8dda31661ca879a98af1bb43cc4c558ee61dc44e889d918a70e545a9487796760bfa3e8c7d110ed314661a8aa99552237a627c339060d309e05480a5184d313632587569897191c3ab4c498cb21d5a623c9dd188b156c3c04c438f521e52620c1a5187f0e541d84c3d895a12bc55f4c3b8bda1ab41ea8610987308c408d4c378cca1e943b24c358d561e0a619c339061530c62f686a30caa18423dcc9330f7130be0d283b4985b19bc1284c2b83462b0e561808498530a0413d83b4984f0cf412b4c258d361a54224843298470d0c12b4c21819e0be260fc6f913d1307637c863098370c9416c836105ed3066337863c8fb71f6c02e4c1787221e6a60ac377064a304e605878495572aac4934c1181a61332560c32b0eb51ede3db8ac0981f2aac4544c0d927e22b42664c0b927630263e589270eb52f9e3c08be7126d301e1bb8784980b034c17c4c038c22300655588de920f021438387ef118e241a562c10115891e7e1ca879e912724c44494bff878e11641f64bfd8436)) (q (ReplayFast.packedGroup 6 0xc418549b187ba10724d6c6570cb629ea4d4c6a50d6a29da4d2ca6909f6280a4d0c4dd02da13624cec105062d26661b686b512d626565e787829323011402186449243072c490498d8cb61d624c3c33f13f125ae0ef8aea92a7192450d494b86160c2414982009287146c3e4493985b20c840ef82f69267146c498c6770ed124a60d2832d0769248614581fe923f0774573491d8c9a335248dc6491795245e3258b1a804725fc011491392ce244a482c987120923f64b788fc91b3260c46c48d792f6235a469c95f11a5231e4ab88c6917325dc45c48b792e622da459c95b1165228e4b188a2913f25ac44f409992a60262436c95310d900fe017803e80930274024404b813a012a024c0370091012e01b804a8133252c04c401d803a026200dc01b0131006600c8098804726e401149139342008a482c9c1004523f64d4802291b326f401148d7936a008a469c9990045231e4c88022917326c401148b7935a008a459c9950045228e4ce8022913f2694011486d931a008a047c08f004502360468022808b011401140438086008a048c09100450106020802280bb21b402e401190da0042042c8c701091f0e46387c2912f231c44b45fd920a17f23f0c9050fc11f1648287c48f8324143e04895920a227a447c905111d12d649084b48fe724843f947bd92421ef243ec9211165209649088248fff24843ff47f992421fe23ecc9210fb1204e499881290f724cc47e48799266225241ec9331079208e49988228fef24cc3fb483b926220ea414c93110512116494884490d324e4673415b9272056a432c9391171215649c8864903f250c40f4853928622da143c879050d1fb643c87ec90a321e4434480990f2202240ac8d310291f9646987e48177234c05d41c79226071a3a8c91f0ea1213e48e8750908b246c3a8481f922e1d422fec8d70bf9205e46c85fc896b228c25a43c390fa0f0a40ac87b07850b8e42982e29027213c17147f390a20b8a3f7c85505c50a1e4228286838f207c0e3415b9026056a3f6c81702b51f9640a815a81771fcc05d40858fde02123f0c7ed010901763f2805c8fbf1f7c02e47c58fc20172008c7c500211f0e3e180108f831f0400847bd8f7a00426a9c64f0c8e194c50f81fb07d21892574c64915d121662f5885897ef00745fb47b580561ed2676c5eb19d92e3e2f98b8e99e301146784c9b8c9a326a166c0a10599069e04f81a681b300a406c41e78056079a0f1c02b03c507a601581e883cb00ac0f240f9807203e207bc03901ed083e01d820e87e700f41f943d9805a0f621ebc02d07ad125e05184968093009c024449981461262025c02700950f6e01683da81af00a406b4ca98cee2cb2631c51319512fd63368c62895300d45fa42d5815612a2077c03101dd03c601880f081e700c407941b381520b520d7c0a7035d013e05381b2807f00fc0274ae384e62b8a569c04515a50b5e05482d6840f00cc10341b1814e06c2112c04304490fb601a83ec840b00cc102420180660802101c033040507fe01981fe9a4300c469043c788b20f1a5ffc03517fd354633c87688f6b17ac2fa85f7002207943da89311041353e0d2832307613536376879a95f7100c32249199272246457d4d4b809a108a47bc91311ed35266a0875a9a8f14242734d3b809a04b2479c2f710b724a442d47e9927223ca3eecd3f0dfe02143f489330fba34ec35986b100b935161ef83ca9a870f9c3144d41926e2492367c6cd0d9e01c23f3c7e701090a36146826e9a7f158469ec37f0f0934ee3c1878106fe0df42af805c9a7316543ce4d37819e0dfc17c4d3582ae0be23f1c05d118e1f8a699c74b0c2134c65c587589a5f1a843134d2d8d4a1e0a695c54d149534a61f784e69a1334243944d278abe1e023dcc7b9002122164638884910724844414d258dd21bbc5dd8a509a472274440c9331101348605f815f01e5347e2a687809a3b01342124d1b8eee09ba49bc939126e1e0a68cc4a10bc1345e2c88d158df21e62689c499156f2adc0424d1189f60462687c3df0c412e5e5cb81189a1b19e43b2490b8d6a342a473c90b11cd342e3958d098f06341e5b1890c9a0b0f9c3104d038d421cca582c6db1609222649888889a03184c30c85ef07ad33fe10d831499fb195c6324cfb84420c7267cc3fb0c8133de49d88cf0ac21e140a885be99eb285c5378a3d19e70b2c5884cf187422b4a2c0c5850b0601c22bfc57f0b0201c2124c54b0b22249a123c249048e1092677c197074533b63258759163a18ca675c30b060e05ac0784ce986ce290a673c9190ea133960f786229767010c5d94ce3806200d426e4ce18ce218a2401c80305f1337e28284da99ab077c66a8c9a99bb064c2784cd98bd617b453f47e792621f9a66acb2705ed0f1e1e3843a99a7146c53248598c5e21643084cbf806200d426f4cb985b20bda455c4cb11561852658c6ab0f013206165873291bf146c66948a9925222a2402c92911bd16362c387710b191c7649488048b1b1c744f885870e8e15242c6856d0a1627542758ca918de27144fa806100be32044e6833906121de41c64c8186ee034c1918c07127624a442d82f905b232fa2c6c71d13e2161c3a3805f00c615242c6850515ca139c0828c80992319c43b44c8193ea141465489c513ba06946408c9119331d9c65887689923) (q (ReplayFast.packedGroup 6 0xd4c17a84ce86b738d41ad84ad09960ef4434435b8f821ef44088cc302720a941ad4e3b8eb624945978b3909a636e41ea87da9c731f9c55687db1bb20f542694e378fce330c55687db1bb20f3c3de8e35895e033459c43cf895a0f3c2654e3389e613d4718cda9141538be7148a0a9c5b282c4e1898f0eb6249442a83551bc60d4a715c6730e8138a6080851109d5389e5a885bc9c4b13d43ad4e239c32097a710cc631389387e2878c7c95db04e4576825e9c3b29e43768a769c37143c2124e19895a385e2fc88449c2b034c6a78ba905f1384e16c836b1c23035417c4deb96b237ac3b88dfe9c1f007400c80429c1b0be40a583549c171a54224869a9bff2a446ff8a229c13203441e825f06b202bc09c4e078d923802702c6d50c4d380e1f484de9c0319743114dff865227cc4df8a59072a1e6c3ce847b0b1e16546e287590ca6336c5424dfd8d6e12543944dfb8bda1ab434a4dc5924a24bc5cf88550fa20b641ca83611b8921860ef865910c232e26fccc57151937de0ef86189beb163c63b4df390b62e2c17c875b018a37c627984da9bd72d643b88a591446141457f8deb14fa19c432f8a8f150a37be3778c589bd71d9c1ca893906c22e7c4388d4f067e28326f2ca8f0dde2a126f1c2a51709371617c8355075e353c1d880af02920afc06c87f9198536ee18f83270ece144c4fe4d75815e35d25accb591acf36ec5154b599ace37145268a73142e2d6453883291bc62cfc49787590eb6191c32984f309f229ac5008bbb17da37ba6f1ca4d142e296c6f58a69065212ac4ed896d134e0b646f28c770b1e165c2cc8de305f607443b78a6d167213cc27c8a011bde1d64492892b165e096c2688a6b079a37b633086249bc7296c2cc85970b1e293450b83290956276c4b689a705b203340698a011bda13cc6f78759124a21a46d385990b2e36846f14def942e194c53583fd020213ba6f6c9db12da269c16c875b124a2cbc43484cb077a369c6f1c5fb0f72378c5564de5942e375c4ed896d134e153c2a987bb1bda165c2cc876f1bc937b64ed89a70f3a1e643b7839d073629b437f8aac9bd70ca425589db12da269c16c81df0cb21d6449288dd173e21a46eb82fb0bde17c42f585ed01aa03345358a6d0f6e1f6c1ea86190d6e29bc6f4c3fd0cce377e384863c96b3359c6e28a4d14b612ac50b8a7305b237746ef8a691b9228040698de910ae207c3b78a6d0be629ac32f8b589bd30b646f3c36105f137965568a6d1bc70e6c6f0c7010f35377e50b82d91272215c40f85ed1b4d377618f83270ece144c5004ddb8cbe19c46eaca6b0dde29ba6e7c44b0b89371616c8d671b6a37141948c770b2216542c98a4b12d2268c4eb8a6709ea1d6c4928b2f173e373c5568cc31baa21a46eb8dd9099613341de80cd0f7a06ec60d4dd98aba15643dd4dd786520da616c83689bab292c4d18969095a12bc3de81d31835374e17d84c18e96130430a4dd18eb21d6c32984fb14a2371e4fe8ac587fa2b126e2cc770b22292c5328dc71b89373e1cd879b0e0237363b78a60901320244774dcb83a6076c61e4dc78b22163c16c8dc713fe37262898d649b8f077c19380d305f62174476850f18fa324c2738a5f14c60fbc48d4dc594ba370e2878d829b83197c3124db9895a12bc3db4da38a1e1d9a608c4f71821359e6d18db914e6285c5348a2b1ace36fc5384d678a0a1d9c57f8d671b4f1dbc5364d678c8e0c7c28282d9142e077c2f68da710e20d2c1ca83610f3633d437c8d669b7336e46ddcc53145112ce25987bc9b73368c6da8db91b7636fe19486590eb224945cf89389b7b1b1402e89029b7336e46ddcc5314b936e663b859114ca14143b3839512720d845cf88711a9e0cfc4ff4db78a0a31f26dacc53142936ce0808b029b63314c5334daf99b6297a6d6c9e3135e2b0a6d3c8dd173e185465082fa9b47361463b858f1b4e269c539896d13b6285c52d8a7114561dbc19485970b3229b466d8da314d536ae2838da9820213aa6d3cc770b1e36142c88a151452299c53283290ede298466d850314be194c37c85f30eb224ac4768da59a5218ba6d1c6530eb2249412d892a9b4317e46cfc4b110d1096e47682d90be621a425984b11b3a18c437e8cc30f7a096c0e981c69b3b08341058aae9b371b246674d978cc2365a6cccc1b04660eba6cbc7990dd22eea6caccdb16062eec24681950b55364e1e686250c420a540ff4d918dae1cfa6c7ca211aee2a326c6c2cb075d186e30d84da9b17040418b436986d236260ed82f69b0f0b2c4944d858a0a360e33b87628c371364062861b05f20d7c3ca4d8186521d6a6bfca5318ae29526beca511a2a294a6bdc3cd03a218926bcc6710c4535de1658321075d35d609c80d90ff2203a6b9c65f0c7935c61ce839b158535be33287649adb147c6b24d6b826a2afa6b4c0a3013e170a6b3c66514d527664ec801d0032006c44f401187b200444434d65867e1d9a6b1c2d910d1358619f87648e4f1c9c24c4d5f8ab235761ea84ca9ab720345564d59865e0c94507493986c224e2478c8f114e1355e24084890845124e24a8493158535565b28c3499cf0ad415c81ce843f087c3224cd58cce18f260ec045008213b25e5c1a50b812c6e2f98c1c93831bac34949bd99b21aac30849b98bda18424d4c9a9150e1aac53c49b58066) (ReplayFast.packedGroup 6 0x17f440f40098ed614a44a383950012284c1de879d063e39dc5af8a209cef0cac6ddce8513ed0ef63ce8e0d1326271c16c836d0b2a164c1de893b126a216c43182f906aa0d4c3cd80af1bc50ef62c985950b1e38344c98959138e0db465787830a92157c2d783bd0eb62884688c50515fe13645dac40909cd0ef616c8925173e215465c83530f360a0c1de400986420022420c0af01b1200e00d88d8896b3a1450540099b7614a416c836d1c1a3444002893b126a216c4318b0719720da417c896b06aa0d4c3cd879d03a602bc15285950272203c40887f91082036412f86f90d22211425a80091d26277c4f1865f15fd00163ce8caf0b6616bc2c7854905b20db45da8005013a36ac66f8ae51386031407a88030231001665785b30b5e16542c7836d0f062c2c2af8e0d05b23a3c3e28005007200dc4088dab0272263c1aa81190e3a219a706c2d906da38326e8c4fb1581344629482d906da374449d89350e3a216c4318b0719720da417c835506a61e6c3ce81d3015e0a942ca8139101e20443fc87ff1082036407c825f0d22211425a80091d26027c04e8d1113dd37462948caf0a9239dc6e8879c9d2f12642e14dd1995e0db42c785af0b6637445dacbb51b5625526e8ccaf0b5e3a34747875b137536ee6e88dbb1d2d383669f893b126a216c4318e0c9d2f267c4e989650a520b647408d371d2b3a4c3ce4d379a7e2f3c69b4e938b26165416c836d1d1e24ec49a885b10c60be41aa83530f363a460638de29d1f164c2ca836d195e1e0c2af8b0b0f761f8c55689010f360b641b68701054a1bdc1a986c310ce216c4b54b0b85b22c2a740cb491d0137464e989650a52295c1948dd11d1b0b641b6892516c62e7c42a8caf1a7e0d543ce855f0b2a35ba745caa90f053a2633986249d0f1be45414e858b1e36aa741c68f04bd000601480270002045a740ce4d13f939fe1f486289cfb0fa426e4e7b820204a273ccb510b8139de16c836d13de274c43089df1c4e1d6c4928b9f05f203147014e2789e62a526eeccb906d2074c55f4d6f85b20da417c87c5015e204409c4b3b9676375a3b5c947072a1dac50b8e271ade37743ce82d906da05f41aa88671ce7216c17c80d31b9228026b7ce27142e39cc73b831f0f361bdc3828a6f1ade29aa73bc79b1ceb0b641b686f70e0a0a945378a6b06a61994433885110b6250465c896b0f06074465a8a689ce7389c50b89db12da269c2948ddd1c8939b616c893b126a216c422886306aa0d4c0e2869104be015c0ed8139019a0bf2722cb871c630b641b687e10fce20447188caf0f06158c2b287db16170da413c8b0b10ad38c616c893b126a216c4318e7506a9389e50b82d906da29c41948e27124a2d8c42a878306a61e6c345877514d9389e5388e6d142d1dae29482d906da156c657893b126a216c431835506a61e6c3ce82a50b1e16542c98e271c6213cc72289c713261f8440884e71cea0ff418f8a1b0ed61bbc33e8a1e9c8b24ec294836d06420a9442d82d919720da417c8e7503a612ec408884510821a4412f4e318ab632bc49a879d0b2616543cd836d05b2218c1a982a506aa24fc468893b10b622a429487f11ce238c44e389930fc22ab4408813901aa0bf426681b71c9538c64548e710f3a164c2ca858f0f360a9442d852905b238c41938e4d1386263c7224e6f81aa0bf2722c7e1155a20447394e31915239c43ce85950b1e1e6c152885b05b232e4709836905f2074c0698e4d1cdd389e2c985950b1e156c657893b1716389c5108e451c49389e2948e2709e613d427b8e309ceb0b6470982f9019a04e2713c55b195e24ec42d88a905b20db43f88e27065226ec4f78aad101a39c4739c13901aa0bf426681d31c9539c625780cd0999389e2ad8caf127622a43f8893f11a22e2c42d82d906da389465c8e1306d20be44dd89ef03a603347134e6f9386263c7134e6d8eb61d6427c865314022b145354e6b86520b641b6892512462d8c5cf8855195e1e0c6eb8cb91c260be422a81d3019a12fc3ed87df0f7a207c405883b0bf204e4730c25f06b1389e1e78b598b26389a1e7c7e7079e2ab24a3cb59128e3982734c5ed1461399e51986ef145d399651886ed1465398e5198d4d146139863b88a369cbf06944fc40cb89ea1f9c5568dd91c962ce426583d507a61f6c06587b89cbb199c5dd4e5b89ea1f9c5568dd91cb6392c59c4e5b81a203241e7c7db079e1ee272cc3fd09e1395e2f885ef0f71251e5ac89470ee229ca72aca6b0df229b2729c361072a0b6442b886306aa0d4c3cd879d02fa0a9423d8e498f8e23242cd4deb94de1bb4536494785b22d646f58e491446251c5068327072a3852728cdd91822392e25684af0f7107360e6826c928f288c725832915220c7c4a34e4b944614a47258dc91521393e2c78e4d8a2636a2725c9f3137e13d43ad8925173e0e5417ac2f5183539263b88b589c8f035406687db0fbe1edc3ec820b009208f270ac3611c2939161958e439c7a27da720ce37044213c42d38e0e9c7f14441fe84ec9c7b163c7144e378442100c7074dcb813a028412048178b1e36a21dec2a515850d6e27a875b124a2cbc71b42f589ea1d6c3ce85930b2a1e6c4928b9f1c26215459781d300560b641ad8855165e076c0e981df00560b642ac8dd91b961f8c55688690e021c141528817077a)))) (q (q (ReplayFast.packedGroup 6 0x2bb612d800916762bb452c8395064238547278a0c9c6708245e24e098cd62eea576c2d90f4a2bb4760839506c20c8416583af10e621c442d885505f232e41b483550f3a1e6c5c3814b03a605f42c886f70dda268c4eb8e091559349619f87c895db34945764db191160fca3e4c5270f91329e0808513194d2bb629482d91b6231dc2ca839506c20c84165879b075e1bdc376887310e2216c42a836905f232e41aa8353015e052c0e98aec9b63393c5044d25864e36c419383950f361bbc70a8a510cd634926ffc50f156136c67198a5496772cec6ff8db09197214c4654d77872a0d846bb4dff9bfe0e543ce858f0b22379a760cc5314c537fe0048dff04b53a4623f82d49bff0c9c3d2839505b21e743cd8b870b2216544d189d714c60d846e28dff0dee21cc3f0885b1022308417c80c702712cee1ca87710f3a163c59d879d0b2a2e1c3cd89f3137e14a416c832706c237146ff887310e2216c42a8c2105f23a441a94ebf818a337a75ec51b15293aee2828ae509ce3a9e082850519be136475380ef078a151c03687751d73121421d425b8012096c3be87ae9d6f1b243104eb58ab638945b28cae9d670fbc5f74eb18cba1b5c3114dc5872a369e1b08d4e9b330d846cc42f581ea2c0a12dc2f51b8a29cc50b8c770b1e1dc452d85990b2e29c419489db12da269c66d8a6b0ca61d64492892b04b6369a6e2cdc518ed3abe3f0881c8b87170c22685be9d5b088c3224eab9b522812754c21d06293a9e0af80bf01dd37166e288f1152137fe16c83611a9e0d5442a88709b8b0bd425b8dff0b22371474ec7711429371674e832b09f61d6c2c985950b220bd425b87711346275c6e24e9d8b1e0bd459d85911d393a8e1b083549d3b163c3b88de69a6b0b6469a4de79b5627fa59dcdab14190bd617a8a7118ee285c1948a4d05b22cec06984f91bce360271ac6611775378e16c82f906aa0d4c066817d1bc5359e2798da8967738f450042f5967631dc2c889a313ae28545258a65072a0bd259dcb3b1ace31da69ac36b1a69359e6b387711445359e2d785930b2a359c1938e3513a6267c52b8dc51b0138be22a87ba9acf163c7178d669c8720f412f4e2f8b1e38bc7218e291385390e2c78529072a0bd4714898e85eb0ca427a8d81124a2e7c17a4b3b967631dc16c8e431442284c19584f51582034c6f3c925173e379a721c5930b2a0c9c71a89d3133e295c27d8dc51581308616c836b184138d61938e33872a385616c8e149c5b028c04f809d0b8a046c38e88ce96772cec7218c769bb724ac4768634967731dc2c78b3b1acf38a44fe4b3b8b1e38cc1ca879b0b1e359c59d8e2e9acf164c2ca852905b238f450583291c6a0d847164b3b86521d6c5668e12928f0ca459d40098012251c6b34db586de1e0c13c83529a230e741cd8aac928f00244a38ddb144e36d474e8c770a92163c6884e9d9bb6289c5158e9d13f220dc4a087d11d453a96360891e9d4714143b3831f1d430e5474c4e9d9bb635b45134e7389f61d6a6dac009146a251c6ed8a27145639cc63b8a0f066613ec3ad892510aa2d8c29489cb132e25742c785950b2636d42af85611d421e6c74e8aad101a1eec1b7878304f20d5e1a9835705c204e2750c9cb132e25741cd8aad0f760dbc3c186b31d1936d6507833309f636d43ad4e9d8e0a336c5174e739bb6289c4fc8e8518ed376e6b38a0f1bb60cb473989f9146a393e1ca8e4f0f3939ce6ac8ddb9456376c51a83951ce625043e8879d0b1e39344fc8e9986ce06941d84e73872a39cc3ce4e95939a006400e801b11a539ce5158ddb146a156c3c2837106de1e041ca879b1456164c2ca89cb132e25747398aad0f761ac4746c775146139ce37487050dee28bc51986651775376e515855b1c4a36d64928b63106d00260048ddb1b6937c65b18cae9bb70c846ed4d2b8ab634aa6edc0091bb636d66da8a169bb7002416c894706da3a3452d83951bb6215c59f886312820d543ce852d195d376e1ca8df11ce629344b58a690f36376c57f4e7394b60b641b68551195e39cc49d4df194b60b641b68a711d323a546578df110ae218c74e4df186da0b6417c80c5195e152474f8df10eb53a7e49288551d3b0d54296879c9d3329c45268551195e3a5649d8b8b0eb21e6c32386530dd22eec5354e8d8012251c74c839516a625a44eb8e8d1d3a29945a989d7134625a47068dc91d2a27fa74ec7590c8e194c6ca8a5e9d3705a40964e9985b20db41ca8b5312d2268c4eb8a4b0ab632bc49a886306a61e6c3ce8b87054a16547184e8f94a21bbc52a417f82fe05dc08c4b858bd6193430a476b82f635ba004c76b0a52251c0048a17072a0c842fec9db12da269c16c836d0bfa29c473b893b126a216c43182f906aa1e6c3ce8b87029602bc73a817d170939de16c836d195e1e0c22a8b0b16be05340ab83551c4f0be46f9c85b10cd17f652689db12da0b641b685fd1be624d4431835502fa1e726f9c2d906da32bc3c1854908aa2c2c6f98b5f10ce05341aa4b5f8ace1f1445f45fd949a0b641b6886114d217f449d885b17160be43ad80c509e639f22feca4d06da218453489db12da0b6465787830a9237cc43383bd02ae0be459f892f1c4e1d6a1dec45505b20db42b388bd118222fc405805d06d209e43598857167e0d6449781390eb2002c00680b90ca6) (q (ReplayFast.packedGroup 6 0x216c6b782f914ae03147844d81877a1dac4f789bb130216b473b8d6f10de363a6b7c36d05b2218c1aa8ef7170e05f471849478d6a1ca23b5c36d05b20ca432d898d124a24ac5b18b9f10aa244465787831db23b1417b8ef71a6a1aec35281d30ed60d4c1aa879b1d3e05f46b78ec113ad1dae69a82d906da3b143cb8ef90fb61dac41d852d1cc10ef61b682d90b5a2a344db897d13d60ca44308e4509e636044a3892516c62e7c42a8caf0f0634d422a87e312021b0c1de8e6b86a61a2c3cd43bd924a2d8c657836d0f0611545cf83291a6a2154430839d073635c42cb8e6b07793916546832913d625f44db836d05b216b41ca8ee710ae2cfc431894106a60d543cd8caf054a05f42968e451ced3b9e546832906da218453c858f05b20be40628e7d14aa3a746d48a0890a315542ab8d708c37214c29c41c590a2250209ac009026a186c5118a1f18ee14840e24e43899e34de456884e838b163c3d38993138e0b643b8839506c234dc50a85970b323c2c50984ab1dce215c5cf8863103e21c41a98ef70f3607141d78aad0dda0b247214ee786c20b6417c80d31b9227da602c323180934de18f87668c3704d416c800918ee186c4df89f3151e0e541b083211a6d186e290861b06423b9c787cb9f10e23632785c7a70af62f7c5728f0b023a178a6c6c3951b193c2e3d3857b17be2b942f180bd02ca03ba773c7a705b23c2c7878ee706c224e474e8dc914053c3e16c836105f23c360628bde9e171e9c6c1461b8a160c841b0839513d626dc16c877114c6165c2cc861b10ae2e7c431887106a60d543cd83af0a6a0a94162881f155a1a440e28e428c371e9c3b1832106c20b6449c8a790c36295474e8dc9141134465568d1116fd3c262b684da9e0f195c6634f058df21e6a30dc57b0c35331e0ef8cc69e071e6462b86ef14fd04d609a8a23143e0e543cd86ed0ede2872780c89b092d3bfe2d285a31c1d34de69b8d8c9dfb04140774efb806e00ec4d581df04793be605180a10e613bde1cd8b7e96e71b845b94ef59b96077c4ef4eeb8da200cc01a86268e8f1d1c77a4e8d806200d44b3857b09c11d1e05380ab0e8e17a25efc57b09b504d60048321026a2a3c74683951dd504d61908bdf18ed02ee25582d9019a04d405d4ef5814e02ac2f34ef380ba2282737c2d906d639ba778c3d50d6e37da777c6a30c213bb62a784ca97bf2f7c1ca879b0dda3bac4c6876f151134de439887110b621541b48cb906aa34dc1a94eeb925e1f446c6c3611b193ba6284857b15293b9e49c8a4e9b3324e452e4bdf8b1e0b642d68a8d136e27ac194839506c22f7c6cc8759124a24bc5cf88550fa20be41aa8353170e1e6c1d8814f02fa0a947494d99951a0e54323865315022d1c5dd4bdf951a0ca41b0886114f20b646cc8759124a2e7c17c8e9d018a295428a8bde9b332a343298a811b3231c466d8a549b332a341948925125e2e7c3e88d989dcb14542b68a949dc714245584d8f86c2363a6cccd9915193a365488a8f06522632004c0051456002463b858f0b2228a41ca850f0f36139c1fe8a2f0df23a32770c6650ed13b7e1968ea09dbb157c35d87809db715841b887849db30dbc766c6bd0f050026766877d0f5e002276bcb471c693b5632f86229da70cb40d283b28f9f0fbc3e74ecd800a3b3451b4e5b83aa396a768c5f7041618c2767c8810f7607746804ecd800a28ac63b85910ee228a2757c6610dbd1f663ec87de9d4f069406c4e838b7a05e42e24e818956132a73ac1a302ae16fa736c3e90bf933d606284de8bfb140c26c40f7815a03da12dc5771529001616c800904b600144d3896d13b6285c67a8a7306da3a041ca83210bfa29343ce8b870f3639d47368e83127624d44a0885b10c61f447098355076205f4749ceaf034d3a0e4ed832106da269c65787830aa21a84729893915d629a40e88d788bfb0c841ca836d05b212dc63b85fd0a0a389c657893b10b624e417c8a69018a39f2740c0050012096c67a87b09cdb0db416c83271d3a215c59f886312820d54657817d0aa238c2716c1c51d05389e16c85490a5a337c1aa80c51c4d385642d82f89c1b125c3974df18a4e24c23b5c7e310860db416c876a9b771aec3944cf5942e276c4d382d906961e94537839506c20c8467a887310e2216c42a836919720d541a9879d1a6f2e1c3cd81d302fa0a94576caad0dda390a002c25b000a2bb450983951c292bb60028aed04b60e545a98a150f3a163c6dd850509ce04241918e991d4e21c42a48df0800b2bb412d8005072a2d4c1b68d370f3a163c2ca85931d02156c657879b1c5a383416c893510c60d4c15283551276216c76280850fc22ab442188111cda12bc725813903a639ba740ce811a6f0db416c879d1a6e156c74e8d75979e32ba69bc3271aea0b6469b8b5312ca267c7494e9d864e3012716ce4d131d383672689c29aeb274c2ad80d309ee38b23b5caeb0ed63a72002caed06da096c16c84b718ee16442ca83951d9a0c847068005127624d442d886305f235d41aa4ecd8b220c9c00283271d9725043e88e989d9319f43b44ec7858e1af43954ec5805200ac17e4ec38c8e1da2753cea715c93b0637b825f10861f8c3ba89e68927028c2494e9d86b2074c12f4e4f8cbe1da270acc770b1e2cec72689f696770c8c70a4aed95da288c63b85911d39) (ReplayFast.packedGroup 6 0x5c00a80130cfa19ac7ab4fa18dda2b727cfc6ff0fcd21fe01a80330c8e18921ebc87f0faa012406983d69f3b1afc6fb8f9b88a21e027ccc0af026d3e5e1be8ecc9f2b00d401784a70a121092427c035006619d43144751909e1d4443488ad167e249426782fb0c1a1d727c9cb2f0956133c30388689f233d1c4894e8d802e005400989130a2e3a327c7c5630f013e361dd843297e7191c01a80330caa2fca7c5c81f12453e261af8d489f0f26d44af4f858cf618927c1c66f178534e61ce8d389f030cac70c4f7f925a234449589110e620eac2e24f7d8dea2db2092c12512ad3dee4698f7986563d6c4ab4aab95561d6a7a5c03500663d2a65fc017002a004c2a4855b197e244a7bacb631eea1e027bbc4c905f53dd659788690c06132a7b9c75b11b13dc62818ce29edf129c2124f6d87fa25da7b5c65903be3da663087589ecf18fc15681b29ecb17bc2f887b69ec7019c017803304a6095c15682d69ec3191c00b801500261eac01188810d6a2acc4bb893b0cda3d7e79088b29ebb1bbc6854f5b806200bc73d4f579eae008a4cac99505f13d6629087629eaf220445c4f55825a04a40c381b080d300d401780691d23108474884249ea72f5c2df4f519102008a7a7c2a915853d361ea83d3157d3d2e35086b50c4e25ca7a4c81f12693d1e2828ce29e8b1b041bc878a9e87140426d4cc583c233127a0c6d50da601c279fc3451e7b03ac1844f3b86be0c3279cc67d08493cde1c4838b00e13cd61d381149e6712ac798c54b18213cbe49d87829e5b1b2439f4f2b894e108a794c72916321d62793c2a1037a0972792c1fb0c453c8e165865b0e613c861bb832103be3c6278fccfd1e3b23744864ecf892e3b3c44e4f1b86f606841da4f19900a216c78bc6131e2b1d3417b4f138bbe17a40c581ae9e1f11141eb48fd93ba006c00c88fc957b076455e482d8f3608244164db186fa2ba6360878291cf17c416d886891031ad42f586490dde1e64440862f10b22ba44748c7f005a114446e8b63121e2b9c3c18ef90e520564140805d16a216c4450849691031bbc3cd88e70f3219242f586b5007a11dc787890f121a201463f8b6315ce184458a8bc50f021e0c1dc845102b20a047738db108a208240da8b8b072222043dc83d7095e130c3ab884513de0bb44e58f1186720c52773c03d1dcd3c3e377879908ee00f43cd88e7030619242f586b51df21ca43f387c7113622447878611159224f43c0844d0b62125a787c4771e170ee41f94ee78f763b12473c6ef0c921ad4153829d178a239c3954ec588ee3b060c18aac9d3f086c19e82529cef031c16e82f896f3136c26e816f16f139be32c87589cd70f942fe4e61803600740204e458b2e2e82718c32910c1389e384863e9c4700c401a84e08d131a243614d818ca61d62688c5210f562e4a585c5970f312666255853a826b002409a81d3138e25644c98a1f072a34444cc8d81161614845104e179b1a0d4a6c0c36d05b224945c58b63195e3b643ce85630aca1eec7114b0b89e62b04585499989e6264c4ac89c70b5a284c28c851713ee2884560892513321e72688c99312b2271c1b682d91c2e3604510879d1dee1e6c5c386ed0dde287450d8d11127624d442d886306a60d540be87e1010a2ab440888431b1a2bac17e8e6f063e033409c84ab108a395c7278a189b03385c4c989c706da0b643ce8e27127624d442d8b8b10c60d4c1aa8ef7170e05f455688231ab23602713c58f132625644e3836d05b232bc76c85630aca1eec711885b1716389c1958da913ed389e17c84c50eb5388e43383551dee2e1c0be8aac9c3313e40698ac1159b2b3417c4e179326271c1b682d90f3a3bdc3cd8b870dda2874688893b126a216c431835306aa05f43f080850ff6210c6c68aeb05fa02bc0a58d8f864603626c6c1b704ea097a688c99312b2271c68887751429360654e82f7036e09d40f24d6f8caa2862585c52313ed21be0dd81e483a704d400483bd18ee074c1ca832110dd26661b682d916c6215465787831db234441aa86bb029a2d7a437c9991b022c2c6c78d6f10de36326b7ccaf0aca3b642b187e310860db43c186a50aa20b644318d6f06a63bdc003825e9617363c4cc8b0a9b1f0b647878b06933326641b689df1646278c32f8d8d10e621c442d8b6315d61e0c0e88cb4961716b45858d8192821f446c64b0b86da32bc73b8d111c4e267a1b4c0d3022d074e63b89b712fa27ac1ca83690a4a145c5048a55064e074a1b4c9eb12fa26dc6c0832103a70db416c8b0b127624d442d886315d60be41b4835306aa1e6c5c381d3019a05f41528cc3010a1ef44218e2296170db416c8caf0f06158c2b28b0b0fc61eec4808d8f0d8625ac42b886306a60d543cd8b8702fa0a945564d8f85b2363c42d8e1905f203346ee4d8f90ce39aa6c0c32114aa27ac4be89b706da0b642d68d81127624d442d886315d60be41b4835306aa1e6c5c381d3018a02bc0be82a5198602143de8f091086298c12f85351c2d360652a89eb12fa0db46578e271ced2bb635a87328ed717d442243bd826a002463b850906420e541de876b13de26ec4c0836d05b236042cb85991a2224ec49a885b10c62bac1b483531dee1e6c0e98aec9a2316642cb8caf1db215542ab87bb1a2136061de876b13de26ec4c0836d05b229946c0893b126a))) (q (ReplayFast.packedGroup 6 0x24ac3e68925173e23747b88967049a25fc1eb868112b52bee5cf8b2f12a2252401284cf09a61d3c6dc84551c221f6a1ebc64708e225cc4a88949002e0054012801303be199c45c8c9b170a0f541e98afb05ba0b6c3db87bd07ae0bfc1b983750fbd0f5e238897307a60f540ef89511292009406983d71c8e09fc1204afb88e225cc0ef89511292009417d8d8901a6391a126c5db002e0054009880911b2191c3af892b0f9a24945cf88dd08e225cc390824d11661a140ef82cb198e24e411c88d71146082418a83a1073e02643898afa849b1c842ed8017002a004c40488d90c8e1d7c49588ed16f622e4126831508e238cc4b9424d802e004c00a872116f622e449588ed08e225cc033802f00660b5c719824c96f7019c01780331dd5202600b8015002620244b78f57120a1e9c5bd4f57901225bc00a8013002e26d4469847112e63d5c3d58f6100463d8c7af865711653d5e404896f08e225cc2908f570ed93d7e2388973002e005400988810d6a2ad44bb893b1d3e3d7a6d1c55b1ef520266d18017002a004c7f589050f4a008c4da88d31ee2259c2ed847112e63d2c46380d3034a202446788d50e3a31fc3e8811501ea0c5c18c839104120ecc5e282cb12ee3a7c4ad4809802e004c00a8f4b118e06947b88967136a234c0698feb120a1e9401188090026005400b8feb120a3dc44b3854b0ee2227a404c5db08e225cc01a802f002e005400985bf0b8a163c248850f084a1074275866b07de03d445c81151012246a7f5c0150026005c4da88d31ee2259c2ed855b180e24ec4548f4b118e3dee7d5874f1821302e6058c069c470e645614dc18bb611c44b9875f189a19644bb8cff12b5312e60389048bb7005c00a80131896244c2ed88d9063e26d4469832b12ae14740098017002a312c48985db11b20c7c4da8f7a8bb70c7c00b8015002626d44698fed00ca00c40178d6d0a3e04b40948e23030e176c0d84c4b9b8224ec5c58c4b13063fac00a8013002e0c7c4da88d31fdb0c8c4634feb863e3d2e2898f5a9b8300540098017063e26d44698dc1064222ca6e0cdc113060c7c3418f63063e005c00a8013136a1d9446987ab0f4a25bc7e089049d3f00bc019866d1d3d312e18f847112e600bc0198c4d12ee3d2c4ad821b1896094a7a5c471189225ca6e0c31f006200cc6e04eeb843633fc16b824c9b830c94670c30b12bd30ce0bb81790f390b5e15782d6973304042868b9888e300d4019847113063d2c619897f0dae3382619c0150026005c23889831b8230cc1c88f4b1dd625ec45c86eb0f353f8e15b82249b8300d40198dc098671c847a58eeb12f611c44c18035002e0054009803311721bac7f186290d4230cc7f5833d1ec53fae10480170026005445c86eb11660b2c328872b121e31fc58d4c338e42005400980171866234c18a831d063e0cfc19e80f5118e22cc16586510e56243c38e8feb0ec61e9c0344feb89e6148428d896f12ce3fa60d280d302293f8e238867713053d2e00a8013002e11c44c18c3311a624147f480231fc63d2c32386790cbe22cc45c86ef1fcd3fa62388983006a00cc33886249fcf0b2c1bb8d0a986700c40198c329fc700d401986249c170ebc6f6c78310ff2d8c438447188e225dc01980351bd911c601a80331a5e005c00a801308e222cc43f8e0b0eb224ac4888fe300463f96165873c9fc7005c00a801308e222cc705887f006a00c401986270d421b5c4828759124a2d8c3c18ab306be0c344af4fd3862a0c7408083489c170c7c1948f86999315243c04b0f8dde18d239ec6ef0e5511c600a8013002e382c469832508e213cc39e833b109f231c27c8fd28e7b005400980171c16234c192847109e600d40178033161e213c33a82570e7a1092587c0150026005c70588d3199222e41928b0f120a008c7a58aa31fbf24945b18ab2961f2c3c33d8f629c1700c40198bf3866a0c2a238c0170026005466488b9006200cc3ad89251256248c3f488ed1fbe0d7c18688d306ee0dcc1ba8361120a3bac4bd85f3161e008c5f986eb08e218c2587c6d7109d11c600b8013002a22e44bd85f312a200943178b0f1fc6003c0df81bd0d2a382c34d881f0d421f6c238884f1126008c21985331e053f8e1138fe31056083a7f1c951004a20f43dd8f271c153f7e01a80331fbe1a8433d86289fc306fc0da82f69fbf1d6c49588ed122224943f48b9f002e004c00a8cc91172089c4a8802f004a00cc7ef802317e635244828eeb12f61bac2f98f290e561a4c34a8631057a0b0c16481bd0412083c1268b0d08860cec19a883f0fbe231c4698c211e4d332601a803319913f7e00b80150026213c36b8d4912093f764af803100663cea7edc5c508da12627c4cf8906193f6626884f901ad3f5e01880331fab0e1c1864fd399c6244a7e8c5510f093f3e3d28bac9f9b12ac2a884cc9f971eac5d64d8986e636227e4c37305ee3f1e13d83ae9f8b156c6574fc38a0e13727e0c55b180d3efe41281e49f7b11dc3174fbb90e23ee65b18c069f6f0ddc1d74e1186ea38425c4c75b17120ec27b7c035005e1a047b74fb592761e127d9c66d0ed13ec64a889491f5f1e745c38e489f5b0ddc70c4fab86ee034c2ad8fa69f53005c00a801306ee0d84482877311453e9e17c8fa590b63e8e49d8c068f171e2c4bf867d1f291e2e35a878a9eaf) (q (ReplayFast.packedGroup 6 0x5404c89130212102c482839312ee312c671c51b1f9d312e49d88730026005c00a809912260424172839312ee01942ed8031005e00cc1a4821b0cd2094415e83b5034a2bee4b78c4b1e85102e172839312ee01942058afb12762aca57dc5db002e00540098b8b1e8e3dca205c47112e6005c00a80130d421ad4355897f11ae1c2420585698cd22f0a205c70900ce0d243328ddf0c7e088c0d987430816338a04cc0d308e225cc1728109072625dc03285db006a00bc00b8015002602641b98e3310ba2e7c48887cd10e224942b488b306920b14494896f0a4219ac2128491094e2bec0114099813201941728109044e0d241c988d312ed2bee238897303be0e4c4bb85db0596195c398823912cf1ba4104863e91a719ac01a802f07fa143c21047398f4e3d6204cc39312ee01942ed8017002a004c4ad833d11b215a4492892d172a02622b4c017002a004c032833d11b2176c3ad409992b6034c238897312a200d40178025165e2e7c04c82fb1c2207642b483d50f761f5c337804b07fa046c21081a50a1225ba2b4cb2f11ba086c2388973006a00bc01984cf15f61d2c30886470caa0ff4128841f12fe1ce4321439380ca176c2388973002e00540098393044e0cf419d833511b2231c4698c4d124a24b45978b9f172a3dc44b380d31c66026417d8013002e00540328393066a234c19e88d90676231c7b8896708e225cc2ed8227189a2494597892d172a2e7c0698e33013238447d688dd0c9617ac4a88949004a076471d856915f618422b4c47112e6254401283d50f761f143eb88bf0096046c0d28f930ad10266069847112e62544012874f099e0f541e980990faa1f6c02581a10235218623889731c662b9c17f886105f538ce1b981e105fd312e00b8015002615242bd8c4a92f70b140ee823890bf1bbc398439387261de442f489f88e225cc0ef88dd173e326c5c282ff05f60a14430c3751c65217e1c9852908e225cc00b8015002622cc03285db12c6217c4af8339066e23644638c4d125e1f44215839518b231041d88705033a3ec242fc9630bb611c44b9864d12722e7c492875f1306005c00980150856019419f88c710e214a44a889491882394a1c9c85f12c60e4c215c3611fb90e4e00b8015002622cc44f885f12c625ec23889730bd601942ed886112be0ce41c988d904fe313449787d116210e4e00b8015002622cc44f885f1ebe258c4bd847112e6193431580650bb625444a48035005e009419c833711b2231c6268925125a24bc46e8b2f0fa22e140ea8f6d12ce12ac2678ccd01a2032422a854b0f761f6c4b787b70a120e4c1f7841d0842129c342439388e225cc2f58951129233b440a820d045210ac5568393075d3db67b689629ebf258c23889730bd601942ed8017002a004c430895f06723d7c46c82df189a249443484ab136921862388973002e0054009893905b2218442b881f130612ac7c84f5f92c611c44b985eb00ca176c00b801500260ce419b88d9118e3134491892f0fa23d7c4898f6d99c61404620896e9ebf11c44b989511292009425583d507a6207c17087bd0fbe154c0998f57834203443f6497b88e225cc00b8015002601942ed8eeb12be0ce446c8951129231dc2cb859918b21be438288d7155a25ec3b789049dd70d8416c891c998f3ea417f4b2786f6155c3c2497b88e225cc626892516c6237432685eb0bb625440128d49123e18443c0837b08a21eea42fc013002e005403285db006200cc42f897b12be0ce47eb88d91f1224124bdc017002a004c459847112e625ec5938c9a90bf004c00b8015113e11c44b988b30c9a01942ed8cc711a625ec42f8b9f115a24943af8983067e3d1c463896701a63f347234cc78026005c00a847112e63f5c48286ab198d25ee00b8015002622cc03285db08e225cc17281df12f60cfc7a388c712ce034c17f83771c8f1dcc4824e3388e225cc4a8802508a60f4c04c87da92f7176c4bd4ce18b321e724bdc47112e6005c00a801311b217ac46988b31ed6338448287730ede258c4bd8dc1872a3c12670c47112e6005c00a801312d61aac4518cc78eee235a5bdc37f019e0bfa4dacf7112252026083831687af082418a830587223c12126c2bd0e8502664a4802505ba0b6c3db4065802e0054009880911b2093403280231ec622cc2ed847112e619543af892b122223b404c83ef12363db204cc035005e107c2488f230dd21bbc31e897680cb01944b180150026005c4da88d306c20b6440488d908e225cc7b889670bb602641828dc1062e0c544928b9f12720be44ad80d3042e0f5c4ab430592c600540098017136a234c1b0824d1012236423889730bb600bc01983910eb638c4497895b0fa2095c15e83ae8133093401a802f198d01961268035006200bc00b8015002600cc032830511a63e544b78b7b0132331e24e83f9083d2dee00b80150026202446c8f7112ce176c6e08317125a2e54663409987420e7c04c406586be01945bd412587de33b2032c0150026005c7eb88d300ca09347ca40659ee2259c2ed8017002a004c40488d90eb624bc3e8892d172a25bc663896f00ca00c4017831707220e846a781b10249331e00b8015002603d40808fe9118d2dee018803300ce0194185838e849b00c4019824d19c10f5e07e8098849b176c00b80150026202446c86470ebe) (ReplayFast.packedGroup 6 0x3d6e35e82c90e553d3e29087689e970de435e8d48997f034c17f4c8f8d7a1e0c13e872a977b0e5c5de4be78d6a19545f349cd8156029c2c689cd13e2142c65f85e10f56163c64789ec9e6f301c55ecbcd1f9927364e289cd13c20cc427c857113ea262c04d8089010e253c0458f370b1e16744ec855109561d6c59c8925165e132c3cc83d315793cde2c680ab014e3cda4e6c9c51e96273427c858d0ae227d44c580ab014e026c0448087129e022c28485e10b1e16744ec855109561d6c59c892501a22cbc5b1886509963f443c089990a721e643ce84451e9d232602e88c89e9f0a140bd84751e9d3d2e1af89c509f216342b889f50156029c044808701163d2c3ad892516c63f444ec859d1e6d3d2e19889c49e8f0d9c3c149cd938a0c7c1958333139a27247a0c1fb060d3cee1bc83ae98f311b423d87288ae302ac053857118f2163c79bc5090bc12a7e3318a9e9dff0b2c1da47478a121d1a779c0ab014e16742f045718ae2161a760c65b18c92f765e189c8975f2ebc1988bdc9d3f1a8c5f54e19861602f42154bd5865638640698bd49d1b09fc1d74245863a091418b4e618eae2b3c30a4e538b1a17f2728c5770b0d391e05580a507d2107a720c105063938ee35586129c6f07ec707c67b04ad35d635f87809a2715543c04ceb9de61262601c6b51805338e2a88780998f21fc1d84cbf8a161d1a625c0a7014a0cdc0954c3f879a1882450c05d0f7622845568c331d2d30c607584da985b18543a682fa983b1a8c3494b8986323f8c18b4b7f804203c25adc30b060e05ac5ad4b79860e0e161c1838500e12dce18583070c4618940b5846516b70a5c0384b2b853a2dfa588c66d16552c163c087850d760dc43ed4adf86860d1401f44b38a0a1362258c4b109652af6432853913321e7423a817b015e052c15487e119862ab440887bd1cae04dc16f8868936b164464b84f5124a24b46688ccd10ca23441ea89990f3a2d642de817b0552344a30fc79509be187c1864991900a216c78a86149307129c28a85de92ff19a410c863e92e725cc3c289778b6616bc5c44973927625045c587d10eb616dc1d8496f8f362e1c619829f1559258e016802b0c31257e31f863d07ee0884022495b80ba240c36149578c0a3c524a8ca9d159e30c2463c9c50036007400c88c69293068c2ae85be91b31bac51848d385922b0a009c0131e6d22ce0098efe913f004c730486180262dca427c0131e811f5e0098b788f17004c71b46dd8026383a367c0131c81023e009808e811b004c046404180260102048c0130121010e00980428bb7004c60e4045802601122e8c0131321160600985808aff004c5824471802615fa237c0130d9d10ae0098cea8817004c36e439380262b7a038c01300e10a2e06981a5004a38cc08d8e510fae012a136cf8b0ead0446145826c806b004c01a406588da3b0201ac6e90dde264445c403187aa0f4c55e402f8e0a18c2012c1d905b60bea00bc52118f900565ad84ce8027005c00a8013004a13cc017895f00620ce419b884f11b100c67c3802f804a00bc0188983063e005c00a80131e963fb2018c31f09e63de2017c02509e600d4018802f002e005400980650222236427c84f512ae25bc0808127072625dc1fe84ef0ba210721c9c47112e6005c00a801302222364012806509f2255c2798f5b067622cc32c81df0eb2249446e889f098e2e12088c065004a13cc1c9896f0222256c19e8f6f0d063d8a1c9c4f712ae0cfc7a54111804a13cc088847112e6005c00a80130ed21d9c3d38f6112090446238897303be01940128017002a004c19f88c701a6234c45c889f0c9a20cc4388393170a130c430885b12763ea43c589050f4e324c01182cb048204441da439391ca2cfc66340698cfe2bba032c013002e00544da40339aea2baa012c39312ee00945628956804b0194034895f08de06840ce80331fae258c215840b0bb6005c00a8013067223642388973066a22cc32c875f125e1f4449288dd072625444a48025072a2e1c3cd83af053e1f1c1658aad12121c1c3dd8c3b08de06944b78033002e005400980311226235e2bd8f4288df0194034895f00663f5c4b1842b0bb6005c00a8013067223642388973066a22cc32c875f125e1f4461f406788de125a019c06912be00c40198f3b0026005400b89050bb60194034895f067223642388973066a22cc32c875f124a2d8c61a88d70f060e4c4bb806500d2257c19a847112e6019c35086b512fe1c243338f670bb6005c00a801300ca01a44af833911b211c44b98335116619643af892d11a20e4c4bb86670e861244253896f034a32fc2e2440b8bb6005c00a801300ca01a44af833911b211c44b98335116619643af892516c6102c4828afb8d82228e1bc87828817005c00a801300ca01a44af833511660b142ed833911b211c44b986590ebe24bc3e88fd712c610ac58840998cb21d7a034c013002e005404c891302120e4c4bb85db081624144518b8b1ee6004c00b801512263a34671851b0cd601a2451c013002e005457d83611146004c00a801702120264489840b1c8d2bee49d88730026005c00a809912260424205890505ca0e4c4bb80650062312c0118e3b06922bec1c98977043621cc2ed802f006606941da82bd185938ee00b801500263a7c74688b31b0e25ba625c013002e))))) (q (q (q (ReplayFast.packedGroup 6 0x15c44ee80a709ee2ac2607c09b13aa15c44ee855b181d029e05389d1011602240438e950136275455880d31f9a3c5a558cab11c4227c2053cab113e2022c04480871d2a026c4ea857113ba156c05380a506da0b643c4893b10b60be406280d3138a144c096834700092ac604d89d50ae22774555c4f50ab62aaa4a7c36d1329161e19f8df08137017c4f0809b0b0d135602f89e10cf202a4052894e87c7163c5c0409b8ae2277404d89c50116022404384d51d2a13ec7ef8ac08137026c19d805f13c20f8c04d8c2303de21b406f8ab09847026c02f89e10152029419d8e0e9563029c0528ab089ab026c02f89e103f613543e5c0eb06820c2a26ac05f13c215c44ee89c509f6135465e8757124a2d8c3e58cc909b11f2e02f87ca89ab15c44ee89c509f6017c4f0809b03f6308c26a830b18de0c32611c05f13c2026c0fd8f8487c7017c4f083e31ca5253e0fd8c2291bf0db43c1409b80be27844e4809b0c8e237c4f283fd1c8d237e02f89e10ca6161e46f89f08137272474f89f10b0e026c4f2436f850209f411c409b9ef215c44ee809b0112021c4a7808b124a24ac5b188ed0f061e042af85610a9a27643bc877513a227a458d836f0be61be4106862f0f323b9c3cd4f7b93a23c5e3bc89d88b0f3a7c4f88f1713a2161c3ab892516c63d1a78bc57113ba0224043808b0ef227642a6878112762e2c2c387569d3f017c46f89e09b9f15c44ee85490ab6275407584de8b1b15c44ee84f309ea163461889d49a670ddc7908f2e983f2cbc46e8c1e993f084c18a4c8d868214740758d3a991723745cf8f16987313ec626429d87620ed414e82cc984f007c0e4842a983f34cc2654bf58be206d43094bdd8caa17b474f4ae98e0a1e6c1538f889563147409646cb86de2ba2102c8dd0c21018601080ee80bf15c44ee80ab01523dec374820500c2017c5fa833d13ca1bbc2f586cb13da27d433f8743184e1a840e886130ed22b24282893d188a275202fc20518c616347bd85ff0ae2017c5588cdf0a0a2f7407783391756307c4f28ee113da1ec4376876f13d1307e19c86f90d9627a43bb8c8c97bb15c4043808b020a2b9464585ab13ca1dd460f4ab1840a3dec2ff80ab014a018c55889e50dde27b4287867d1e72108c1e283ec9563322c102498b973e0bfa102cf7b0ae227744f8820513ca1bbc37c898b09e613d427d89d5138a327c0808ab0975f0f54666498b8ae227744f8820513ca192c7bc892d11a2249446e85eb175e27140d28fa90c22262c2288dce931715c44ee89f1040a27943258f79125e1f445d789c50662069449288dd1f522b9c614892d172a3dec38287030dde262c04d894f17ba16543cb80850fce0ecc1d8884d0fb60b340aa8c3897bb08144f2857113ba27c43258f79175e271449688d11ef61c1438186ef1316026c5ee8ab7034a3a5a7d4c57113ba27c410289e50c963de449688d1175e27140d28331125e1f447bd86ef13da1c1438186f90dd2262c05580a901361a8462587450f5e1df47ca86c511f62f743f34f9584fe0a141da4c4b88aa113c2e24baf9ef608144f286f90dde27c40808511175e2ac63258f79124a2e7c46e85eb014e029404d8089010e253c04581270256312c062833b1d2a38cc4e481df1ed62e1417f845306ea0ddc6de45878ae2277427a84fb13aa36cc4e242058b0e08143ce858f15613dbe13e82cc840b27c47bd86e9040a3de44928b63072a3dbc4e845878b0e27c272dc337060d2f762b889dd154316544bdc3990f39161e2b889dd1ef61ba41028f79125e1f4449587cd124a2cbc4c5809b129e0ff45dd8e5d0a061444322866f13da27544e2820913921bd437b833105963b4c4bd82390732396a102c6470cb22f72030c6470bfe01847ca8aa113e23ea44f2864d13920cf4613858704093ea65508c8b13e12a8632386590c96272455089e49f2b191c05480a51f2627c432c864b1392279419a8bfc9f27191c7c8c33916593e2e4548fcc9f1317ac3184f7b8f360e547bd89d09f0f0c8c6d14f7b8ae22774044808701161de466889d89edf1dcc7b789f49ef31d643ab84f3175d3dce35585ed186a184c7b8c35f03a20c1a7b7c57113ba0224043808b0eee1de44f489d91de715346584c8d8112021c030805f071a0e8c1838315139b07241004747865e39ba373c6b90fb51b2e37789ed0f4a1b2a2c3c0a9014a095c0e482548ae327344ea87470b0e27c42b889f511be27843d589ed110232322c3c9cd13aa327c4e689d50a2a161c05380ab0bc22a544f0858f0dce0fbc27283fd13ca33b41048ca58f3a0e4418e46e78dce27b44e689d50a2a161c05380ab0bc22a544f0857113ea163c052841d08460f343238ca50eb2249463b88dd13a218443558cac8dcf27344ea85150b0e029c05585e101163bcc54a89e10ae227d42c780a501120184031872111021b9c4f283fd1362315c3cc843913d21ba434f86450eee07327b6c15307613d9e3558ab29ec7155c2aa87ba8b0f27344ea856d0b0d31be1af831f1a9127364e6852318dd34861bd8d1b8aca1e12637c571139a12dc05580a7014a0224030805f0b1a17842c78c6f0f3a0e441ca8101066e2744093838f1a4203cc1ae801f1a3531be25b80a7014a04b4637812a9ec3029c052805f025a04ac05e80f29ebf0cfc3b448d3868a1f22161c2c311a5) (ReplayFast.packedGroup 6 0x8027fdc63f0446026a7fcc66f0c853fde38682d10e853e7e3808f9e9feb086c18c4ff38eb21d5c64b84f314d23fcc1978a189fe701346398c23020206ac10b8be3010d3fc627c8ac09fdf1d6464b832b14d22e645014fed8aa214fa7f5c209184538be1bb887312763edc1d88ab3180e09fc4b781531c5d2ea61d78ba905ed3fa619f833d007d3f7628284e69faf1a0c7e7c51b1f8f0cf43b44fb18662281a7d6c1ef0c493d8e19c8942962f2d8c58b4ed385963b4a5bac9390bd62dd2428c92516c63bdc7b188511f571bd45854851873a3b6442887e716093d8e77b892516c63b643ce8b870b321f9c5568f6316093ea61c88b529f330e7c00d4f8588522b0a56bc5ed186a1aac56b49078f362e1c4834e8d850a3a327bdc2811f8d3de67bc8a190ca629d27bcc64b0cb2286a56fca7d0cb2288a02fc05f15bd2d6e02f8b5a96f3017c5bc4b7380be2dca009c05f002522ce02f88b290c3017c430484f80be213a3ebc05f0fad1e2e02f878a8d9f017c367401b80be006a00cc05f0031007602f801c8b03017c2c0457f80be15fa678c05f19e111c602f847088df017c2374bf780be2fda205c05f08150e4e02f8392807f017c01f407180be01c27b5c64b03c22b9c14282f69ed3199c38783fb0c853d862f5864b0c2131ce19d8c729e2f03ac0b484da9e1f0c945514e3b8bda38ea778c33b1b153bae1918e769007017c00e88029d9f1ee43dd82db123d3b1602f81fb1e4a18942328b5a870b017c1c24ea5852605bc1c64e9f8fee206a73ac5bd1cea33aa729c55b196127d602f83190c8227d431f4e5189e62a6c3ad83310a222812723c05f0af215f40384e378caa3da2716c05f07d22a5431086251342119c14a8070887312141e484389c4319bc57e49b583de339a0c6c64b19a2152c25586ef136903060c680c09c1f05940d74dcf8d4a28c26d6c65d0c7d368e3258a2e9b3b0fe427349ed8d0227b26c4c37905920eba662c53f0a7205f47cc4cad82060232125c05f049600fa637c0091449318e4408a3298ab142c2734c1d844618fa608c6f91461303e429879d0f3214e41548475120d302e7a4878097e328fc0ef8a1097ab291435a8a3e818303040a1489f80be006444f4bb3976629425a7c5eb169d2ece5178a6b1f0e281246cca3311b228ba5a7c62f0c9a192450f4b319a5629342a88a5a95a713dc0d28f5318212ac610b8314809f06c40278165169d241602f801b003a006448249f583262b4a4f8c3cd084127b6026825493d30ae404349e5820e13aa043c05f010d074e11381d2800b0b9400249bd8d0e26f238cc6af19891c5e38b80970e3127860518ece93bb13e45ea4031805600c209ac2e50269276601d8d9c93ab0cc47d649d186523daa4e4c9751b5927162f68c1c92ff0c84775492986463eaa48fc3211b1122e632b8ef08dbb193448f458d8c9a3a922b8c71112fd01960518064877b00f476241cd87763c3a088c2791c5902a615981cc814f072c08840a580be006c00c801d1171026e5f8808b80be006400e801b0ba1022602f8bb2810f006c36e406389ea156c5b3875e80bf017c4f0809b0cee19cc4f6867b1392022c044808700c63a541de89d1014a029a04dc09b014f029c4fa409b81361a8405489d500be278431181d10b1a27142b889dd0ab6022c044808700c63a5463189f110db0c9427a8c0a8b1b022c044808700c63a541bb857113ba0c8c06982ff1662368a055c3cd0c5102a602f86df13c102966378cac80c7018c60789f1014a0cbc4e440a580c60c7c02f89e10152029471b40a78ae231544ee406380be278403184f3014e27c419c8930814f15c44ee84fb0b1a2712031c05f13c215c44ee8c0f13e2018c1f480a713ea026c35086210c8e19ec339875f139227b4492892f059631bc5b187d113d21ddc4e88367106e24a46e789c4814f017c4f083e91ca217f2031c06313ea026c35089d50ae227742ad8c0f13e2017c4f080a70c420f3405589251c4902ae2b889dd0ab60224043808b165e2d8c265883709563dea053c05f13c2191c339875f13da24946378b6313d220dc3bb89d080c7303c4f889d500be278405386470cf619cc330875f139227b4492892f05962cbc3e88e0f181e27c44e4857113ba017c4f08089010e022c031877113b2152c59c84cb018a0f3443681f501560fd41e5876f087921b62b889dd06160c3419b835f12522712055c089010e21b41128773020a0e8c18e40a7981e27c44ea857113ba017c4f080ab014a0224043808b1c1e1dc44ec854b0eb624944958b2f11da132c1e686250c42107c0fd8ab1014e0fbc1fe89c913da27a44f2865b1945383e0448087011612ac3b889d899930ce46544cbd924a156c7dc4c2b833e30aa637c6a50135311e17b82ff05ba0362053c05f13c21a8436880a69847040419b831881df007c0774ab180be278435086d7014d13562158e19003e2e22053c9f50137026c4ea857113ba1354558893b1716029c71289f0814f029c607c33900be32a44f044d58ae22774053809b13aa156c3c0831f00be278405480a512762e2c26a89f1065e27240fd82570c8e3de226ac4d513920cb471040a781360224043808b1d2a029c18f8c0f064627142938f60981f0c7c0458089010e3a5404d89f1065627142888f609563026c4ea8571188d029e607809b13aa)) (q (ReplayFast.packedGroup 6 0x15162a28a6c814b1dd40528df90b1e19ac31c4df98cfa02960528bb49aff2a2c5368a07146233a484a8d4e814b1dc43bc80a5079a191c3ba8df907be16741ee858f1afd37e63ba87790b1e199c8484d7f9afe40cc82a8df9212613d4864cc771479424e6fc8757124a23745b187830f3a33a44dc9098a12343243cc4df99bf22a22052c7790149422e68a8a1c806b286c37c8a1c8047008c01a8798a0eb424c51150658dda2a3a828d0db14a93bfe3f4869498a30ddc6964c31950e3bfc50e45a18b1e34522cfc92b11da2c922a2c55b14a512a627a855b17cd11f662889bc84d32a243a38a1c843f006c10e8269003502963b8821f0cd602921f6c6ed1485029610f867d043e1a0c052908b07da414220bc881147d0fb6052821f082e41e2052c21f0cd6029208ec135145903061118314814b087c33e821f082a0fb428b8f092116424483a80c101c605942f485e10ec2167c2d080a51d52023a060d08b043e1a0c254841507da145c784909120ea1dd4060854508fa426c2f08761023a0c5a5ffd0a9171112a610f83ed0a2e3c248459091186210543ba908d08fa2dac83243eda116087c33e86830cd6439482890e5043e422c33586830cfa105c1f6806d17fe10542549075018343843ba83170182151c2c790c121c61e72872c21f21161a0c83a83ed00de0ce478889cd939a4164183508b8cee087a7a8ca1114822914512908b148511f61e38545012a11f47a850e39a2a42f2870c761067e3c4a86fca75143624e451750dda082294286dca8f0ab629ba820d0411509436627390d787de2c9286acdef151d434e3c28367180e289281dc36706ee289210fc21f0ce640ea868ca6b1b8228f2867ca43151629b450e8edf140d047e18a811f0639433628c8c30a197054c1da50c98f3a425437c90bca18f1a94395503b8eea087c330903b176943165218b1b1481430e52281351465430652181351461373e6e78a32a17f292451e855b147142f61ca8a40a1770cd418350b98b3a139a85bc35302f604e285ac9fd1b0e284a859ceff1435097e1ac83550546097a858cb0712b942be80481e2a15b00540ab8ccca1570b2c50c4acd959a1d62854c0bd008141062ad8a6a916f293c8208a58814b006448280a5003622da84fc211039d087e3ba909f043e105c204866f211a429e3cc858f09cd428e0fb8306a08329544408a50a077163c31ccf0320811746534903b14dd087e84f9075043d150e27681050bb5087e2e88409082e1a145da84ed0b52169c2c78543113e136c8518b71043d174634285d10c721ba41f684a916d601b45ff854701820c722e8c6850812191420b85d1020a13b22e8c2210ba1427e3ba909ea14b0db41ac50a389da02f42ed50a198b2291a84fc771176a41d432384170812199c2c783cd2142427c82350a18b4e16a4276899d113e3aa42ed509f863e1e743ac892511ba1e6482290950df226f4542509d94e2282c27b8a56a137105c20a85dea0cb151c2f0818520c942661ca8a3ea12f0e545245047948e0e548235095872a290a849c1df146d42462b684a8a11f41ec3c28cb119d1423684686ef0dda29fa846ca810df22a1a845c6a521131bac7f350878ae601c2842c6e90c89420e16c8f8082df05b40b7830ca10328e409a8a26a0ff2884546901b146941f619b830a831f064c0c780c3011941ee41b8a3ea01f0aec80750798f622eaa83bc3850619417653d905d152141d61f18bb4a0e729043778a44a0e304d451a506f9ab21d62836ca49026a28da4aace190631000600089549d470b647514b09961225825f8cbf114490ffe28083fea0cb41942a34c11982228ba835c6ab1a9141a62d39067803a00642ed43ff89d6139c44f810507fe0112832c14309b5418e54586f9150941861a08308828702fc0a14eef94fa2a2c7778a8ea0bf26a43c1505d95062204546505b94b2325c539505980da01bc1c6505786ee28b282ac9a920aa29f2134c269039d415654586a3151d414e5108a4703a628d2828d04f001228fc52088811489050e0af8142a09f00245244b4b85b22d2a00ac0150ead03ce094812b02ca03ca826c5f30c61412e5918a8e976b105c5da5037a06e293a824c615137a28c40ef8a1ca08f2a247828a829d0f3a1c544504594ee1be453a504386860c1a820ca811a2a2a1a66cccd914ee17cc53a503f951640f668a8a84a0772204535503995162f7453e50378ab629a281ac5ed1cc140ce5478c5715153d4670785e0916f3d4445b5031950a154452f502f83be0c8411e4b1d8c963e2458e8758a05b1a9437585f30c9e18bc34a87e911d11bf610686fd0c610a263a2873f05560a2433a81b2a0570c943f5c7eb156940a633a8ec4a04f145480c502585c2207a811c10309e140862838c30a03f141c7e180eb09b6118c2c0801303ee0c3a7e1c0eb1f854076331863e9ad704cc6b54ff987fa3fe280dc6a51fcd40663308e2c9e3f3c1c3518f1ea02f13cc27d8eaaa02b140c6ce5013909a0a72808c21706390c6e10b831a99e30ddc1d8408b880633c41cf83a1011526c666d8503090226c2807c2af0e89403678f8612a0171c54389889ea01320943ef5007866a33fa802c2cb1a15400e0b381aea0030cd47fa4fff8cb6286a74cc7d500952c5e1b38e99162e21c27fec335156110ae03883eb09b1080621580f100d6) (q (ReplayFast.packedGroup 6 0x23a41eb8b1aa22b2a2454186f918b21de4523511395522aca888c93b1c5e359e1cb8d66a21f082418a480387420e7c401510d955a1264885c19f0b8144262c68aa915f5441e7ef8758a2031ddc52048a19872249c27d8925125a1e642b0855f16c62344381870515f62282874c92512562d8c68d88ed15f62ba47cd50e5813e02841d950cf852206ca824c89b093140f65b18d1b1acd3fce49688d1124a23740d284fb189617142258f60816b02d408a4f9b8b26165455687bb1f1315841bd87849edb08343828f889ecf11543084f3b925e1f444928b6306f63db43c24d1b96c6237435f8f9b1ec10f0601e803b0c65018e3ba8062830b0b1479d40cb86fe346a031c6d30e42191c0c2806314ee287406583c104d21dc45458a7f0f321c145d089791366279c492892d171623745b188d10b1a02947e18a071d5629b427d8cf7114235d62af8d749d57145487443c1943a29fc53b8cd9078231dc3b98a4287830f045298eab15150f065298757220213cc27c83c09d571e743cc8705174225e44d989e7124a23745b1858d137a359e6908e228197018c53f86d314ee061466c87710c8e359c06589249acf163c50e87570eb213cc19983c19b52281a065ca8b143a191c065858f125e1f442818dab176a13642b68779219d032e2c782e501960ccc7148a068197237452989bd125623b4574892f0fa224b45ca858d16c625e44f385291a42032c02e8b8711220f04007820b07e618ca4dec3d50d7e18421e0cb8716c634844bc89b313ce1f143dd87db155a36e46198595030221a41d88a6d06ce2e641718a07016213e408a40cb94a625e44d989e70f2e032a031c6d30c8e018c50d8a750782359c4de8eaa9acf191c49287590f3a0c7c19983911b1628124dec975135e278c46e8b631c7626f46588c3503ba11440ac87db0f321e741cc8f9e878329d466c86470a52359c49283c11d571dc45424d678b1e1d5c3ac84f306663aaa1e0c6ab12ea278c46e8b630fd238ec4de8cb1186a0a040ea845102b21f8c02e884311320d3456d86990e020d9c12e434d88e63e32031c1850da6336432386f900c60d343cc89c71326163c1e0833113ee359c49588ed1fe50f0637c8759163a249449588ed164a3c1423b839703060214661882f111a083c1e081bf10d10d3666c832f0699359e6b38756902723745b18f72869b1be417285290eb22c743cc8925125623b4592834d102631646fdc773139d204e782818308ee1fa4105820d00761be41de8cc3107a223462c83c1102621a21a6c7591e0a24ac4768b25124a1be458e820b041a1e641728529069a31643bc89ce869b060c23b87e916c600ec1de8cc3107a22341e08869069a204e409805b04ba37ea1e0c47707820fca1a6c34b069a30d484b481390f220f481e40638da6018c78287732131018e3698a190df2061466c86470a52018c1978759125623b47b3406385ca293c03183331406204c7f9cfeb1635204e476892b1fe5018e5278a7d1356277c4b886f919b21d643cc8925125623b459286fd1da23c1423b83bd0306392c6618869111a411c409834d00c63922823c00d07e51ab61ba83b0830b1dc4356415d830a05740d7503d9026003421986930d361abc7934fd39e4e1a6a7b3c799208e18ba065c759125623b44928b2f0f3218bc768879b08ee060c0658e4899eb077c71d46ad8da63364323852921ca41bc492892b11ba1fa44768cf513e62a1453e8a8b212e288c81e9063146e2c6c592907506960e5c38c89d108ee0ef430a86ad107a21e41dc8f2708662b4267ac6470da641bc4928b9f16c623746ac8cd91fa63d9c53b8a31143a436c824837703be15241e68cf505fd3d9e7e986470da641bc49588ed124a2d8c7b386f9164a1e64823c3ef0b1e140c2734fd38c8e1b4c6ac906f124a23745b18b9f208e24ac4768f671636082487283911fa5411e66c8a771462287452990db20920ddc0ef84c905fd3d9e5178f6714e91b4e3bc87750da6411a416c6f9127631fc416904ca20b04141fa8044a203294c2ce8c9714d93b965408b1b150d1b4e77286730cf6029432387790ee21dd429491011f861b4c3ac9103865e0cc44fb51018ee21de43ba85290da61d641978331142627dc64b8b99142d1b4e8469101124a24ac5b187e911da3c0c8788c59212e1b4c508510198b2291287fca410df2290a772c67b0ee21de43ba86731dc943f662c8a38a1f7316451250c58aca158c3ed44e98b3a1424274500586ce401207dc0fb008142068468c588da7290437789cf218a290c10685f30d4a2c9465d8693077a40b41df844710f210ca30ec61d0da62d6a816cc7908ee243c63f8b249dcb4234861906d21821a9487d8135001228bc5078ee5210214242ce8b9909ce43dc4fc83ef09f240b43cd834f1a9143ee86090c3148228445128329154624945b18c5082f306040bc50f986da0b641a950f786520ccc4fc417982f2046287ac1a1158543ce2b690cc9fcb288c7f28a8ea1e342343cd50ef8fd21a4a7ccc3a11f3143b61f78ca2a1d72a2c6518a8e9007006440150878ade421a874c56d09b1439e382862ea1cb35643ac8b8b0f3630448728f0513c626bc4ba8e2f150943964f389b312f238bc54550e386ee28d2870cb510e61436e6038a30a1271e643748eaca0672d9c3ab40a5814a2ed26fcc48d0e35) (ReplayFast.packedGroup 6 0x45562318620a1bb104c3a443478a4a0d1a7a7c3391e9d236646c8c58868f0d1c3b64dc5872a3712868c1d1061d416641c89149d9743445364929a2520d9c4b689a713b624a45154e4d86721d926e2c36705b241624c3c60f05f924a61ca90588ba329045288a6b145e24a450241618ba229ca078c0f1130e0584539896d134e276c5268a3d072a0d9c19c8a2b2252002482c83471401261e18f90dd1c9a3b2a0b0c0f102c2292452c9097067228dc8278b3b068e28320b0c0f1067205842ad90d312821f4418f8dc5144a3a844c350598646034c70ace151c5d05863ba9124817f02fc184830b20b20582078c4d5165902fe05f815f01e1454e289914d868e1da2494c2d9125137166e2914d1492434c49d88a91f0e39344fd514d867a00226e2ca39229a0d1c6e25151a1a6453e5e68f869d9729045428a6b217a281476591149b8b29644fe8a2721a621fc6e2514d801228e28a5ca3f1422289478f8a42a29328b43518a30a28f04145c444d58ee2135269bcd37099542066a68a6ca00b420452244d580c61a0c26a8a4122722a04542877514fe42343528647200a286a26ac0630cee018c341913909aa0476861906d082e220408e51458dde2a3a8a1c6ef14f145065248a5914e6283451b913fa12e2cea26ac06309aa44e4052913b20f3146c83c513b8ada145c26c44d580c619dc0318683227629f42f59139151e1bbc03186470eea143c82a84e707de2d3c47488dd0c26074419c84d4a27744e420b913b1bde29e289ed0a9129544ee89c877500c6191c89d4417882e291289dc339110244dc54351398cfa018a6b2c5251ac944de40988e916363c1410483911e21135672684d4a24b28e462c91198df2294a879c1fd0c4d43a653681a5140d0a4e0fd8bf282c30a4c0b080709ecf11447b3509b945a17ac517508f86c228ca4e0c5f3138140f60c481930255405e3c0878506ce2f52809c3b90c5d1e365408a7521ba1e327f7c55b14a13d6e194896a9d071abc36e4545a11e42fc81b85450d563d1a379c6f30e463a0c5564eab902e1e6273dc74f1c2139462f58ae700621842711c4fb09f229326f1ca2b09f627e2643ce3d0f3131ae5c38de298730c945174b1598b22902031c77100c5246e0fb90ba914336a46118d8b0b4e16a404446d394e613ec50644e985e21852206ca4f09f2280a031c0630da641743428647081a13a44508a7914ea1bbc3cc86ef14d229f44d589df12e2140c58a87570eb23c3c4d2831f123628b258ac92512562d8c4888f5b0f360e5c76e8f9a9143191c4508a81150a29ac58a8c390eae1d6472884fb063e0c94502891b145d30e635a892516c62bec3c087991efa1e742af85610dee0e644e44b1594d62a144ba89af13c6163c58a90170ead2c5635a892512562d8c4888afb0f0216c42af87290dee3e6a450cc6b0c8e22044f5897d136e29bc4508a33064a1d64492892b171643a45b18d1b11da38bc5d08afb1a7e2ba471148a19102191c45087570eb230e4279831f1412246e075804d1cf5228644089b712fa27ac32390e9114202947e18a0889d3103403186d320ba1a14323891b09d229f45348a4f145a32f47f744e98da6018c82e840d162a191c89b84e918d71de4635491b92362c565408a75150a2944535904109ea2f9a48dc647123625c44ef89ab14f229f45348a4f206e1bbc643892512562d8c48887811eb61e6c3cc86bb072e3e6a48dc647226e13a4547905b125623b45e28209151e1bbc3cd8391066a0c52274c88113d625f44db8a6f09ea325c49290e9174213a2206c0630f5a1b4c82e86850c8e103458a858f1d56246c8098bb714f1404e25b85ad044e191c294901320572edc5475013910227ac4be89b714660c943ac8799124a24bc5c587030e0a2d8c68d87d11c5e2bec8094eab8a2a15b48798f0909b203b420a8f12962b15b484d8eaa881b167420644e991ba2c545b185eb0f321e74377870513d62a3c892903c881b018c369905d0c8e13a4206891b950229d4542902b145d103627480630f5a1b4c82e840d0c8e29f45278a2d1fde24945b19139180d10362748063226e191c369806312361eb4206491b8a92417448d87570eb213e45cc9087864a27e248dc5eb0b5a14a4492892b16c623b41e09087151e27cc377891b178a1e6c88c8798a10f22043c28377146513a603187ad0da641742748a8114ea2a1484391398a921032843cc6d06622e6450244e980c61b4c3bc84e914f237bc51f4c6b951e37bc524416782ca059c18444e980c644dc3bc87ad0da64174323840d09d21d5c27c913a881b14242ef840d09cd13a649588ed124a2d8c03186d30d0a1de419a8549210e44e40fb81091c320c1c2748c6b07de246c547513b80c62e644fd8def141144e62a4892516c62e644fd8837141944de52a888114b144d605980d8a26712bc06b50259b7240943db513187de2f1a897c2d9103d23f600e88fc9ba723745cf8dd310d1018e3408062a25b0bc400a512b86c20c941d75129947a0b64515512782a60a72892c6c117d60a043c1501386ee404a891c1d904bd404e603839916be02140a99012a2430bc4267511f8e322aa46d84c3d89a6132c06a8c3ca1470e0c851511d94620db4521511b9fc2083a88cc2a708ee060c72451179b621f6a88ac8371481443644e910c80c7018c3ba911487af)))) (q (q (ReplayFast.packedGroup 6 0x486e2a484b28dcf1adc37352198a2e470290bc1fd00e1485610d8e20a427077c32b86b51e3148465988a6714e6152c52c520f973e21a447382ff05ba48363db83750fb5470e7b285f90d853cfe47382db0d8617ec4344e1586ee38524f8c3ef13e11e4e79f80eb0f26004c1f284e08cdb19b48e1520b890a10ea87ac3af07620afc87a441f87ee0f7c20f4d0580e2218468241298bd62faa06ec1010252010e06e8043184548260f6821304a5481e67f821b13e9481646e8e3b03b21c645b185ed196230d47b382ed06fe21a43ef84b116bd04b607683450a3e3c5c0964413a1ba188415884130e7d437686e86209f770ddc1658fbb075d480e523894f1469260e3d48982a403315c5444e9383fa188a0b9c6631e4905260b981491d2547fe35886b30fbd3e3e35d8f8ea3fb034c7d350c58db61d0a711ce2313fa13d45004be7948a28fc52490bf17cd2c1676c90c5160947ee2f6865504d947e609c8358a3ef0b24354872aa03b086c80e51d781fa475a8f2c6a9058e1caa6b7c9ad151a479453c49ad935a35bc51051f5947213d451e51f3872607e403851f186c61eea18dc31f063635628f7c55b21a541ae52b8a53149e41ac52c512fa25e248a10cc66f043147b67bc8758a3d731345608a0284a3013412841eb859e1a0410881eb049d47a619d804d1141479e4e58ef5138d479632c8a1e985f28f461789faa3c729f45c28a22a30b29f45e48a849f5b19ec7d64f8d8cc2461259ac1f50c4d2b8659a8758839b07345708f8ca3c3114422585bca3bf2a2c2f68a7ca3bb0fdc1e551db946619545164e0583fa38128ecc2ab0e85475e19b831684af0b4c0fb825683e707cc31151d585a6095c14a8742a3a70d0476251d194fa28dc4e88a22a39f2a3c32a8a7ca39b2a3c6328a22a07340e454751cb951229ec3558a908433086432151c983be0d8416c8ba8a38f0c844fb515ba0ae456a601c6571805471628d8b54a1bf437c520518b8a36462a8e1c21b067a27d467f51c18f4e1d8a80dca451422290c524901b144946fe24283c9090d0806100894a8363059c0d850b5949a42d452a4bfb97f6006a8dec3fd090d46ee244848d0c7946e63c087850d6a415a2e6c5cd0b9e1d8a8dbc2b3056a18fa8dac5c70b961d8a8c7d18f14f946ce402861705e221128d8c7ab0cca3d628d7c4050bc146b615d871aa357010c0228640a353190431e82b90e3527a652a86ed14a5121e32089e90c79121624384850c790d1e3d5867f068d03c600f859d0ef203c28cdd19b1419469e2f98694a34b194463251a3951e353454551a18a422f628cfc2910e91467651f8a41148a2204524519b940a28244408a02a33330cc1d851858c4a0a54310515ba0aa461453c5119a23229428a9c9791366279c561514192e226ac4ef8ac28083011402084f09d93081c6734929940e345450248a185a2085c12a401f803e22843bc80f10b52169c19c80f309c63b22450c77901e2163c00f91410eea454c494904f0a8a22848cc8c6e925319fc4945153992a007a8a0c779003e19c43b887751252413c2c3915a9253454c4949140a33324ec4548bb31a2a294c5368f87140d465e3a4873f056206ca6c1c55b1b0546563558a30a29f041c44f4d83a29e301a554caa90c2d1e36069811a88bb108c210845d05a917461a28b40823b1e34542401f8ef21dc43d891950a1e2eac827801f0ba2360c08e401f8a1e040419f801f09da10443b651958ee246463d88b429143143c080833f1682007c20884ec81e74644578401f9142040419f801f01e5464e2878bd8a32302245bb4d0d867a34328c7ca8b146e2a3c78f8a2296870cf45a1428b89ee0a2a834c5a70b52006c8344ab1873e2ac28c6c6a319f945268a48a32871f0cf46a84297852e0e3a5f2c10117c9462e3418762a31301040218318a08707ec82151879a2a2a2a8c2ca75143229f453b865105961bac6855081a10229ba8c1c06b03fa0e4a8c0c6d91a0945fe1c28b79061207f4073807080931f543ed804903b609028bec6711d6d45ee39588eb0769318e5178a2d18c628da8a6c5270d0645328bcc33f22ef149c76451758a4224c28b9c7310d6e125a8b8c8a9099945be1a18b42a2db0cec18d4be98f5619f42538be8a2d7301450151699936287a230c46105a9352e29184a71a95157606a855d0999459e06a84cca28f1ae40f08ae69ad300a46b447dd8e021f72582ced91609007e00f9146a0d316a483451618b5a001280fc341203d3fb62558fec9ceb1c848b0428b86460a2a6b4cd691ce927864b189e0a2cb1964699496f814225ba680c9631a01458e3258ae883a70b940e94f6d8c9a3db24d8c3f913611bf62f986fc929f0b644a746cf84461b3a450c33711414586315908ca14b0b64852515f8c961d723c5c2230f150d36222834c9f1b11147c6515d813e02841da5125833e16fa882c0af04bd03c63b880f08f231e446a180129ea3143c275910509cd3a8619f8b4091b30cf459644d5a25e215c60240f189aa03c4285876906721354078850b0ed21d8c3d5833d0eea41b486188d9148228443288f5091b304d446c487f906e21fc75049298ba224a4892515b98de00144948a389aff27ec6e08a06925317446bf8a3d125228026bfc55b21a624ec4a088a90fa235fc37c90fb18b23e1c4fd515983f642ea8abc1f516e5) (q (ReplayFast.packedGroup 6 0x287c94185870ba228cc53c81df06420ddc6928a810c9a27343bb89a8957f14ec29c814b07762afa2e8c0f325061df46928411867e149c080920b17123e645f18c9881e74a0c522813514660d143be85271a4a174464c810118460c5c5f18b89043a33bc07984ef082240f2941ca8f1b921e9c537877114c61644080833f17020c5a940c33f12852f4e5e982f691e738bc1bb88f2a4ff19ac6ff527d81d63d5293dc51b193149e668a8b250b1e0fbc7ee4dff9bfe2eea93bca3913d2316293ac59d1dc52c462908b10a4e700fc92c52718cbe35ca7d9c33d1f65005e3d3801687db0fb48a5521386422ad41bb921312753cde5988f36a38f21c46bb4f5d8d7a0de47ae4f319e62471c4fc4f3186460cb45074e21940a297c5358f31145d085610a8e20a4df28ec51c89fb1e6628927c2c42f1f0949b652f84ab14a149ae50a84ab142549a604a80930e3d499e73485ed000a290a86ec3951475030e061808c9cd339a45164413a1ba104c3114dff8a1e19ac1fe8dff091a48f2806c9cf133602120eacf1f144a07543bc8a2883ab3c7c6a683970732265c4e586570d46319448687e915ba27142178aad107a40340ee81d504b9225e239825d1086225c0428599069940362f686a3201946063399180a4cb2d8c43287850a760d7c097835ca4c728743558a18a4c30024508525f8bee21a40df8632a41b0094719920d05fd420651e83952101310e2bd8c42a4bb19848d4525b8dd2316274dc0e71d354966287867719120ff471a848308b9104e209828f0365485e073833706110386070808c9ae71b8c749441fa42e0c1a1fbc41f07ee0b542418d729af31b246bc52578cee341292ac7e724a7211c14e470d8a3638b2385c70b0e1a0062907ce3305f6009417f82dd06ea3d325edc32103be19342f588dd173e326c30a8e3305f6114c1e9874f241d06c619f8d8b18462f6c0d84d658f4e3592928c5210f610f463dc83d10f7532fe1bb8cbe84730b2c32b82388747025404b83a2a49f12ac5694f5381a606947a984d2a49b29342c88a4a81c7038c046502ba0562a12925c3391712024c0c982251e214926382839b0f35491e3ba84390d3d367e2fa8d9ea48b0fdc921c3dd08354906200923f89ce168c91ec4ed1e7e139a215ce470855061e0c385e09bf34274279901899cf03b42be84da8e37339c6fc871b0916139a91dc6ed140d48e650484f914a9427671183fd09e613b4273858f032a168c849d0930031388e711909ca46f198491ad1bb090d48ce27983fd09da139c0ca900b183148c6534859114b933e64b1897099bb1c4c38a80188d9b18fc67c871a8123065c66e408f8dda2a32046c08d0122023c00c40a98e1201bc366874308ae1ddc34f80a91c4d48be10d86691c4d48b652b855114c91c46388870f003148ae1fd8cd4a4532d8c32c8aad0f8e1eec48486bf1a361c1c3c09227889a3202912ca5d0cae2852911ca7d0cae288a910ca4f0caa2952905c3371b1547c626c84db07ca03b403851c38a2a2a52605c9191249176e291804d0bb5059e0b381ae831712ac605404f809a36a40808c730316013a8c4c79905521e7274ac67b0dbd017e33b893307d2361402f84250bb23af26ccc33d1439355e39283b4994b366450a4b7588ca1362489cbd70999241619c830891fb14141fe866b19b6355c22e45138d6a347a0d8c5d10a2606c4080841109dd231e32c8cf4917b158c3588780913f478426547a597421c0c23b8634805f1d3416d82dd0f7a27640178cc2810f1bac8d240418a7e11243c0401d917a11543ed8567050632fa00dc3251c5d006600c889f010e329200cc01d0036006402045db894e1a04211404585b22dd2011c50f003a006400d8045113e13bc2c785db00451d868ba86770ec21d8a2edc019003600743d285050bb51e968c488c7113e021c5788e95003a006c00c891319261e943d589051b0623f2795c5211e55462619f801d003600648c44f2b8cfa3caa3b0c7610b9e108a833c4f30036419a020c58f008146ae8d58766a37b0fbc27751ab8ed219fc3d84b918a122e4268cc5791a31408e20580ed11ad3cfe2728195090d3cbe8dd8487032a13b2784c54b1dc316445694ca781a213320d8c345194e362c0c481b09c830ff46448e09090646a24daca9f0802086c3318cf9203a39048d58cfb136a453a0b4c5df0bce05a40d74e718916108a65bccb7192d30de21786fb0d252d9e5b38758801b2d8c59784ab1fa21e04265828502aa114c3ed87c500ba1fec4438903001a035c1778c37238621a2006c00d01623dd41ec4c37965e132c2298e711e7e1eda57ec00d015e3fb44cc84730869273678c8f2e8d9f145c78444e38672040a242c36523e108062c88a668207143c77040bf9ed2227a05ec3391286234c8d88339186e48443328ba3017a138c2d486cf063102f633291b10a920ce461b92110ef202fc90381030a8e1dd424280bd063208841008021241601bc4e640bd8672040c33280bd17f608840c98f10817b252c05e820092bf28fc5248c35148518ee52e8a670d562982081c1030cca0ce48ab41038cca040c010895f0c76040c39a92228c77199472641038cca46ac5f0863b020646f23c3c3670f0d040e0818e348c77199457e4103820618ec9109022a44719946875221832e2dda90fc3f70c7948761c283e51f85) (ReplayFast.packedGroup 6 0x24347b68e452376291468486ef059633f42cc87310d6e2ae28ddca3909ee46ea6b2ca41067e35945249177082d359664a8d65246628f2375ca430dd60ce48a552918a3e1da2947c6790c45494e64a91e0a46716b400f8a3b23c316446844f4583b22af44734baf9ece2eba23dc47b053e1f9a6b4cc230536085c4594d238a1e33ae3358ba29963105c5244afd896e138c0788a3b112b16b42558c95149228f42a6872112c2273c2718a41112a229459788a910a6233449d8cf70a7216f43c28781089211ac1428cea912b325452484ab147a1534265867d0e42225457e8935127e214c46885390b7a47841dd846b07b2348c24c4afd947e29242558a3d0a9a132c1e687810d42188244acc95149212ac51e854d09963f3425b872112c2273c6af83d3112a32c46908f450fb6202c4498afd10ca23347228d6895fb12ac29d853915fa04dc0408434912b28e42a884ab0e4224ec49a893f1152214c4688fcd09960f54900853b0a7202bc0a58d11147a4a4c2de813708d6126444a8810a40316448ddcd11147946a62d280ff1721456e2b2914781a22ce2561cd21117a1f6c6b38f9f0f35054e0a992529577346c8b18ac28d731ae41b981e11e2a2aea892c6f721eb0e5c3cd50ed864a2a745b28ab4a10b144c522507d834a2e9a272c58f09ca42143cc50718b2a4492006cb2f001a3f325fcc33b178714440274ae385ba033417d4abd8e961d3c6e9469d9cae184c30881d907a10c061ee84d8838b071487c42758a0638b2098c3d909a102463238131151a024454989ad24b62f0a04dc3fd0a1248fa048c64704ea2a34510865115062af457183fd0c822eec15c8c5d01361a7408380910c461884278831706020f7c0c880c2957b41c4098427584ea2a0c54686ef18b204c213ac27502622b8c323834b0ede2a443ba8a57240e0cec19a903b141648cc51a80d315792b8e0988a8d18b62a2213ac64704ea2a242818e2d15262c0c66d8bbb032a402a13ac6870c8e2a342818e2d15262fe466d91bb235104c6523877715122a3462b81310a06291c3b98a8d0b1e336c541905d04ea191c7164275948e1ddc544877315221a943bc8a650b1e139c1f78b2511d22d8c3f489c10a561e02098ca470ef229943bb8a890ee62a44546922d197624f447b813104ea315c2c7859114e21dcc548877715121a943768ee30a122a0c27584e7234e194408383f907ea0964510801920fa041214dc50d1b5109d6523877715121de45328773152248b465d893b18fe09d42c7859114e2142477184e721da2a0a13aca470eee4802098ca470eee2a24546877914ca1dcc548922d197624d4429893d11ee244449d880514ae1a943768981137627bc53d8fa10bda2b6c214843121ea184c308872b036e09d4571829b1086225c3f187c30262266287ac77320ba0ff4546877715121bb43bc8a650c8e46a48dd8ee319a229c255fc029157d384e19690f498d7384c63547138efa1c4a2a2c77d0a893d4e27b8f5297cf47d45f350898efa456a7ddc3211f7532de2ad8cb6997f19448444c37864632fa4c1c5f3186d0516324914681cb15ec4c1408d81ca023209fc13f011905060a0808c820b041404640db81b6023206fc0df011900860108144a51b27f44ff8fd11419464650a855114252af65328a5715222af47e84fe583361782639caa30eb2194c50f484fa322213c36886c90d422a3c5488a850c9e4a3452c9291252a4a3c3ac84f509f224ac5398a0d12223f940d6804d18e54a3e368919115222a14946877514ce29643648a8f0c9e1a843ab892b12224a3c94491450e514a5e24d83f908354a3e36886c9151e46445488a850c9e1d5c49589110eea213c0a386a1251d4a561978331064a288c5068a3701ce0a4a949c54b22494a3e547864f14ce27cc4df8985228a412c722928f0e554a463688a590d922a44547864f0eea299c4f989bf130a213c0a386a109e61d5c4958911228a412c72287290e560e6494482c2a51b1b443648775252214049465291909e0fa44d0528da43a29ca944c4ab0a9e112c6664ba581d215f428c8ba4954f0134553521d840240aa8c8c6d1243a18743649190a43b1874285838ea0e71874386c6790e19342e5148135147534263cc8c7720e5187694286d10c3a1b24684877720d934263ba861d0d921a846848a33145228bc7338a0f144e338c49e8911234934263ba86d10d921a842c38677251248746848135143e2824531928d01a60c9c2a88d0b19c548769368a5f1436427c5028ce301a60c9c685c93b1152216c26883cd0c4a074465f4d098cee161c3ba884f028e1b4436486a1026a4a34654831f1a12194450a921d13ee154449d80d306ee22a442d82ff1af61342684c6ef0b0e2acc1bb8fe71276342c68489c712b2264c50a89f71152154406984d11c8a1e6c225928f87320b0a946c4ab25171ddc51d52898d921a8452a8a5114261bbc3288fe6a50f03cc50452858cee1c32941ca73034a283290eca231426338c50a461d867218747c8509fa062294264fc7b11c991c4e7a390be88bb1c4c22e4a9b94d63744502499d933a327c04640e181c20c2239eca9b0c9e24ac488873ca0fb07bc84f409b80321c4c04d4be38a122f8a25ec74b0f0212f43084e978b863a5a81ec0eb20f93e662558a5481e7149c5ec80f28ba3487479e40f381e6))) (q (ReplayFast.packedGroup 6 0x317449381071839249e3be83fd158a2aa458184f109da2c042c785090a1e2eb48e5855b124d064e10d8f690cce33fc7fa819300321c4415788a10432103c3a14c7d94ea1aac53f4c2f8b5a0022615c00900bd3076388921f02092fc619d81011fe92eb65d68a6897ab2ee453b86c122a52ee635986ab22812eb63558a6c97431aac36089e7157629fa580ca530d56293a57ccaf9063e41545d08b0114452e869318af9063e4154580c32f22ee472a57ccaf924c60cb45544afda32a28b257cca23065a2832554ca070d56280a4bdc667093a1cfa4afc93b17161d6c3ce8a650b2229c2455c5bd0b7e113c615473b97421c0c7de46eb93ea0c52210c75716ca032a1fbc50d15490fb62cc897a847317ac46e8b6310d22e0c176878281c30ddc7e840bd8c0e3dda02fc42104720fdc52480bd01c20fb45ea87811276216c02f8d2513f619ac51c852117b22e8c5128bf1186d10861fb83ed08c2017a1fbc05f002e32c451e8421047228e402f8d2513f613dc255852901c228fc1fb83ed148a02f44b089cf13360c7c19c833d144a2fc49378a1101a622bc32b8b3f241e22aa210c05f0cd62cb2070c3ed047228e405e805f0b0e27ec21086eb0f4e28f40708a250e7628ec2558ee08e771dc421046eb9c3e017a23fc0d31e6d108602f83ed08421186287845d8f6231f2210ca490b0e27ec02f866b047228e405e852122ea2e8c18f8a252076434c069893b1f4e22a442d874f09a235ec61b43f780be108451f865f07da117492c850f1fd21da2070c5870cbe49c419c8ec524ae455c01f806d07160fdc070445d884228fc2c389fb00be197c3a68239147202f4290917523822e8c18f8a49144a40ec8fe442187da291402f8421147a19b4508866b0a4247045d18a4924262892210c05f084219b4508442187da16b42f68a4300be089c3358d250a1e0ff4704803f08b90fb61f689fb0842017c3328f5e87db108402f8fcb07d9108629389fb0a420fb651e8c95149208e451c80bd00be138c8a88a248473146c7eb86eb00be0fb401f8239175a0fa4757873b1e710fee28b8fca87db017c11c83ed147a0fa475e8f8d1c8d0fb63758fd7007e017c11c85ad07f50afe2c78cda84733f5c11c8a3b057e25043b8847e857f08e451d83ed17e21bac50889fb144a0c8c59f8421149240ec17f80c50d9e146c26e83cd0eea257a11cc3ed17e21bac5088a25147e27ec191805f08c208245548839167e1f442108239149211fc81d8b7b126a0bdc3a78db710a6291437589fb07da289419180bd00be18ac4b089cf13361eac6178a3d057e0b146a78591073214e47c28c0e95530fb45088a25155228fa230c3ed144a1184554c8e5128211fc64a8a451e0e1dbc521447f87da289405e8c07149111861f68a250dd627ec19180bd00be2cfc2108a4908fe40ec52282ff05ee3c543328e27018a1d3c52186ab0f1224ec8d9851b19391086375805f192a2914335851b23822be21fdc65f0a360fa4210842507f61182375d28100bd11fe9098a4887db3d8c02f40bd817a11fc51c83ed00be145c67543ed80be11fc51c80bd0a2e3ecc5088fcb148a28941f68a492426409c51f43ed80be11fc51c80bd0a2e3ecc7e58a450f4e2c043b783ec817b28f43758a45192a29242a68a3b00be02f4332847f147215242828d251d7616a483487111839257e5218a49207628fc933895f17e21aac55446eb88fe28e43758af91fae284257cc72100be089c577c03f11f91bae02f847f250228e223fc4b708fe16b42a58cb1217d11fe02f866b147a017c29091c11492154451d841787fa42e202fc41700be28e40788a3b0cee11fc2a8854b14921ce451e447f88fe1c8402f80f114762ee420b86770a422e8c20b8677148211fc37786eb13f6017c51c8961139e2894069832319521ce4524833d2076301c50887990f363e9c49d89410ca20b2c7f383970e9a31fc3e88f1b1eba1aec773862e8dd7161c20b447f882e29142c3805f01e228ec51c8c951492154490084ab13f6344451e84f715a62bf4512405f882e017c83986770dbd017e520841708fe145c44a8a450dd61bbc3d38fd71422194402f901a912b19c4577447f9fae105c2c3851b1b0a0fa433b803f084a108423f84610e761b7a230c4610dbd1bae6c284168b4344e45d14417882e325452088950b4228ec68885050dd6284455fc33d23551bae5248a3d0b2228fc32691090dd6216619c927a8dd7089c5248a3d0a9a28fc4e7899b144a2fc481d90d31a660c845e9893b126a1afc3a782dd05b6216c4c88853157e0bfa2d0c8950a0a105c2d0867f1f8d168644a8505147e105c64a8a49148228443268775148643fc35586eb09660f3442c83ef0b42139a375c6ab0bd615243c087991276163c63f8af91fb9105e520841714921bac658c77114752ee68f08a3c8dd7290420b8a49177228f444a87a70a2e1d8c3b3876f148a290434186ea977329045dc8a44912b28e40788a3b095635944fd8cb11f1628f42a5859115a6289444a8d089f1732c46b280f1148228ec51c89fb0a42452c64a87ab14922eac2a890d3144a24ec0698f8aa297148452284170dde29245ec8b7d0ede452a658cd6513f628e452084f7147a46ec5be8d11196146ee6b289fb1472289406984f709e603c45208a3b147e25844e7899b17b228443268bdb11d2) (q (ReplayFast.packedGroup 6 0x1e9c32387670ee60cf426c805f143e0f3449c81df1651091e5438a790bda4a1c28b8323049630d449d880510b6091c1e684dd018a0bfc0ef860d143e0cf47d9882d1501091e30b861103be287c3238fc683ff14143be8b0107d2141427584d9134219dc3b491b50b1201bc233845f0c52091c0ff4b0187d213744d0806121511f5e18581fd0fae0c2257ec0d90016441239bcb0307fa108c18887370c8516162c083890b0207f4186858103fa161443084d70c4d2be671f851101fe48dc2734ab9969213c255bca63250e3ccc519442f86ee2adc2178d2c956f1c841bb8a5314c228744f389b3156e3f441908fbb0596194449e894112221f4461881771cea469439891250f32391435d8591157110be49e88f7126a1a942f98885138225644e38993142a49ac2178431224a207c1f682dd05b62aba55bcaf923211d563be8755180e464455b8af98aa2298c4428a60956f29544428a52955322049098a1a93532a3c7d08a8a924f2f946b448f98aae1f7a442c6a5197d212635a8f46808b287c0228a808eab2a143aa8a808edb154441b47558efa29fc84f8cba8ba727fc0698a4a88ff28b451986b51e8e24ec5c58a2d1466283c32b847f20de28d223fc9410fa20d2c5198c63141e349481d8f3119e507160e28cae87b70f6c474927887b723745b186110f020f3490d42d18f56145c3b6424b8efa26a40a991cb049645e4554424b849613cc4d4877d02a6472c33e89270d420b4458084f7175a1eac2538be90eda1cfc7f4871f09163caa168c9a90efa054c8e5867d049613cc5d18c7d19621c841688fd70f562eb4004805f0ef218ec2a685910f320f6c37c87050e062f2c4d989e709322a8455b424b93521df40a991cb0cfa092c580851b05a21eac5d681a50ba6164423f863a8ba71df40a991cb0a3626a433e8bad07b616fc2a6863b0a3611fe7eb8ba3001210b63bc805e87b731f44d4877d02a6472c33e8cb1119a2d8c8c48aa116de2f545d18d4e85a31df40a991cb1352146c5c9424b821226a43be8153239619f449386a10a1e0b443d584a717d21db43a4873f049639c438f42d18efa054c8e5850f124e12dc078863b135219f423f8ba315f900362a8800c835b0d0493e41538ea631f44938cd913521df40d6892512562d8c47681530c8e018c340873b0c76498c1f68b271741054e4d482d1175a129c0d6892f0fa224ac476892518fa249c66c86a10efa054c9318af91ef20f6c39d8ba1073230cc3cd83b30dd209321edc77d035a24945b1837b0f0a155c31d842d072a1de4675415385a22eb40a9833107b62aa2216c2d1175a06b463e877d1e0a3cec7d883db15f10b4663e81ad177a24945b18cb116de2a847c48bd482a731f40d68bbd125623b449287e9124e33645cd8cb102a6192c53b89df208a1acc7828d1518b20e6416887db17aa3b9c41d84731fa62e3a168cc7d02a6192c53b81ad124a2d8c78290990efa0dec3c285570ef218ea0a9c22718fa06b45de892f0fa224ac476892719b232c44d4872107821cec168839902a62f54554805700a20dec0d0925485a331f40d68bbd125e1f445cd8cb113521c848728f3b1d1a1eec5ea8849186635920a9c33b044e054c57e81ad125623b44938cd918fa1cec5de8cb113520e6406e8bd5175a095e1bd856116cd054e0d6892b11da249c66c8c7d0e760f045de892f0fa224945b18b8b173632c44d4872106ee301c8ae801b07322f543f3805702a506b649389a90efa095c34081ac84af2be48f641ad835a2c046388aa9067606b44d48b0104ae13d45d684a709e631c4554804d0d42249c168842d0256174c14d442d835a2c04638810115510f6e4d4831f064a037457e4257835a2c046388aa9124e26a43ab875b0c8e3de418f832515fa2f0c06ec04d2412129c2918d4b084a0f1406e41ad924e26a464686471ef206b43ad831f06620c945548afd0a3a095a0d6cc8d09e6249c63e864b1ef206b44d283c38676013a168c4f30e7e1d24211926909160ac483341ad8eaa31f43258653124e3de432389a90d4206b425384f313ca27b483382d11ffa0aec3a141ad89e626a425381ad07e229dc4ef84b718fa1a8457e905713ca27b4833829905a2085c3a182bb056a3c141cc8395063a0f0c1ed81d1039e04121f8c3f524850f6e55489a9094e16b43598c7d173632c45e9888516be39145ea43c3955226a42538a770d66249c82289df135631f466c8b9b19621c843a782db05ba0f0c0f2888517aa1f6c02e883b0f6e221c12e842d07e20f6c34d881511f122160a38b7b035e216c49d8d150f0a163c2a485e08787208441388250fce1edc44287e3109610b41f883db03420a743e883c293db168c80a49e58b4a27920d6c9a9094e013421283dd07ca0cec0d680e901be01c410982d313d906b64d48d4b009a129c4938d3b035a01c48ea91e909161c7a646c9a90efa1d643ab831f15f20cc419284f30d022aa457e8257991a01340758f1704ae3d5472390cc9dc30e648cc4ebb866e3cf2663ccc70f090296052913a9c131acc68a8f051dce2c925d0c92719b231f41e08b9b19622f545d086fd14ed34f62ab8d3c98fb249c63e4db78a922d9a6bdc5a319b5359616683b2919323242cd4d4f9a7e2bf2675ca430d5628fa658c6bf0d6229da64ec3130c8930762d185a50031249e4d4866707fa) (ReplayFast.packedGroup 6 0x144029836d05b20be417e831f191a270c2928e4f2282077c6174c8d864e30be8c989c698430b641b685511f02270c4eb855b1732276a437c60510dd25ae193836d05b20be40628e9d1cee25ac610822705ca37744cf89ab185e269c1f4851517d32fa46034c7d8aae2d9a618ccc509a1309e6118fe31b15300e0fd835f217530061b38b6680c719a40314ac78a063f0c2fe84dd134200fc046807107ea2b1a5fec75716332c643994be98a92138230fc7950c3e03b4430430387d2161426f80ed10c20c0c3ca4bad8be22e6e16f881e9727209c0f249f18d6a45924f1c101063a088c00c87618a1a27923aac0df09b91b3e3588e0884c7098c208c7b1052f143c5d54263852e19ac1314297852e31dc02f87990eee07fa14bc087116e03c42c78297136e25f44f58a1f14f24a1c5318a8f1502193488485eb065a16642cb8551085e2ef43f387db068a1e5c208442f8d7e30044de434583420dec66342978b1e021c45b80f10b5a10bc36790311436297c4ba89e3135e29d432b85990b2e1ad41a2893b127a24d4454891110a6319464086f70fce2ab444d849707aa110c7f6926d052d1b3e377841198b2017c19c8f510822309c30ecc171e2110be54283391ea2435402f8411184e3c441c8877723450d1644086b520621e0214bcc0309a202bc72b423382c248c411985910402220452f423394c616445374087965219dc2c3803f17aa143c6e187b10942021c6ff861d0c461ddc490876100be496c92340879652370c3d885ad17aa161c2878f31007e19dc0ff8bad01e2021c1198985137e27cc5118a67151e29645068a8b150a12ac0698651172610bc63f83450dfa154c2a78296885f2a3c5118651059627cc4df890f173647321a2c8a918fe13444f890ea84673cc41a28a1f1412430c52a8a63150e20b406984ab0aa20ddc3aa8fa712760b7442d8233186d0d163678be9068a10bc5284be9885e297a367c42f14fd0d162a88cbb12821f4449a8853127a244449d885b0d4a12ac1bb842f22ba286c5028975135e0b2c7dd8d77186e3bac3678f1b0e5e0e5c0ed8b510689021e51b8a0f1466289c5148dcf146228bc6718d07010d2f56594867704c52eb633b8e40974329842a88a52894312841f384248ec3143c3b084e696531dcc5944b9b8e623914892828d089e3c025c9d1e506e6076c487885b05fd2ca6664805f00121ce633b87388da319dc29386d10dbd2b1e22f841c93d3069419681188ecb12942bc8f12824314842bd879517be13640b584151e2604842f440459a223d6433b866b00be01142908def165101165318a7914663e640224725826a017a336c3431aa1149e3d88d84885b146c80c43458fc23e1440881370a7d07fe0ff8247151e1dc41a28b93085a48646f58c530ee62912216cb9303fe091c5478771068a10b43b98e4d00be1e9c6298dea885b39940ff8247151e1dc41a289e909564a1c5c987391e1237aa123c24713d207fc943842d1cca034c543870113d625f44db908d1b8a0ddc1918a450ef20d1425585511fa23e9c49d82dd1152216c2668c3709e608cc7d98a1e885b2e4c7c84263974649447264247848e39945c98ba3048e39943be8b930a2e327a123c50503fe2e4c846877d0ec61ec41bb9027048d07fe5c982630ed20cfc0ff42638a4e07fe5c986ed0eca29b47a781ff13d21bb491d866d15161bd437b8e6504c61544530877900be447416c80d3064630144a78b9f10e21c92131c1ff13d248ec73280d30dda19b4545908d17261ba41318227064e436c1bb921312763e9c70e88a90e9e335c26882211b25098e0ff89e924761bb43368a8b211a287406983770646301c7d3893b0e9e3ecc4548ac683ff1bb43b28a6d1726145c3b48d990dda19b4545908d085a399413186e924263eec70e909519ae1de411081fe885b2e4c376876514da145c5d1426397261bb43b28a6d0a2e1da419c8262850f0de4766426397261bb43b28a6d0a2e1da418f923b0cda2a2c4f3897913661bd437b8e6506ee2e6c49d894110b61f4473b8725085a0d142aa86cf0aae454c1618085155a362442183951b323b3c0ed800f04c60a1a367c399033a33c2216c6cf018a253c21647258e4a1aec35e8d571e3606748a94b9b8dda19b45458377211a2acc82f86a11d5d2bbe28d845c8ecb48ec2d6866d17261ec43b28e4d1cc91d963768765143a19b42d687b11516484c6c18e1d1b0a27a23b2c66d0b5a1ec43768b93044e36643b2466d8cda3f5c5c9866d211a48645778b930cda235619f92908cdb42346928771068a27a4376908d24762e6c3d38deb21d216442a584f70b7e23543e88773212a19b47698a1c9737387c846434594c61bb4530412d868a147c096927c972719ac84640a58a2e02943b44b498672193489b4b2997b2286c8e08b7d0cee28bc53a876f1502423478f8a7e964f0f4c30a4b0b8dda2712580c66f17f920b61cb8de08467076c4f5897d136e08cc2aa8557052f1f6c146c3ed0fce3e7c585423393d625f44db81df14f2076c0e8832106961a1c3be82e5180e24ec49a893f12821c7463f8b8b10a61f441f6882d028e068478d8cf10fca08a41188233072204bc77281130eb203d4546831d19f6197c1118623052e0a341ae482d9f0a14fc29c81370b2e356a123ca8714f217b44168247151d20b628b92190af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64e05482d103a62d8c1b6878511be11545cf82d905fa00a408885ff02ae02cc4ad86a106aa32e418f839506423c145108193150509e65b188df10aa0b6443483950d1e43e2059c2d916c621541ca8db480c704445cf82d906da0bf45b1878502ae237c3508355197202a41688855097e02cc29682791b6a0d640bd85310272203c3fc80d906560c9c52b8a651442018c36f452d816612fc0ab854908aa031401487c50ff603641958e0314ad090e08280c282232e7c16c836d05fa2d8c3c28157005232e408884bf0166363c5b1836d0f0a237c22a82d110aa0b643fa87fb10161f1413c8db506b20e74298813882232e7c16c836d05fa2d8c3c2815711be11540148cb901520b4443481110656031c4dd8a7b1eca445a088c2d910d22d8c46f824b0d0e2e7c1b682fd0f0a055c22a8355005232e40e980a905a22154172824314f626ac4ad82791b6a3564917835914ea02bc2fb85f50f821f0c40887fb108604441cdcfd101b1090e5b1836d0f0a055c46f845500520b4442a82d91b62239c3e287e310221fec4218afd04be1544121435583a62e7c0548c1b1519074e05482d110aa2e7c5b1836d05b2237c3c28d2d1f2e1a8422a86b5073612dc296855703a632e417e80290f8a1f8c3fd884315fa0cac1938a7b1d2a28820e9c52d10aa2d8c1b687211a5a3e5c3c288df08aa0b442ab802b0fc6210c1aa8531104e0b6443481d310dd14b61cd84b716c60db43c288df08aa3e5c1688b9f05ca14b43b6802b107e089c19480091a6a16b45af483f8a5a1db45b188df0d6a0db43c28f971a5a215441f452d86960b945b180a90e42237c35086b5073629ec74a905287372d8c16880a9127226043908a57160a20ec40580cb0a5a0db43c288df10aa2e7c16c81d311820e6c17e49398a5a2d8c39088df0d6a3e5c1b68d2d0f0a21543b681d3107f23040a690a506aa06dc7df883e918300ac5b188df0d6a0db43c284551f2e34b4168885505b21f143f183471022209c421886903ca0d5405c81b7216d090e5b180cb06da1e1446f885505b212fc0668869027205ec121476d96c60db43c288df08aa3e5c69682d110aa2e7c16c8cb905fa0cac01481570f8a1f8c40887fb10862bf41cdc4bf019a21a4121811187360e7408891f8848743e45a58243022114b65b1836d01521c843c288df08aa3e5c69682d110aa2e7c16c85291fa2155c9168965133e1f143f187df0ff6210c0e9851919720bf41958afc8a332d8c1b687850aae237c22a82d110aa0b6429685188bf7363487c435586da0b641aa90a50546363228cc34710d1115e5b188df096e1acc1b68c350f0a152422a85ad05a22e7c16c8b0715d60be469a8b5f018a47fc6d084db104a146422b8007131e25ac0f2445788aa0b4442a836d05b2115c296886888af17ec35984568e1b17cc2f58ba10d92293c2a88a5c8cff26ec4c08aae88af21546d0868f08ad14b629884b1036e429222bcd6b06b10d1e141900910dd096628b8894848701fc09c40a990aa2d8c16c8ab3072a301c35090f916960964296870d0bfe092c1a380a90486294407885eb193e292a121c2d916c6301c5598855072a14b438685ff04960d1c5cf89391696053422a8db505a20b941a584570a52090c4ac8b5f0b5a498222bcb63180e2acc3508855072a43e412c852d0e1a17fc12580a91696090c2ff8b9f05b20b941a58ca51962437a121c52d0cfe3f3a054c77d0cca1c247138ddf0d3e1dd4923806f0152115c156873f03661eac121894324210d1e5cf8b6306da0b6425b8fc5180a3f443ba8b9f16c60db43be8ca514b60d1c946470d8a5a1c845b18c0710aa0e545a5814d1566115435082d91b6a0b445cf877d0e1a2c1c57587e303a224043618687049638043b684b701e23c1484f476d96c62acc296872105b221541ca8db5180e11541688b4b029a2e7c3868b070fc624043618aeb21f21a3c41381b703ca089c02e88c10acf2d8c6038855072a2d2c0a68ab308aa0b6400288690b5a14c42b3470d8a5a0b9418f83210eda1c345098f311432147c648470d8a5a1db4191914d13fa1c34501476d86462e7c5b1836d05b23f143b68b9322d628043d58d0c97270d1c2c38a688edb0c841728f311432285c29288948a5b2d8c6038855072a2d2c0a68ab308aa43e416c8db505a22e7c1b68b93005202bc3f187df0fb6209c42187f9101630846288ab50a5a32e419180d90eda12fc09c807f022221a2296c1b70a5a0792628ca55180a4a1a296cc07029a0b941a58227218631446c6807f0dee04e4296879e98432d8c5598c0708aa21541ca8b4b029a0b646da82d106da2e7c87c8b93018a152466f4b9385f20bf41908323005606dc94387e3156a2e4a168cb9f16c60db416c8c2113a632344f78ab3180e0b44350854913d62ad44ef8cdf018a0be417e832103a24a3c4e342d19842274c64689ef173e2d8c1b6877d05b22acc60386a10a92335c4e3867f19be031417c831f06460b444e18ceb8a3e2afa66bc39500ee01d4039805500a2014c49c832113be2bac0e88d791c02454c78289c8991b2e7c1b682d9191a031419282f8997f34c44394cb18bd6327e2988868991b30844e98b6306da1e142a48c2f8a06136a610cb63195e12dc5cf855b0aa2276c4eb8c2113de03c461780d31a4a270a617c4b701e201dc03a807300aa) (ReplayFast.packedGroup 6 0x3f7c71289db1fe2270c8d483558e2238d2187c0a10146196c352842c85eb080c4e5825f13de0ca4029807700aa01d4028807303a6454c187864706aa27ac33082f4861f0c3c4f583558652014c03b805500ea01440398eb12282077c32c839a861f0ca4029807700aa01d4028807303a6454c32d835505eb01dc03a807300aa014402991411dea2efc783425f84be27cc64a89eb03a6080c4e5805300ee015403a805100e6454c17a890f100a3c1c4ef865f0c4a325411383e9010d097e0e982031396014c03b805500ea0144039915304be09e61bb83211bda457212fc07700ea01cc02a80510d423b545dc4203840627bc12f89c303a6138c4f582f5122a1f44196827922b90bd6029807700aa01d4028807322a61c840ff80a101461cbc77c86a10d46191c31189de84bf080c46989ee8407014c02a807300ea01dc0288359228219640e9830f13e6097c101915318920bd4496835f172a0c1c062809d013e0c7c08d833713850d6618789f304be0314101805300ee015403a805100e6074c8a9809d013e0d645b9831f0eb60d5449689eb172a0e4c08d80e713850d6605080a30c8e19744f586a517f90c3e197825f018a080c029807700aa01d40288073013a027c1879141189224b44978b950fa2046c4e18e5b06be4572187c0c5013a027c3ad892d172a046c4e180e710c20bf6330862284bf080c17e89c30666097c4f9830d06be0e241c5915d10e62e2c737875f13be191c682425f85fa270c199820303a61d6c4928b6300a601dc02a807500a201cc8a9830d06be352469686a104be092a17ec203065e1d6c49787d122ba0d7c19b830e85eb35543ab4203865e1d4c029807700aa01d402880730142027404f82fd018a080c4f9835922821964737892b125a1f345ca823f1fd6270c84e82f502250d666fc866101ce35cc682420385fa031427981d306b203ac4e984f513b6105c8d489d70aa2080c71a86610e220d544f5420380a601dc02a807500a201cc101914086b31d4c04e807700ea01cc02a809f00a2014c4e18df9213a4504581874701ea24b45ca811285fb1d4c17e86470cb2277c6fc833716e50bf6186835f197e457212fce0113d5080e12586591965074e12f820313de0cbc17e89df03a60d5605080a30cb60d644c681d11256188c4888d0285fb080c4f7876f13e6028405187470cb224ac48882fd15da27aa17ec2fd04071dbc10189f3014201dc03a807300aa0144051805306aa276c27189eb08b2115c8a086b50e6624345b188490a26273c3bc89d688af0d54101822709c6115a22cc20309c627ac113865713be115e469927286ab080c12f8227236227ac22b83550cae2f544ef4457863e0cb43b4852513850d568d889eb0ede27cc1aa8295a2ba0d9c22c42038ede27cc050807700ea01cc02a80510146014c10189eb052a450435a86570e661dbc4f989cb040627ac029805500e601d403b8051052a450432b86b508f110b658c898c852b080c4f589cb0ede27cc11380a1013e0ddc19083b506aa196c103c9ef085a021a101c203040e381c4ef420793961dbc4f9825f1c4e082410383770f9a21d4190915c846f0ca4737420783be028404e8321046d080e4e5825f044e01dc03a807300aa0144029892108ae45041018207039201bc14a851913d61c2492386428a331dbc4f9825f0142028c35a86570c7e1ba439684799e42243a22bc227124207443b789f31396097c050809f06ee0c8421c89eb08ae0ed44f78871015211663bb89ce88731b2421c8eb688af0ca41ac44398e121dd434f84590872377a1acc65b06b226321cdc75906b32c4c6e5435584be028404e887310ea20d44888ef912ce08fa17ec9ef0cb20cbc12f80a1013a1d6449587cd047e0824713425f84be0cbc17e425f84be0bf633589ee84f30d7c627425f80a60154039807500ee014433091410c8e089c050809d05fa24ac3e691e7047e08241aa825f04f10d563a98c2307fa42743228af5064f041c80542fd80a60154039807500ee01443308e6f228109e632380a30eba24ac4888667190227aa12fc76f13e61ad40e9cde913d5064e322900b063105ee8319184829b3b441058bc708f20fca088cfdb0b7d02e60388e47171902ce1e684e080c7018c0a68b6306da1e145cf82e522c2356400280b30221018e0a68b6306da1e145cf822700c60c9469a406396c6237c1b6878508aa018c01582d105b20d1c434839516c60db43c2806310aa43e45a581b70a6202e20a6cb630152237c1b6878508aa018c141802b03a60b4442a82d913760e5487c8b4b036e05343f187c50fb6240445f817b10d214c46dc80b9044e159a0bdc2830c0a1a3c36140b980c62d8c46f828306da1e1422a82d100561f8c42187df104a1f14408885505b2079461a825f017204e403f817b0bf5044669a82d905a2018c0158b6306da1e1446f8455068e21a414187e3108616b442a8b9f05f212fc5af81110a62001c4cf845704bd02ce0318b6311be0a0c1b6878508aa00ac0e982d110aa2e7c16c8f5b072a0ca45a582f91a6a256c13c84bf016504460318b6311be0a0c1b6878508aa00ac168851911f102ce2988b5e80c72e7c16c836d05fa00a465c81d305a221545b188df0f0a11540ab81110bfe018c05987c512b620443fd8193065621a4347835306b205ec057839b0271)) (q (ReplayFast.packedGroup 6 0x1b243ad875909e6191c3298eb70c46264c0f784a707be3fdc08289e517c600620afc0ad0b5a1ebc0af899f022602b44dd803b007a2e3c476892b1ba23454742898e84071dcc4cd415f815a16b401e803b13760c943d78e25125623b45c781138ede26ca056c03b006e028c4d580ad022626dc3248bc511de20e481791931325044e05680a3135632543d5803b006e00f40898bc711de20e4817850f157e264a089c6470c9a23644c940ad932e02b44db87ab134e044c37c89b30c561ddc4cd8c531346143c2d0411398b21e6402f85910ef2268a056c0a31356220437789bf0ee631644cd40a39992464c0568997132600ec01e8321014626dc3388b3d0012017c0898b8f02371ddc4d94113932e26fc31588e916c6080a051c03b006e00f43778651014502b666489972326264c01d8037007a32544db86ef0ca20c84051c6351062319a050c325132d027e8178992813b19841fe8bbb0836120c91e407794c6325453240758d6a29a2039c5631ab9014e02780270fb2012a027c0530146271c0278b5713dd014e05189c7009e0cf44f7405187fa2be2027c04f1396057c02884f300a6013c4e5815f0146271c04e809f00e6270c27c89d313da279400c821700ea273c1cf831d01ea01dc43988710e3a2d8c08980c511ae27cc60385491e8501de4e582790ee627ca03ac053009e272c0af836122ba0b64439887110b60b4417c8f0d13e501ce02980a3138e015608087610536163c2d18019170245b2029c0a3138e276c02984f309f60f0c4e14053809e272c0af80518eb624bc3e8915d04f20d846fd89f2809f01440af804f0142027c49787d107660e44905404f809e057c3ad40518146271c028820713bd01464e1804f02be027403b807500e6015404f805100a6097c4e4915f0c962494495892d11ba23b45ca811b023202b412d425f8146271c19a821b200e19bc4fa425b80e601d4029807700a2015405189c701ea40044e482e51312253407c8b330ffa200410488231cae223c5e383f3001e0ee40f18614840f0cd40e9404f8146271c19a815f013a027c279804f138613ec27c89db13a627944f6801915623ff410b8391166603d487288730e3a044c06284db17be0c2c7528308809f13cc05189c7066a249c027415f8662270c0af831f01462f0c4e341d38cf63b120afc31f0146271c19883251386249c4e540a3814627bc197807300ea014c03b805100aa074c4e480a313de194c0af89f30eb224bc3e882070df20a544f3420780e601d4029807700a201540e989c9014627bc329815f13e61d643cd83910142027449587cd047e082449787d1040e274c12f89c309f2096a12fcc2304f2272a12dc07300ea014c03b805100aa074c4e480a1013a028c4f786530eb224ac3e6823f041224b45ca809f04b5081e039807500a601dc028805503a62724050809d014627bc329875912561f3411f87990b1e1e6c1c88209125a2e5404f8dab1386081c12dc11901ea0c72103c07300ea014c03b805100aa074c4e480a1013a028c4f786530eb224ac3e6823f0f32163c10488ed0736074427984e709d60fbc1fa83f9020e2c94082906713ce09ac0e7415f80e601d4029807700a201540e989c90ee61dbc4e78dc122a5028e0af89db03a6028c4f98c95044e081c4ef80870a36096c36889d70477164431c420780e601d4029807700a201540e989c9014627cc64a89eb0dde194477c890f18fe20d411385ff178a082430e89cb0642479a0afc0a313e6057c5be89ca82bf148405189f30f4e1ce43b3831f03a6014c02a807300ea01dc0289141139232544f5865103be1dbc12f40a38146057c4f5807300ea014c03b805100aa074c4e488811952277a051c0a30672272a051c50f02be27ac10389df0cee01cc03a805300ee014402a81d31392194411d81d1014624543e88931063e09e61bb915c814727ac05080a3196a1cca11dc15f13d6081c4ef867700e601d4029807700a201540e989c90ca20284051823b106a243c42f423b9b960c7c3b4420780e601d4029807700a201540e989c90ca2028405181df0d6a2e0c78e873282bf057c18f832d0475057e10389cb03a6089c13c915d21ca0d7c1b38391139e008662789051e222ddc0e48225249642a4159835d0ef2057c0104279840e272c4398f93106a1c744e580a1013a027c6e5823f03a2082419c8af1061603d40628113047745dc4e1420780e601d4029807700a201540e989c9044e0b94190837722ba21cc41a8207228219348f3420786ee0c848ae887116c61df40e98203980e15246888ebd01e248420e9c20703a627bc10181d100a60154039807500ee01448a08659065e0e6a0e9c1d300a60154039807500ee01441039141040607448a9823b04be195c4f58c9513e62ee464a89f309c609e44e5425f80a601dc02a807500a201cc8a980a10146372c419883511ba243c71d89f3192a27ac0ff86a30e5908ee18f87c9065a270a103c3fd0406081c66a86e90e22041c5b58e58840f0744113820713d6198432d80a1013a190431e82090dd208ec82c8ef88407014c03b805500ea014403981d322a6080c4e5825f13de0bd44f98359061e277a1acc32903be19644638bbf1b950c3e029807700aa01d4028807303a6454c12f89ef0406272c19482f513e60c3c4f5865d1c02189435083e913a6) (q (ReplayFast.packedGroup 6 0x4092298c007009e1bca296c04f000e3942145c007009e0a2a292c007009e444228cc007009e4432288c04f000e3922258c007009e359a249c04f000e3e6a241c04f000e30f223cc04f000e241a22cc04f000e38ba22bc0071ec910b6003804f1f3d10ae027800710a1105e003804f181d063602780070319103e00384b0879f001c4b74031800e013c0184065800e01921dec04f07790f0e0278ee68783001c72543ab800e36e21cdc04f1bb10e2e027800718d50d6e003804f06b50dbe02780071c710da602780071ae10d660278b5e8637001c02783ce861f001c249430b800e1ee217ac0070f790b4600387b6852f001c0278aac852b001c0278cc284f3013c00387e684d7001c02787c684bf001c02787e0810b001c027808484b7013c3e2423f809e1f8a02ec04f00b908f602787de8407013c3dd4193809e1f6a0afc04f13b1046600387b48227013c00387dc815b1c4c3c040a39c8e14548f8409f8cb601f63298a808073113424b40379426196c52a40078072269c01b850113ca001c4d783fd19b627b42c790928073027c4dd803913260cbc03e80ad131d01f60038ac5135d00ee5a38c9c8073001c90a89ae806f027c4dd8007135e267c01b89930076263c27c8331015a1d6c4d3892d172a00e44cb821b066a4004803810707fa3b8c7fc81930b461c448d6403b800e26bc01b8bf1132500de01d809f137600dc32c89ab000e01444d7403b813e26ec01b86470cb626dc01d8227000e26bc4c7803f015a269c25383fd0a12108a03cc7111ff500ee04f832f137500de04f89bb000e26bc01b8333158a263a01bc09f13761d644cf8007135e00ec01b8925125624b45b187cd172a08f40e88079132e3bec01c898f18ce26dc75889bf1f8203844d38b99134500e604f89bb006e00e427c836880f3028c4cd8037007624ac3e6823d047e09ec4968b95124a2d8c00389af072a1e742c780790b223b8c4d34079800e26bc562804f1346027c4cf8007135e01f401b80790072251484e898f022e03444f4859b0ee2230c4df87bb0ac620da051c04f006e00ec49587cd047a074411f827b125a2e544928b63133e027c4dd8007135e01f403c8039128a028c905909d131e045c08c80d1018a3f544df89e907560eb43ce878316ce3f4422a88c88147001c4d7803b006e0e441cf83a10032319c20189b70e22327455c409f800e49fc4d7403d8dd238d2003c03d000e027c05189ab0c9a2d0c4c9409f807a001c04f85eb1b8626aa04fc03b006e0f044778839014626ac089809f232600f2089c03d132e001c14b40a3814600f601e89ba815b00dc01c84fb034a2e5c3ad40a18b460a6a01ec0ad0a2200f40af811313560a6c2c780a082370cec5f2403d815a144401e83c3132500f601e832f023500f605684f3007a080c4d384f5133e36ac5f783e90b1e0fd47e18755132e3eb4002899b0eee34544d94203815a13cc01e88170143001c68a879913661ba437789b7094e19cc796403d935600f401d864b178e23b449584f3015a044c18f815f134e325c4cf8dab17de0fe46c581970141057e18f8101000e2f8c0af81ab0b4a04ac2f3840f09dd057e08080190142482c18d40a18112308c0504113807a00ec67640ad807600f44c780ad1326194c1998113132e046c27984fb09f2269c4cf815f19da26aa0afcce71dd20fa454a842b137e15240fe8d2f1965046e3298007007600dc01e875d12561f34476823f04b62e3c5e38635057a26dc4d989ab0dd21b247154113931e0ccc329803b006e00e401e811b0eba2bcc495892d03be23b45ca81131355046e4c783330ca6263c27c899f09f6269c279803b007a33b43ac89ab124a24ac7748a9516c623b44df8549195e2e3c08d899a815b263c01d803d015a265c1958ced02be26ac27984f9133e19ec716415f865600ec01b8039007a33b456089ab125624b44768b950227096c5c78117136e26cc06986c9199e267a056c03b007a081c4d5833119d901ee36c8d42800f001c4df8203000e26fc1ca8f050225001e0af8997015a26ec01d803d000e267c03d85eb0c9633b4319831f06620cbc476898f132624ac4938c97134d01ee3be815f132e02b44dd8295009e057c4cb89ab000e267c05689bb0efa00ec01b8945007a1eb43d7825f00f61d64492892b165e2d8c3e688ed1a420f045c7874b13661b243ba810b1346264c2a88fd119c608f41b7835f12b60744186845318e901ee0af8997015a26ec3238653132614240fd8335124e455c4aa8e19042e22cc2754007815a1df40af899705a202b44dd803d007633b44d5826b125623b43e6827910ce057c4cb807d00f600dc0038079040e264c329823f047a0f04162874d0be6079c4d98821104e1ddc41d900d1b1a0e541b3835285a326ec14ac31f06620cbc4c78993124e1eba13cc0ad137600ec01e8c7f171609e44d5864b178d09e60af8997015a26ec1358331065e263c4c981fb207909ae05689bb0eb21d6c32384f31c59096e01d803d0c9e2c3a0afc0ad137600ec01e832519da26ac0af89a704be26dc3d489bf04b626cc5c786f911d223b45b1892b180e1d6c3ac879b0a9213cc329839113263bc44c78ff1152a267a12fc0ad137600ec01e864f0dde376c551425b815a26ec19289bf0f5a096c49280630eee266a12dc03d007602b44dd8ced1356) (ReplayFast.packedGroup 6 0x33406a872c88d7076417b428f99b60ff42d4923484a70ca4129426192a229ba0d6c04d06823a6c0d64255847e2132129c65903be2b8211ac37705fe3c540628615079a2fa2118c7fd07e508b6129828f04a9071e2c8858f1bce292a040c46b00ff01dc532832f0eb624bc3e88399030a25a44928b631a42020403f856304b61fec101888b18660ec41b3823f07660af43cd86e90f3a06042c78b8b08b21dfc4968b95125623b446e84b7038e0a6c4ff8179022a08d411884c910de186443484a71dc6297452f86730e1a1d0a0e3c4bf053604544ff407f80ee2994197875b125e1f441cc818512d224945b18d21171611643ce8c3307620d9c51d8867032620ec2c783b30f3601fc4968b9512561e04344874b0e9e0eac14d89ff02f208c411681c70d160982344c96904b61fec02e89030406222c11f872100ee29943ad892d172a24ac4768925167221bc7ba868910d121be2c7874d01621fbc06b800f037e05e411a83f30c6620ca433c07714ca1d6c4928b630ea511ae2d6846b0b1e14445de88339dc6297a235c07714ca0cbc3ad892516c631dc3ce8a3b08d61d4e45e888e88d701dc532875b124a2d8c4b484b106f23524359888e85830de47ca8d488207040429186811a9647a455381ab07f2006206ec68101b901de03b8a5b05821d4c4ff810300be464c50a867914ba43741968d4d14c21dbc23547538e42040c8c9867914ba43746a68a610ede299c4408d0b11a6297a235ca6706ce104635a82cb1c15040e3bb8102858334445314103820628a433c8a5d14c21dcc31d8a6700ee296c8c98a151066297c8d88a6303fe489467e890d0672204a081c7730cf218ec5308a6700ee296c8c98a1514ba040c53182c1222633d2160d193142a19e452e864d2362297a081c67914ba1dcc533834b232628544b492250dda3c1c88f88db1592237456a893d121a2b745858cbb1a5a431c4a3844706fe0b0423581931076224c12e800f086501de2d6919300ee017c433800880ef1d4c208807714ce19e452e81031496464c50a88671452077c19083770eee298431d85ed186a24ec402885b19a6185c65082fe90cf1d4c20880770206292c2d688589067464c50a867916922972208c67914ba1044533888114be1c840818a4b0b5a2bba3c9c6f5052d13de8c980088823040c52584f70ee6104227bd193142a0cb419089ff0f2628a2208c05f10de437402f9193142a0b2c33c8a5d08224724514441182063d8c52541038b5a12dc4338a6710ea27fc27b921123262854419832d10fe28a402f8339112e040c20848978672464c50a867914ba297c3269137111f1ddc53048758cf22974692833f1682297c440867d14c5219e433877300be1d4c03b8d2310df37bc52f4867992a464c3b98d0a90c3320478e8df690bf220452e48518a0a12cc4d085889073143c5aa483381a60c8c1bb8fa31152216c266874f05f119e62c38679106600fc41c883f8f56021c33b851b07d210942ec84b2907320fc41c88330f6219c413a483f906620e43d8867113fe296c5338a4b1b063e4451446798cf228a48a689ff1072299c19e8fd722ea292c6c18a5a8cf319e41a18b2c9073464c59448339a1a20e45338c95106520e668688330ce2358472689ff145220e46888a5a907319c43b187531b06334c52548339b0a021a418c295161a083a21cc65d0871208e23d81929043397466d8b030cce1c3c79f4817a046310a3fec88d05291f9e28b87ab17551f8e4878c7f24f11f860828b888fbf0e7c75447dd836e079a21ac51908691f6e44981928f27146c3c98b4c8fb3023426d46578fb2195c4a947d9943e1934540451990f20a5a221cbcb088611ac10185188faf021442682cc86230c4406147c980d6431414783928f8f03ec093450781d60cdc28387d68f8b19d419a8ec48edb03b487980708e5309e478045b58ce639fa13bc773147508ae2808a728007193c00180398dde40b43cc40038c9e1bbc3e28c57000623d447b87e9171624f448687570f021ca42da80388007193c3b68b2303060a54586826b11320a5c37789c1234e000c49d893d18fe2e2c4888b1b0eb21cac0de822b041d000e3c1878102b209dc223852b0406000c21947c58c9e1db4377889b0f3209e40c18f048edb17cc3778d4d16560a8c3b690c6811f07fc047407b83f60cd403d8b788f8725d437c89788f830a043dec15906b11eee7bc8cb28f73092c3c0408f811e2a223dbc6b30d62064a3dac5ad11e21e623b6ceff12191d7e57d8d2103251d5628f8a048e730bd414a472d85a2064a38ec8e916c634841f6871384f2064a33fca1b11022862027c04f0cfd0d1e0278346801b013c4ad4007800e013c00646cf809e1b3a379c007009e3eba373c007009e22aa146c007009e0a3236fc04f000e3e1234ec04f000e1a7223dc04f000e11ea368c04f000e2aea361c04f000e23ca34fc007009e2b0a347c007009e225a242c04f0909197e02786e687a3013c00383d08c8b013c003920c8c87001c0278bda8c83013c003920e8c7f001c0279228805f013c003802e8037013c003801a8c7b001c0278f4c8c4b001c0278e14803b013c00e461d800e013c7094605809e001c9024149800e013c0a445fb809e42ba008c0070021179e0278dbc8093013c02442c3800e013c16145a1800e013c6e24567800e)))) (q (q (ReplayFast.packedGroup 6 0x41c2221c64b1d1a3dec094438fa116286a0ebc0f30f320b941c7800900be3cc403b87771caa301c49f88d10f321e741cc9189014a3c0c3e184f703ae01640d1814483af0cf43fb880d180e24fc468893510a624ec42d879d073246241bb847f00160b6c09b82f905ee14f406c81d7088513de5b786ff14fd11fe603893510a61e741cc918906ee0cf414a880d081e14ec0ea8fa705ba04da1c7c0f30efa2afa131c1f91cfd096628b838f126636147f4883e81e734440798259026a1ddc02f40f384c63f5c23f80f304962acc49d880505ca3444844888122d111fe0798a7504b22aa46888a8084b33f5c13140f384c6145c1c7826308fe096409a805f0eee03cc28b8a9489c70e64782424786ee24ec603878307b2155c3db40f384b2091c09a805f0ef219e428b82e50a9215f47238c070f361e64138893b127a25041cc83970b1e165c41a8c7f122223dc3e883d9052e20f427180f315ca3bf473e44e389c6287427386a50be6469c1f78f270c6d138e1bb8321114e0b2c44291a5076a1aec6d581930342281a23fc26304b2145c5408a1b059611fc02f84e30a921ddc603824714fe24f435289111fce1cbc3238ec309220fa47f4842489c73af4131447f8152471a222cd1114a90f661f68e4504f1098e052877d04c617fc68888b684c70294527852104c508961648f5c825700642d1816881fb06ac07e812a814b12dc0528521044a098e44a8bd9010d08960528d11044a017c131813523420292131c0a5096e1df42908263044a017c23f8fb318c5098e5aa8262844b029468880a50a422f6493f877d096e0294100877900ee15442d68c63180e24ec42d822501e6282453c8a1f03be30da112cc07127a244433f82cb15523eec53a914307320e5c32891a51c8a09e439886bb1e0108062908b551a22098a090c02d0052134206bcc3f09950296090877d014a0f6403b859118ee017c1008339088a089417285910ab61e748c483ed09c623342df8b59074e0a547e887f901ad138e2ad846196c61ddc3dc444589c619c45d184f305ca156c2c88c7700be1e748c483ed072211141af8fd1127e035c46887f516b209e2222d0430041035e255893b126a24fc454885311a2133429d8c85129202bc06b4201814a156c1ec80770b2231dc255844508c217fc27b8c07127624d43cc88a910a646241f685390a7611d414a825f110620440ea820109a113de2c88c7700be1e643bb8c1088c3111405283d900ee1644090855b08c225745168a2f09ee34846ba8afb040616446688703067913de49f88d1190a45e44fc4461888a02942ad83d900ee164463b805f0956048456987770cfa3a844944445814a0f6403b859116e2397409043d9824212dc078877909c613dc02f422589e63262090c4b702420ce45ab877d04c504863be8461024224ec45480a5096e03c403b8ab7095616441128bb71c4108963be83d88243464c090822487b31ec46e44225814a156c3be84b7010e301c6314201877611141ec41d5815e052c09b41398272203414b41458cd61702052c145014a12dc043877d0f6234320a2c0a50efa058405281218efa1182052c4b7014a49fc07840a58a1e19f43be8abf142e2cb419c8a2b067e2b2c5008fe90ec612dc03b8b310956038449d88a910b6134461b83cd03a2077c79c8bd114d1011677b86f2802f027429091c10d0632545be8017014a283a00bc521013a2df48e086830cee1e9c3b380170ee232540a28a79150228cc3b9805f008a25fc3508120828b32543b7852116fa470434181450ee643020a2c52116fa470433b8c95028a1bb43438e63145a0e540ea41458a4247043418c95014b1dcc392409d813a05148d880a5141a34940a240a594e60274052814509c628dc52c822500ee4844100924e828b027468880a501e229cc100921114b201dc25581450b0e2b4c8a68a0c8b0f051417280a501e229cc1008a850e6e413a22ec77715150516287809d0cfa2e8c51b409d814a143c04e8a7308ba03c490e409d8a1e2f6493f80a504c628dc04e8a7d20ea2a3c9118a2314b2161c03b84ab0b5a26145428de50c92237447391e3028a22e41e984bf0c8519262f588e9121a1cec7b687990b3209e467e82cb113645ca19ec3ed23120a5a18cc649034d029605283191a2229ca18cc319150a14142d680a5157e19f46498ba3067a1c3439bc777230d1c3628285ad014a2afc33e8ba319260cf43bc82008633029418c86650d6f3f5c01f86b68db310b40c946b78a0a2bfc39b8b608cd72d44335468b88ae1852335c2792091029605285051f66029418c803f0b9b23f466d8c890cd61732324c25f103902967eb8a23013a29f454280a500ee3794324868b169d19265428bbd151e0b2c3248de518fe243c90e8e4507da33f439882790d6e3c02345c51b1bca12261f790a6814b029424487b123151226244877920d9122683c80a5813a37947eb8775014a0ce48c7433da0da1eac8274319867e147c6d48aa50202362c0cbc4890632065c0444225844a296204ec6770a1e38b404e8677165a0cf40434587a4ea03c204ec677165a2cf453985870672283451b928514b202741e6868b242208047a9468b8cee37fc00f409da50a143c33b8b3d14e602748be80f120c608043cc42258ef244fc02f41c983920892344c6d922a9186641e8296897f) (q (ReplayFast.packedGroup 6 0x1a842cf86e30daa299c0018a608b3f14f452542638a7a0fa452f807714ca098c50a832f0c4e145403b8a6503a207f45148ee91cfa3c3c53380c5124a0ddc4c542638cf6098a072c5b114be292c28a84a70b9e297433983e9084a03941a98a15152a0134723857d0db639fa072c67307d23adc53084a70a2a106c1f7822301ca299c0a8807714ca167c3ac45cf8446292c0728a6702a201dc53285b114be16b44b4864b0bd61d644928b630b6e173c3c18b670d821afc1ac8f3b0eee43722e7c5ad00ee088c52580e514ce29942d88a5f0c9617ac2db8367251516de03b8a6502a21d644928b6311ba17fc4b48a610f7238ec61a8f670f8116c6525822319b5166e06f808d06910c0618087d889cb3f8441843e38e82173c3a14223983a0f8c2c787990f3a43743bb8a610df2297c11184e50639147639d85108983060c223c2a70a210f8625386730e7d0e2e3cd82a307150e4e04c865903be31821c5c6950d2e17e422384730fb610ca1a9c07714ca194c32c8a5f07962972189c6bf04050a961438a5e836b0f843ec415182a206d403b8a65066219fc4ff415180ee29940a8832f142907a627a81e78ab640ca0a8c1b502a229740fd807714ca296c0f38a4b09ea1df490890bb06be0cc44ff85b123a505460da831f00ee29940a886470c96297c80383132001054652d807703ce292c53284f50eae24945b18c450d6a298c35f86c114b601dc0f38a4b14ca13d43ab892516c6394c530892d11a224ac4768b2f11ba1df490881b5063e25a43c2835f03d2180c9178a5f22c61cec23f866b0da205442e241e98996134c06290d10981079e0da807714ca06b419889fe837717ac39d86d0835b14740d69020836b28a403b832514c905f68c191968293296c03b8a6509f62fe44ff412786c20b641a5807714ca0c9486e8c5918ee2e1c09c83b1075e30cc23d829f0fea097c4628127124a2e7c42a859b05f20e2c75181a3034a2102093c07714ca0d2c86e8c5906c20c9463b8b8702720ec4093875a82730d8416c887310e2216c42a82f906a63a8c152817d015e052c09c412780ee29941a590dd170e31641b083251866049c0a48871075e0a7c379414986c20b645cf885505f20d4c751810d054a0522093c5b7024d06ae42382cc824f31dc51d40ab80ee299432c864b142a48bc52f407f80ee29944ff8c71124a2d8c59781d100fe0ddc55989dd0d4219cc055407f8bfe19e403b8a6513fe31c44928b631a4224ac47687e9066225a4093828106ce064c11f8a3b104e07a40f387dd03761ddc040807f14c210b43cc84730d35049e2ff872103a201dc53289691a921a841418e01032608fc0068a5f1112209c2f981e903ce194c00781b51da218cc37d83f281ff14343be807714ca12dc3ac8647009a2fc452f864f0c96298c52e84a71a9612841fc83930a1a169407f81ab0bc2049c0b6858a8cff01dc532831f065e249c50a467980ee299433c893b171631c43ad89ff063e0cbc1928a151452249c5fc46798ac620dc3a98a3a84830d9c03b8a6512d2196c165832f16ce1d640338925125624bc25b8b6312221f4476c824105520d6232bca59182a295a137c26f06b90f2e330827484df46dc1374313862627d20cac66107fa041c08283df237e0f2a0c3c195030d19262f58bc721ce20c2020c5550081190e2bf8cce8c8320340ea4637863e3b148814041917624ec02045c18b8215542a88965040517064b48a4b092f158c1014177875e05dc1da42878a121702033c32f1a56196c4c682cb125624bc48887cd0fa2009c12082a9050e0ebc6c4877f04063194640889d00cd0a1e19782cb131a24bc3e882a90cb624ac48882410f9a009c69582871d8e3c8c1018637113a11b424b4637865e0b2c4c6892f0fa20aa4143879885530dec86542878cb60cbc4c6892b1222090416587cd004e0e6414342418d76489a013c02700560902143c2a9065e26344928b630dea09e414381928b830ff4333923e8b7749042a145b18c8e40ca270ca6b09f62fe4502444d89c2113454144e1844e0b947bc84e1173e249483744e1844e3de42708a7505ca437c2e083211cde24945cf88dd03be15244ba83770d820bdc78a82ff05b60b7430a80c502ae18f41e684df14a111362268587192a29ac542854d00ee16c442d893b15661dd412545b194ea113464a8a850b0e4104528837703be0c842a48ebf05fd13862268a7503be0c8411382e509c23c6449d85bb173e24943c1906f0b6116ee0ef83211e2a274469985b19506325454244e186ee0d8454287731481113653a8321044e0b94540865709c21134541875913e224945428b9f0ee6437a226ca81044e195c2c38a6b0b6211343918798889b16ec22682cb03be0c8411389750c6e05641b9805d110e1904439890f076633f41548399061d19060ef8321100a216c6808df70992190231bd0b31e3221ca270ca8114ea089c32b84e110ba2b244888f07190229fc35a876f1509138654082cb14ea089c32b81df06420b942a4897521be18dc3998861121e0f34228880517163c643098a9d02b20dcc3a685f10bde02f4541823d05f60bd452880c5018e1d5427046378d6a17063b98a848b0f03cc00b457d8ce60fa428a84a70a7a10940fc803e8a7b14547238a94872747a400c40e781ce0e4a27bc4290a9e14e223fc92d11a2) (ReplayFast.packedGroup 6 0x1de21884290e59014e0ef89d104a60bdc0aa865e808b01140938a60808b0544514827714ce090403b8a65008a296c4b48687030a014c2a48e6d14ba18ec0a491651429014e022807714ca0544514827714ce09041bb832516ce0d4c029418586ee0c9460a875b1a9215842af8b8b0d6611641018aa1072e088a093c1272515050610781bd001e3092091c2270ca60d248878b1a811704046d484f10802022c6c5831d19f6048c18881410f1505460228a5b02a227fc0d2807714ca0cc427d8969154206141cb827714ce1d6c492892d125e2e2c5b188d10fa22e9c160827907020e1e67b85c3032506160228a5b154205444ff81270f3a1e6c5c38387030a299a1c3c04514b6069403b8a65066213ec4b4875b12e6257c496892f06f223443e883b3053e0e0624983639896349a0c2c04514b6069403b8a65066213ec172877d0eb624b449788d10fa20ecc1d8847b04fa21ac44d838100b2056439385c482a3049c51d807714ca0cdc0a88a15065e0d8c8bf827714ce061475d80eb06a60fac1af8db709bd061603b8a6504ee299c19b812714760d8c8bf84410bfe054450a832f008a296c4b48a4b242213d45558e2508fe2494496892f24162d8c46887d1072234845ac81850f3a1a7c2499125001909de093827686c7049c51d877302a2285403b8a6514ba1d1c4928b6311ba196419b81271476299c7b9888e838f0e1c85d412780ee2994093832f066228544ff8151808a2fe2093c15114ce01dc532804514b6049c51481c709ea13ec52589ff06af40842c180131d75071e228807714ca011452d812714520544533839512d2071c525875b124a24b4497847f165e215446887d118b231dc298859f13fe0cdc22581a3083e110413983af06c6064c2168dcc84e70e541e783ad101a080c1398356883f0cdc0099217083d112e1d883b30b8a0d7c1b1836508f60c240c980c50896134a2cfc6e9072a011452d8969034a31041d985c506c60d9415e829f09220c3c53186d70ce61d0a298c07714ca011452d81c70eb631dc62c892f0fa224b4468845108fe2494525839512d2297429881a518820ecc2e2836306ca0a7c23d830f0326211c1ea8c4b059a196460f453194ba31dc2c78395024e28a40a88a6713fe04046118531066e170452f822112962da4021453198460824080807714ca400452f8bc119d9071e228815114ce01dc532804514b612dc3ad847f18ee14c452e81c7008a01dc5328a5b18ee163c62c892f0fa20e544b481a518820ecc1b1836508f6064c7f98dae8a63049c51485851cd911461ca879d00ee29940228a5b09d20d941b18549072a25a42c785950b2616bc2d9875b124a24bc46e87d118b20ecc14f847b052e064c1cd845508a2292c7368a5d1ec236ba274c39512ee31da0a8c39500ee29940228a5b02a210e61b389730f390ace2818e7c802b1d2c3038014854b03ac830426385ba0bd2120c77d00ee29940228a5b14964844436422382a6164c14b4153924a2d8c0898798824b18c431a85f507e503fe1be86bd196d03d6378853081cb12546dd40ab83ea3a22033c3052415014e0a48a14808b03fc52f8509015601dc5328053008a28a41928759125623b411186ef1b4a01dc532822300a603945ce829b13fe13e43a68b23015601dc53280e5008a28a41928759125a2e5425b80f5020227fc2e98f351f01011603b8a6501ca049450a832f00a626344928b63096e16b40228a670482019c51d8cbb111d01160928a150ee628ec03b8a65065e014c4c6892f0fa20b2c2d690dd008a30cc1d9412581fe297c092859f00a504963b980ff14be014c533820710bd03fe1118ee28157014c111807714ca193c41940a7975a21a414a82e105e901fe1c4891a80a7298c2db815100ee16b453280ab14c2014c3ac892b11da0a1c52f85f3177a3c1468a873b07321442029ca63054a191c03b8a650ca6285407f805314ba16dc03b8a6301ca088c532829b13fe31c427c8925014e01fc5cf807b186e28a207fc07701ca088c532893b171631c40a940ab80a629742db815100ee298c53280e50102297c055893b171631c43ac89ff0ca603fc50a40ab94c6014c52e86c90d0e16dc0a8807701ca12dc53289691a4202ac0858a2906ee301c5598563001a0a0c08189ff0ba613e443b40ab942a01dc53285b702a2298c0298a5d0102297c32987590eee029e49787d10b6e03946908151096e28ec86e836704c5020636487091b5a10e41598777014e3802029ca63054a17ac03b8a650c9604944ff85b70156039433c8a6302a21d6c4928b631a4224b45ca892b11da25a457d875f0e762ef4258827901021e740298178824b088c14d40ab815628a42db815100ee298c072822314ca13cc27c89ff18460404143820909de049452f40ab80ee03941118a65015613e40a9c29b13fd02ae2db83770bfe298c0a8807714ca03944b4875b182a352449285650ac61b040a988dd173e064c05589571e8a0eac13682dd0c7a13a400a45b794ce16dc3b990dc8b9f129c28481688b6f16dc52f85c19e0a37322dbc28714c516c608384f084c70ec43c183af0f0a3a342e083ce81cb16c452f85ad00ee29940728a630c9e098c52e85eb0bf2173c2db8a668bf3297452f8a6311021dbc53345cf8ee6167e86e8b2284c716c452f807714ca03945318a4b04c6))) (q (ReplayFast.packedGroup 6 0x1cc2386c509183a1c266ce8018856f308c15b920a8de3307414d414d8c9a0532102c561040902f63a680bc8b13187c37840038d4a000a294c5290b1116ae294877a8b1714a42d545758a52162a21fc529087d10f6294843c808b15d402245778aee01122d4c5a9008916762ce80448ae715cc022456f8ade01122b6c56d0089169e2d38044886f10dc02246fb8ee2011237ac7790089012639082a4803b052400e4027804e01220a6c00f02991a764b1869c8de3477c777428f851e3652371c06d0ec91ae619286b88dab13e48ad46d397ce049a35ed03907b51ade8e883da8173145405c46978cea47ca27bc4ab09ed04a63258128897f00a425f407b8ce601ea342c337184d037619b80dc87a300b41e8463d805a18f22fdc02b0bf5004601680108d07416c1ed43ff983a0ffa1a3c02b068d0fc628183f08cff1c3c4bd411b823635a233ec509252d19e6387922a8cef145468c43418da60f6a0e9c34103a5160e2c18e6a8ce31b54749466da4721002332d2210759195e8ed83808c7747d4093463198720cfa30fd1cf07b518667d884108c0f2b7c1ed4603934a0ce22fcc917088117d654b83ac8ba72a641c041898312400a07ecd59089502fe026852301fa086c02680be845b0134337822c8a8f151c02242d7864a0b5a05fc66f1fea08b445080be85af0cc44fc8bf91ab108b610d8b01045a0b5c67f45cd8d0219ec63145c3946e0c941ed45c1867e345420840fb8c9e18c204ec0fb01390abe3ac875b0c962a6c6f14123855e0c7200bc017024516de00b8e868b37005c2cd45b3802e195a2cfc0171add161e00b87b4809f005c0274091802e02422bcc017214114c600b909c8a4f005c6fc4521802e388a28fc0172405146e00b906a8a2f005c4d6450f802e472a285c0171005141600b90e2896b005c82e4269802e09a2259c01720a511f600b84b488cf005c4784349802e0d22228c0170f59112e00b8a20888b005c5384441802e260220cc0170f65104600b8a888803005c54643fb802e1eba1edc01715210eb600b8a568703005c51a4343802e282a19fc01715050ce600b8a7a8623005c34242a5802e2a4a12cc01714e209642c882778eea011212ccc7704831ddc0934233946e153451542238eb631341928a2c840b0dec0d18caa8403005c5fc8e2283ff3de483741b1802e2a445248a7d1b7e288a0aac3311ce5017e02f9020825b092c13b40f3802e2a445448a7b21c611f2078ccd923da24943f48695143a29dc4e88a3081d7005c5488a8915ae29ea06dc9a50c961382054c01720fe2a22052c3cd0409027606d80c280eb09ac484406989f2132c26680d10c79017e7e18463054a1f2c80f83851d4900865128a49182a049a00fc5850c3d005e03480eb1a46005c00f8339126603c4594805e803f005c33b8d23068647148b78f4103f603c43c8805e802f348c03a8021002e011405480a524a6027200bcd23002e007c3b88858815314a441c80a90a362e8c33e8d2300ea00848f040a9867203cc03a8a5313fa293c509805f192a07fc52a86a319fa23ac05440f381d603cc69180f106721dbc02fc0170042017c04e9211014a0d9c41b89410fa22d5c596867d216903ce00b83390ede49ea075c021002e06c203ac075067201a600b919300d101d6654802100be005c03a80eb1baa3162075c017192a143c64c4075802e29a4010805f072a01d48c98a17065a348c8948a2b06c2077c5d482cb14de3254332809d16c202945264075802e28048a6801700d2005c50088d3002e008402f8075192a4a1c6f78a6a80eb01d400b8a01013a02946758a4c80eb005c500809d014a293419f88d501d6191c00b8a010cfa37c49438075044503ae46a851f002e008409680eb207a241475284188153008402f83951da501a60108c2a802f005c05280f3015205545138b110a42005c052877d00d219b445b40a9802e0294079802100be284c1008a27015221c46bb8444840303cc00b877d040103ce6888fd701e6096428b802100be08cc4a18769072a1e6c878879d0dd2163c62a8ae5176a0fd489e84b31c8e15e40f8826716b6491a119c33901e7096400b802100be40ec86180f312860c7c3928a0f145a0e5420840f3802e1df40798c6283af186412e4087949a4464668402388ce2dd2010c77900421dcc04e4021810e008401182410efa0c4411981610f6235b43bb850503ad0c46120877d0042008c02280870eee45e42828abf062216440ebc0450efa15343cc81d710b230421a9cb631a3d0c4666c824b14d229b45358a170c9a0f6a120c77d0042021c293877d0042021c33883e912663fa470d84a310a1008e120802284ef347c3c1837714550906332808711aa1ada111ca2b14d234cc50b4023810e1df45778021810e145c010802307f609047b18a791f6628641658223010e28b4559893d12221ddc53b81ff0b9a431c7f48ec284830f2c0434023810e096404380f30042145c5168a750fce2e8c8a18a790c8e3f5c50c822318ca1f8c3bb8a768043021c7eb8d11010e49fc07985ff0a2e1df463189e5014627b41c18023073e0082111c7770495055693f8586810f1ddc8c98773013a02943bc81550a16088c043927f116d088e05287ab1f962eac0798a2682ab0274052924d014a49fc6be41519c8a0cf20a4c02900560bfa093c05f148d) (q (ReplayFast.packedGroup 6 0x1ac4359850f000a051c24f84690b5a1104350857d075a04fc0b187990f360e64234882d0a21058e2a48579075a19cc234809702c612ac42282ab00f606cc3a1848b0846106c01f83e7056b0cdc8bf42ab87b631641c08c0705ba0b6c3cc879b127a16641cb88f703ae013c218869a851302545f181010b9d04fe49d813e828f00140a385c90b96163c3508c1d0b4a0a2423882cf0e8a1ba409d42898822143c1aa876483332e6c2b3416380de01ac2ba413b82761e8a0a3c005028e143c310829b0f52173a0a3c0050d42051c0b182870f521c7c1f04163800a1424049829b0f52129c0b441478b0e0eb42a4800508221a841ed861b0ade051c00c835505320cfc2db85790a16058c080834303320ad4155828909ce0fbc33984630bb21d02144c5d70baa0a220ccc441033214de1f78d4688c70a641d684410d4219cc0cc82b523b1066662c85f30d621acc0cc8b8f0f3206a635985970b32021413c88430f6e3c9c1bd8d2101a2068449e893f0fca23dc29b869a833312ac474871d0b2e49920b1c31d05720ab427585d70baa1d120a3c0050d42161c30d856f07b615242088093020e058c0a3857508c60cfc1ed84110b6e15e4285831d062e08240cc8785127631fc5e08b8e8333141419a81c90c4d051e0b88441028d058e08381710b0e00141ed8411088218a40a3c1470352058c3db819907221e2a314c65d0c3615bc34485748c3701bc03585750c36188628489e48c370d542db85c58dea15e22c3c587000915be2b7857300e1161e2bd80050afa143a2c2c0af09a10f261e48eb889230f3466043038dc6004a17ec59b17fd07e6642844483e714e446585be80cf0cdc8ab8684800b1d8c0f9800507021a8419c806703fa0bf2033c44500ce1b6c047858707b5019e3b1806708220c0c1d681f30d420ce42c281f9092219745f0862107f6465c20984052479124619c86a10cba18841e685c508ce1bec255849109951716222855b0a961bec1ed458580a21482002c1f30ec6001409384450c52365c19c44919a6e2294346861a800b07e4002435d84361b320fcc763067207cc0fc8391136907e676b833883e70cfc20884450ee21a9c09341cb9c0219740f981cb17f601c409e835c83af0a8c0eb4173824e119c3cf40e38dea049a033c7630672104435080670686038c225817309221cbc0fc86ad0b0a1eb20fcc44508821aa41ca83970732049c3b981f907b61a9435985c5119a2d8c3c2849306f61b622e2c1a50cd61712354c32d088a069422086a9024e1dcc0fc83db0d66331c1bd879103251aa6196844510fe1aa41ed472f82e61d8c19c84110eea049c1ca8f050e5d1dd6222877307b61d7e2a686f48e5f0f2c19f449181c611142088009024e124419f86a79a2a18a62c886f489231d8c19c83cb02e507e6358877307b505ce033834301c60eb40b98381001211146c1875f07b505ce0b986db0d4d05ce3b1833900ce14841d680e3088a0d0c0d2874f0d4207e40fe81730cba18841e6862907b60fec2ad9197099612445d846298e9e111423387750b6b1cbc265417388220cfc0b98f0487d7156c2498c8482e70cfc3b1833900ce14841d684450e9e104422086a1072a049c3b983db02e60f34339862083f31d8c19c80670a4211143a784110d423804339833f075a11043508629079a05cc1ed81c782763c120b9c6b30d62156c0fc40e380ce0d0c3a787630672111420884410d42071c36d86b30d6219d407183ad0a42360c2ad838102e607ec19f8629079a07e62658b2f1152233449d8b59027f12c478240e38ec60ce40e386db0d42042c3b18339038e1b6c3d8867508221a841c082db05ba16d40f781f901c601c41f5862081c711040a387b705a20edc071813f04851ec609382d90f8a0e020e3c3db038e0e0416c875e838f1d8c1ed83390d4205cc0fd85b7038e15e2033c067075a0c0e3b183390d42333c36d841907b61dcc74a83030965019e3b1833900ce13cc02885b71d551dd62a586fa80cf019c35346a988ce1e72353c3db0ee60c6e3ba812682770e543af40678e9e1d8c222841108821b6c35986b10ab61a9c1a5806705b60b74603893b127e22a4468855d154204ec5ac83970635019e19c841107020144033833e8d4f0ce42bc86e91c6a16da2dec6a90d4e064a24cc4990b791ebe7d4920a8f5b0f6c66786da8f5716dc66846ad89e62a54290419f8b1e17020adcbf90642112a09dc2e508823c143cd8aa1170e1e743c887ab067e1c040cf8591032620341cd86ad01aa0dd409d815b10e11eae3cd870115422e1c14b47a78dfe2db23aac29710f217b45688c25001e0efc5928b8f0c9a20c236cc6d90f311ab61c084410f362e1c3c886e90e02067c0c987550d591e46550878b885a1e6a3bfcac50a41169e2d485a700311df6255854b122632123bdc34317e2112a3bccbf106851dd62338c768ec717fc28787630df50f961f280128ee30e5420887699e0a0cfa3b3c40f04791d9668a833e833f068c0cf87128ec717fc28787538ea61d7e3b981268eab0e04190856908951d4e62984448e6f032431e47318822100435183388e5f2f5c64246db88221a94200464384963d1a2bec57d174a190a2bec57d0a7a1b6c2da472d86f2080a393c4ab1e923f420cbc101154a065c6d446eb8cce1baa392c46d25121442227c72b089e) (ReplayFast.packedGroup 6 0x165c2cc891911da0b6c58d8bbd106101b618f8661240e35648818d73083e01b468243bf86460c841a1805508950ece1f68e45224a20c21c4c22d00aa3562193c59d09cd0c6e18d83270e2a3072193c31b064e2e4218dc3fd1d5a0c6a1aec34901810aae15282ab0b3d0b0e3b782c286af0ecc7b783b0865308b40f88d5886230c8c190834303e2112a0c8c1bf041d014e54e8925173e237413c805310622fd40c88fe08587004c3b982bb061108661fe821885770b0c15d8a79149e426451f8a2d05b20d8409a8f811646280c5f88a7485770aec3328657054a167c32a8bf1148a28248479082857749dc194835706220ca41ab85ad0d46449487d8d4d064a0e6415d43578dd2423437683fd2182086610c831b983a3b8a161c2c30a120c6c32382a50b3e49041fe82150a850c6e2d6927706520d5c521909518ee0c6c87843578d461bb48928c591a9a0e441cc920b05760cc44fd4329948a31648468a4518ee0c6e2c78ee2862331645214309811e15e2161ce1d18b228fa15dcf2912a22d441ea872881bf3d1406f42ab87fa142410a866f0b750a4632a8bdd23f606e406f42658586197c395426389560f54776407580ea1c1a11dc663203a26d415d835c81db154c8a340df98ae35343768c79030603b2009c0df0522004a035c2db04c5004e11d801300d6037c3b78773012642341328135147a334437d4265946628bc6f78a2484770f2c06f419186ea197a06fc77300d6037c18d416596a61bea06fc01300d61dcc37d80df21921e6437480e90ede0b5208fc3ef0c9103a65818cdb07fa2b140838c5f1832162c082803f1361037e16b858f0b22336c8948a69147a28ac0618a6b0c9617ac3ac892510aa21a429a8ea2814337a4517406b80d6235c2bd80a1055603a420540a18f5215ec28a816480d701ac080857b0a02136455283c513ca028400c88d701be087408f839f032101ae77488d70a02279470780130af613643b989ed07ba0064132858f03223bf4082806b04763422132d1af09cd08ee1fe82151d92317a0c8cb03032213aa116c331210d07c619d822c839f28b451891490cae26e20c8c58f1a1105962538f130bd2059426d40ed83ae2b72061c3951479028e0dc85fa803f2494496892f10aa2e543e88001075e0ec43ce879b170e30cc14f8511034a068c13989fa8027004c00f407f872a291200fc76f1d76007c46b807f0aee160428184dd07ba0c340f8810515ea13ac06183f90322162a03fcc2f003f03b42c18071039e007c03f857709ae246c01f80a3104205f63b9825a8147140c05183111d21028e28183fd02fa19bc117407f839e007c076858300e2140c051807f0ee617f418086fb079a07c411d882104b70b54765423b8e3608ec1fe8c5e847708ec12d41cf81da160c03885030af60c040f889e513da006410e8265039d007e00f829108310c0e3a7853e85ab164484842a188b610fa051c76f014610040dac4110ee6316c0934173836a01c2051c1730146205a0b9c2a1011e1dcc0b942cf8b221bea009c58300250a863b9846710424242148c6d7199d01fe2c1807e84c30cc45a98a0080ff01fc18f80131d760c2418380ed00e207dc881407f80fe112c1968357068501fe18f807f0b020984076858300e1098618483e509bd096e536826114d109161228287067d093e050850b13c509163d486f9094e1dcc093879f0b1e14244f28da902d108c612d88be845f3cbc27341c7800a104419f85b71a2a17cc8268b250e761a4c8d3859505420efc11841bd8d321a5437f843283531a04127418b8aa2062a0cfc40f0ed60bd20c4c6f70f2505f628185fd1f860ff466d803f083a117c24082d482c70afc62b41478ca2193c225413f8ada470a085c2e5065203f2049c67b04e90016002809307f2168c6a3409381261b6c1ed814702150306060813e828f10441fe81c7067d042e049873124ba024c38b80930db60f6c3b98127072a042a09fd14f062d04ee0fd833512a9042e04984110e6238d43b440958cf633942768d0f0209024e00280950afa0eb4208814702c60cfc04a86a1000a024c0cf85b702161712041c0830be611dc2398b25171e1a6c79381bd06ce0e54107832d045e0eba085c29b0686042c28489e50e11042e1ed855118b21ac435985f308820a6468a85990b2e06a409f871d04f22e3c45487b707de034427384f31f99025e08584a70ce605f2049c7a90df6104419f85f30f2a1dcc2db813b0afa0eb4255812706be0a6c1a1809701261794252801307020b6426a40938f5217748018189012649a40838d910e8a091486740978536279480185e2812b051c00286a10a1e1ea43ca82cf012e02542468290812b127c04a87a90bca177c2919002859f058c35080050a1e1ea40a38795059e1c7c148c4a70e8a1cfc148868103650b3e002850f0d42051c04987a90f2a129c80783030e8a0ae416743038f52129c80780930f2a0ab4167c509063a17a4080900285571ea43ca850111ae13640b582ab0172129c204919e8557235c0b585010f5213b41fb83031df9058e143800481470e240514147800a1a840a381630f5219fc00281630f52051c14485b702c604ee2c7813a82c700140a3849f0d42143c16782ab0b8e058a167c0970e1e197480e87430f9206ca155c147000a0a242eb816388220cfc2f985b707b6))))) (q (q (q (ReplayFast.packedGroup 6 0x404028808709ea285c72a8a6b00ee194c495879911da163c8de8b2480db1dcc37d807f01161b5c00b801304fe0ea42a583e10eb601b416a43e18956249459784cb0922096a1d4c0170ee628f437d808b04b600f462c427f949a314c51c41518a9616445a9815107da203413f88cd124a16fc1d4875a84ff12ac597827e8487294c27a8a6c8117022c0fcc3e10df507ce22283ad0a9612ac0d2877d03f216d40f980c5119a0f34213886523ba199c1fe899918ba04bc12143e1802e1d4a19ec381088a0e541f0800886771abc614861284d324b45ca8925173e2cbc145424591ba0fdc38c8b2f0bda3d141224261883e0adc2d34245875621a416e863d099e0bc481a41dd925623b40c98889029a0eaa0bec5ed0d5e0772045c2450df6022c00b801302fa29a4527833d14ed05f612286fb011601fc00b8013067609845368269031a38940be8a7e84c3091400b801300fe022c37d833b04c20cf627a8e250a9612ac3cc879d07da31dc37f83a9067a16fc40688cf119a22a413fc865099a07544cc4261848a005c009807f01160cec13f801704c10cee3a38a4d1afa284c0aa89fd06761062122c6fb002e022c3cc892510ca2cbc00983ed18ee10245348a4f14ee152c27a84ab0dfe0914266440992461bec00b83ed011601fc39080130812294c53684ab0a96063420b4409a3121e64492886500fe1c8414686ff1136102c27b8409125a23442a584f50931102600b84090f39102e00b8d1500fe1c840098a4d14a21dfc16181a51b8d0b0e8c4828d11361e6437f892d11a23a5a0eec1dd0c2505f618f84188117005c37d808b02f909fe5348a6b189a1d1c0b2408b8df6164400b801314da022c161426198e21d1c2058a00811716442cc858f0dd21e5c2168a69149a09fc3bf875701160cbc130840b97e2285a13fca690cb23e0c50b408b924a2cbc131892f0fa2237425585ed12da09fc2058a3d0326022c2a98ca71401107e6118101041244c427843f798760fda20ec3bd010a1d5441e8879105e3c9c74181408833086c375440b8d5e3dec30944098ee6030a1f2cac506850f8659d8778878b39ec2ae42cf8ab212547bf42c398b21dcc51e42b18eee28fa144c02d005200ac616895c848b2664320833c80ff1dbc03f41658402285a03fc07f0ee6005c8408165059e315a0b2c773048901fe3b9801714de01fc0b24245a12a059211dcbf11405037e32a88dd173e1ae4597912515423df47a2829706b60f042ae404b9256244449287e901bd005e3b78017082209140254223964e00ba0b3c2d906c2385c60d4097a17a290451784790f360a7c89540178ede005a034c2dd0c7a448430a401780961ea403486d70df6026c3b98167012e12ac11d80170c8e129c1f0874924d20ac400c8c1d0511005e00b875907ca41ba00bc92b11da31645218a41144a43fc7828b1b064a0e4410483c5063a040400b4097809601a436b87a9012d059e034809b0ee6004c1ee4077865e3602034c7730df60b0c025801300d20f740b38f79036a01dc27c81970c9607fe0818a02832f040c5024077864a12ac66c8223124a2cbc6b18b5d148628fc03b8a4082cf12ac66c816709e613e40cb81ff124a10245188d63148507fe0ff83e50eb1102637c892b11da2c9462c83ef154a27ea0cbca2f0c622904897875882cf12ac66c875704da249446e880702ce065c51882d91485065e3ab8925165e237437c8f0521f6102c84c416794fe18c420440698ee61bec161804b0f52004c1ee80691ef20cd408d84a70a1227940b3812b0bd23ff43c7900e80d301a427984f9032e35fc5024197a4160cdc0cb4069895633643ab826d124a24bc46e8b2f0fa2201c84883ed0b1e165c14d841914ee42545218a7f140e18645d7844305be0b845de80690aa6454a20cc4190df214dc58f4419940a0cc4204c757124a23744038a75217a09fc52040778df2192c255875d124a24ac46e8b2f0fd221a47a288ed0e320f9c20482dd163601dc41d8f2715a1102e1f68409081610b487a440b851a10261f3826307ef1c640c943e78956154c8b342238eb6088c31843dda23243f2161c287009509fe255875d07da249459782630eba248c5d68b870f3624bc3e8892511ba17b4380842d04da0a5414b82e105ea12141e983af215a26e413f819284771ba41f041b59b4628b2025c04b08021dbc0da404b8ede0b0c04d804b0ee614241f390c31ab2423486083dd0c9e31cc3cc823b12550f9e02587730a120b0c04d900507ce440c84683f707b90f9e20f86850dc20f9c59a43f78c9e31cc59187991256425411dc58f11da34a4651409b8cc2026a025c7730586004c103876f0476012a1f9c59d0535012e1f2804b07b90f9602a822c80974014327908d0b5a2c8c5518799212a060c495858f0be623b414d80fb0e76012c22343dda11a2c520e0ca51145e3e045024117809a1f1a025c22d044e16b4846804b022e2a8c3278b2312563eac1cc839711da09ac44881251062003c0e083f30c5d045e5288a7f12ea28bc50284ab09f23fc4069892b167224442a9854f18ae449414685bd0326165c44d82c91c19012e5438a81009628ca07ccef1073e1bc2025ca550956089c68a8bbd051a0fb4722858f04be1f5414d8801009619b4504875b01a624944968919172a0b7407c8116878b1d643cc89251256) (ReplayFast.packedGroup 6 0x2cfc17f8b7b06fa18f2173c01305b60b741d684c3098e0f6c360860f0c7a0dfc7d282fe82ff004c1c082d9024e1d3c19f85eb075a0f6c0bf82e70c22238c45682eb89a20ba62a886f485cf0e040ffc2d905f505fe00983db098a0bc417789911f69047e1438047067e0eb41c08339023e05fc0ff84ab0a1216746d4822386460d0a0ffc3ad070207fc00985eb103e24d41ed864d0896088c7218609156507fe00983db075a17ac40f8857126a236c1c081ff1c8614144c3878283ff004c2f583db05e618542648c0682ff0cfc0bf864d036b112c19181b482ff004c17382eb05d20b7416d874f0bd60eb41ed88e102fe18f43608e8b0a5905fe009874f05d605fc1ed411f823e011c1438339075a07fc009833f0c9a112c1d6838107b6110428282230c4a26541ca82fb84820012111c0d3036b040c1a1411f8026011c143833f06720eb40ff864d0896191c25385eb07020f6c08f86c106fa07846d8893b100a216c30b82ff079a034c1a185231a39047e009804707020b7416d874f050e0cfc19c83ad03fe193422583db0882047c31e850502060d0c06984cf115e22a459f893b05fe182c3c1411f85b61d3c02c80cb0aca035408f81b483ff0cfc19c81ff00260e041ed822300260f6c2f58393070209b4220850505f612bc256823d05ea3d140ec88e905ee1cec42d85248727158c21742fb8bd621a440f884511d2236c49a84590e7626f4258426d86fe159406a8fa6823f0dfc2b2811f099907fe009838106720f6c0ff82238d820df40f089cc83ff004c19c833f0bd60f6c1c0874f00d223a439d82dd05b611040ff83d307aa18f425f85250aca45c20ffc01307020b64093877701e506d65e6848282ff032c2b28c0c823f22bc4548b3f12760bfc307878880d323745978b631e8a21a46d880cb00d1011e0238a4f050e2944513811f0026192c52c87590b5a2594492860514a6018c3bb8a38823f0c94513408786fe2d9c0ab8acc808f021c1438047023e3de40bf84f903fd05fe0098287008e021c53e8a7512e21c840bf8109064a1d6c4928063000e05e20bfc01314fa280c8f580d3124a2cbc0318fcd02f31bd451f411f823e13e450183250eb224945b180130a1229f408080e10751047e0098a7d12e21c8408f8109016a0fca08fc01314fa1d5c4928063147e2cbc50180d31f9a1bd2043c287010e042408f8f790c96065a08fc287008e021c08f8325050e1d64492892b171623745b188ed100e36c411b80a30212065c50d411f80262a142f5864b064a1d64492892b11ba3d14476811f10d212ac1f9411f8bd61cec291811f02020fb41d44129924a3d14094411f817a089c08f85da817b004c2f58985144641d41114087808e0a1c04380bd0c96281427c80d31fe2249459780631f9a1bd452040bd845a1d64492892b171623745b188ed100e36c405e84f9140a028e2f5873b1a361492043c0130e42283400984f9150a0cac8af892b11da17ac32585090e76021c34380a3002613e4195915f125623b432589251e8a2e7c59788dd0bd6034c4c282fb175e133c16e83d300d60c2c47f882b11163c2c5e390e703220e4c63482850d89021e0098a8522be24ac47689250c9605ec54583ef010e0c9a05ec757124a2d8c6d88b2f08423d14094874b0e9a17ac0398f75017a2812094c757124a2d8c6d888dd084226f40c983ab04da0b7431e912d1cc1011e143804681fb0f640c940478026142451781b5213628b44ae8a37008e04041d48055071215443ac87bb124a24ac3608b6311da1cec1f68d210da102d61f08756808f27e427c80fd008e028e2558276808f004c4fc8509094e28bc0da909b145a28dc05a82270b9a08b427c826d0eae24ac476873b22c624b45ca89251a36237436a80a3079a109420d804707de2f1c92f883102f205fc3ce40a39cc23d8414180a281fb004c5168a2f146e06d43ab892b11da458c4928d1b16c6426c4ae824b18221ee409487830f361e6458f856505020f0a05ac01313f213e484d8a37036a09b43ab892b11da28bc39d892d172a28b44928d1b11ba257407e8a0f0daa16340c986d1111230cc0a683f708121cdc05a863c881333342a8827687ef004c0da909b146e1d5c49588ed145e1cec49288dd145a092c60886111e162c7a11bc65903be08dc49288dd16c62e7c7a28db101963e7457181930c7a1a2a1f0c00712490ea62ce84ea86b7004c52c83770a3502f60c9875b124a2e7c59780d3004a0eac26780bd06b50dbe0098a7d04962aca1adc2fb0daa0b6c16e863c85f713e4069875085ab1934410833e848b15741224291802e1d5a01ec03d19a1072615b81c91845012e49288dd0d461c64025427f941213ec537427b8cde0a3a07ed0f701f907e632a8a311cca45245ee872b04f60a4204cc59d1dc5022e2cf8a79150e287c2f68611159e0262043cb2f07ce2d741224015897e0bec3008014802f152c2c884ab124a248c496847f165e219420b88d1002e132c29c91891c8a0eec21a4051878a17ac325875b125623b449288dd0e763d14028829506b601ac0f08b2680ff09e43fa84f50eb6249459788dd0bf2192c2f5836f03262ebc7f9913280271dbc009406d83460d941d840518bd6192c3ad892516de3d1413683c1052d004e00981f8802f156444f40138116005c00986fb00da13cc29082430402)) (q (ReplayFast.packedGroup 6 0x1854616874b0be217bc662853f101e02bc17a40df80261abc22e40a180261d641f6892f0fa224944328b9f11ba261405080bf06ea255c63482f70c2a02c40a5814f0e9e0b6c18183b10a760eec1cb85970e7102fe00983ed130a179c0c980bd885a43d414640a18026261405080a382ae056417f40a1846215aa03acb03195a1c42025d1890289003e0098a2d146e003c35a8c6d153a24945b1878302b2012c37a903a8097004c4958911124a2d8c32a895d146e155457d912507da080c025407398da1ad454e892516c61e0c0ac8fab0a2615540398193224a0fb413c4073953a24ac488892511ba195416389e10e65003e0098a2d146e28cc0078659141e48bc039828700ea24945b186430dea289203aca2b02aa2b144fc4073850e28ac023ccd100631ba472e400f802628cc516895d146e1d64492892311ba2d8c3f48afb0062089c9178a311cd2092c3dc8e3b186a3d9c0ac81930bf6224c00781b9036e207c0de852f0d3100c6516862b006231bc37a80130eb228ac550892d11a224945b18a37046616446688b531de62d9c8c48075074e39e2018c287146500560098031002a12d40098015075a0f6c19c80310802011c22283811b06484c3bd4047808e005401883110701011e01880150802011c2cf83ad07020ce4039893b0132004c42d88a907b602840f883428143154425580d3186e1834268407380262ad41ed40478026005419c83db0062100435a83ad070211040238871121a141455a89cd127607640f08805115201cc8928ee1009501ce1e080730aca035413684d105ba0f4c1854073892e080c34e83d5019a1342025c29703122d444a340478026005419c83db006210041c08b63156900560098031009622dc009803100960a94023801514fa40dc5348a2d14f229d427a8c9701fe10844928b631f1e004c53c892d11a229f44928b630f0225c410180f5111624ac476847f16463df48a082a702490056018804b008e01cc16b801301420a9400a84f502c101ce0098031008e028402582a50d06249416b801314e613d4547898501bd012e009804b0062011c0398a2d0146042c195823a8147004c53e903714d2389475a86d3002629f4230892480e7011c16b8013014600c402380a100e600543ad8655124a41447dc40738a4213d45f880728147004c01880470142028c085832b17e22832051c0130062011c30f8683124a29cc27a8a8f130a037c050c013146e28ac2548a32808f004c023804b94b2293c513803121da2952023c031008e28b4192804a80d312c4101873b16a21e9441585f71e46083a025c2ab002629f43ac892516c6018c158836e808f00c42d6804700260a9463183250eb224944958b8b11ba23b4403804b21da2d8c6d880a31501012e00982a518c60c943ac892511ba201c49588ed1e8a37945478a850f322c743cd85eb177a1cec1cc851100a60ecc11380bc808f00c40238325009601a42cf837703e21954504866d01a63524305887680d30c943ac892516c6038404c404b808e004c01883250c3e2a3c3ac804b00a30c6c545404b98b6012a023c047063e08b405f8d58808f004c51b803114661ad432b8c6d153a249449588dd16c61fa44888f47097a28943bb8a33039e130c0fc40318026011c018844507b60e041d6855b180e24ec4548f870686201412c80050672014419f8c9b17f2112a028c04700620e04009844507b60eb42ad8c07127622a47c383e4802b1d6c4928b2f173e2d8c6d8801511ba0a2409440158e9a0052023c03105ae00c40238a27149e01440098a59149a25943bf8a510c961d64492892b16c623b46d88d3f16de2a8436840518026011c52c8031149a289c1ad85b30a9a09da023c0130062011c0288a7d206e21b453440518062011c028801309ea25b4539823702c90146018875b124a2e7c5b18b2f008e02840288db100d242c400a81290c963f04535405180261d6c4928b9f165e26145428a73177a2a8402840a180621d6c4928b63008e028455981b59bd2092a050c01300621d6c4968b95124a2e7c5978047130a29cc05081b5044e2fc41458a0c8143004c53989850eb637a456280a1141a1964134412982521d6a034c0130eb624945b180cb1b622cbc3a6874f05b60b74034863d0c964104265407392da08dc50b40158e9617c42f78073002906d6009875b124a2e7c858892b0f9a2cbc5398607144641d47a2825305ee374c6418abd15c603542f78d5f08ae009c13e84be8143004c3a7874d0eb624945cf8b2f11ba0a240348a73048a2a2a023c013146e25745158a2d1556156c71284f508fe092c3608925125624b45b188ed11a21e145ac837b0da20282018c031008e0e0419081b4823f004c1ed8e8b0c2d00c6143811f008e0ce419f85eb075a00c4009838107b614140bf82f91f4e215c25c881e82ff131425d8f49180d00c6009811f050e011c1d6838106720f6c22082dd006205fc1e983d5098e182430685050f062f3c322417f808e0a1c19f8339023e00c4326844b07020b64093874f03fe03e400983ad07020f6c1a180d30a0a1e0c49d88a905d500c61c082dd05b60eb422085ad02fe0f4c16888b10062042427f403180260cfc1738441075a0f4c035884b0986131c16e83db0e420d0c17781df03c20bb40188789128206843e8829c85df0b7416d8ae711ca) (q (ReplayFast.packedGroup 6 0x15845b188d10036286c6d88aa107220e5c2708ef1139241f4502400b805e003c00a864b0eb2249446e88070026192c3ac892b11da24945b188dd0bd6002c51b8a2b025a2a8412b81ba8017004c39080a314e6002c3258759125623b457485eb0e762a8413c8847052e21ec14a892f0fa224945cf88dd00ae01641ba81a3053a077c64d8b8505ee1b1403583b91649002e3258759125623b457485eb0e762a8414b87f7125e1f444928b9f11ba12dc005837303c23dac7198c8b05ba3a9c7ca400b8c961d6449588ed15d217ac39d8aa1052e1fdc4928b9f11ba12dc1018f671fe604d400580d9004904d60098a0d0c961d6449588ed15d217ac39d82970fee0a544968925096e04d43a7913504a63acc32441358406237443482dd00d61a741e88bef08920fbc40a40a38e4204d43258759124a2e7c1bf8b670272077c05141358c961d644928b630bd62374096892b11da2e2c0dd8399003502fe35f855f1965011e0098a850e760a54586826b11322a2c8318d1702822c6a017c0130b5a003c00a84b7005e089c02380bf054a318c3ac892511ba201c09a81390bd61d644928b631b62237435a8c6d04722e0c3c18f6703b205643b387bc817f011c017800f017e192c3ac892511ba201c39082270273192c3ac892b11da2ba44928d1b0bd623745b1812d125e1f4409c8c3307323cec12a83568273192c2f5873b15d206ec042837b109a449c5b340bf808e003c00a8a2f027221c4492875b09e6129c05f856d0b3a17840cd8cf10dea42f205fc00f008e04e44928871145e0ddc770875b0e4200bc1138015017e1a1c3bb8096817f13cc1bb85ad096e092c05f8a7e8273003c517837716c630d453f8063220104b636087830502184a07fc64b0eb224ac476892501420dc463e40a196c61b2c32585eb0e76346c368836919c1011e009800f150a192c2d68015008e192c3ac892b11da249413b80130d0e17ac325873b15d221545cf8a3707da0214421877701fd011e0098759125623b4831817b0f320fbc2c7822b09cd00be01780a1025a011a09ad0ed150104b600791ed124a3de40318015025a1ddc508412d8a022d8c5cf88dd03be08d2050c047014204a63bb8a2482170f640c980f186f631f2050c02f001e426c7bc8a2f0eb224ac476873b22c6283c49288dd0b1a24bc3e8891112ba011c343834b207643ec1ca8ee11e7618fa023c02f001e16b400a84b7008e092c66c8f7923da274449289590c0a2872023c24b001e3de45178a31141e30443ac8b1d0f3203c4492820d041623745b187e91ec21b743c18adb0f360d3c347402f8026003c54285eb20ea288c51b89851ef216b400a84b723da1adc492892b11ba2e7c4768b8515d21cec0508047151e37945a78b23178a1e641dc8183005e014a023c0130d0e2a145119075170a114c51b8721008e1ddc5244047802626140238dd70bcd02860098a8511ba2e1422985eb0e762ba48318a8b0f321e6c74186a303060284288405185b22d12023c36b1c61003e00a800f021609ea007c12900a2011c0078721026a05e428b87ea82530054085827b0026011c390906d00a229f454e892511ba1fa43bb8113802629f43908a8b0b1226a45858c571a9a0a8c239834d03061462085c051013103fe0098a49212e059a028c047001e005402880ff04f6145c3ac892516c634f47cb90ed0eb224b4468892501ea25c453482030a9a1644668835303121c8c88540ff8026014400a8a7319a21ba407440f58d761554659405180a219bc00a80df8a2a35ec1fe923c80a3011c00785170eb23eac492892f16c61f440288d3d1f2e43b485591b920ae05dc2aa9125228101460098a7d008e145c3ac892511ba003c5118f0700a1011e06f801504f6011c04c405b80262614524909705b20d8462c8c77170e04e48958ee107620a7c23d8847059a015c02d8fc91be609ca06fc04701be1bd486140df9042005203ac2770495012e0098a7d0eb224945b1878306fa1fa465985610abe25c43d3815302260e2c8a04047802a01d43ac8647051e01d43ac82ab0096011a05fcab3017e24ec402885b016502fe55983ed06ee24ec42d814912821f4449e88f70bda02f440c8847017e0a7402c8429034e2b6c34c810d0e021bfc4a78025059a075c7db407580ea011c007892516c6018c06f804b245e04b206fca4506ee1ddc82f404b8096005203ac013008e005454780750eb6012c6d9834080eb004c5478ac5009637a466d9283068229cc545858f0585012e3348515094e491410a80750431011e0098015008e29f402590571a92037c6d9860281bf0a1c53c40af80ae076c162891f05fe0ed416e81a71d3e0362025c01314f206d453e4047801e012c05791070b3e19641438046816709c40f08e331c8e3c5406280b30c2d02fe42388b103260a740d084fc817b0fb405e4047808e285a057c01300962a3c35b8de923bd012e007804b049602bc6f4859e815f1afc3608759124a24bc5c588dd16c62e7c43280630fa234f4144823f0406064c426881b10160ddc22c8c0707da0e441cb854d052e11a42cb879908ea02bc14e81a702120d72057c1df18d20bdc0ea874f0a81012e009800f002a12dc4c28607144641d43ac81b1124a24b41a588dd173e219446883ed015e037c05f80a10346028c2c8804a815f016422984550892) (ReplayFast.packedGroup 6 0x3ac3ac803d00c6016c4388a7f217a20b401740eb924a24ac5b18b9f01d6018c49b88ed01962c245208a1114862ef432986ce81e709dc0048509094e16740078103064e0fe41fa91810d2e10ec2b9854702ba178202dc65314260a6c7f889f6807b290403b8a10805f3b84379401780c62cda004c00f002e0024222803d0012005c07983ad067a038a004c017001228ac06c802f01e629342a8877f182900be00480d91456005c079877f0eb6249403186f51479002600b800f007a016c01780090dea014a017c01701e600ba02dc01701e600bc0a78721044e1bd402d402f8efe1d6c49286f516c6434c017855b01d504663db8d13032503ce00783cb002f005c00480f3088a049c12c85b719a21bd2079c017001202cc00785ff0e4203cc08c8a6b1456036451e8a1706ee194c1748b6682331c8400785ff0166005c079800909ea04640e781510219046627a811881e7289c0a28965149a29440798a1306ee01dc3298925125e2d9c5b187d10ac2157c2d785b9156634547ca800c802f02cc00b8153070211141d682591b0616dc1a1879b07223bc200bc0b30e42005c0bf820101b2293451582e9182905fe390800f0166005c2ff820101e60464086834b02a3054437a41198eb624b4468892516c62cbc00785ff0e42156c55587f108fe1e145ac8285197a28bc6908bbd0d3e09e400687f508a6312c26584d3034a44ca079c75b125e1f444928b9f16c6289c0a2896514a208ec5598d3f16de0ddc0c28bbd1542157c13c800d0fea0b0414181a5188d005e113801714d628ac52680d912da030c51e91290c4a018c36180cd10e224947bd811902fe1d6a00bc227002e06ac3ad892516c600bc12d80f301d506ae27a83dc802f089c34382010eb624945b1802f01d6005c079d1ef00b503ae0a280631471030622280930012049c37a87770f5502ce007867304e900be515814f144a40ec27490d2801f02cc390800b001e0e0419c815308820054282802f0182049a059c00f002a002c19c833f0a2a0e040a980f30a0a06ac00284110b6e03ac5598ad912762504402885b0fa202cc77087991e0a11cc0eb82db08d506ae1c0824101e71c840a9844106da00ba060c5011af6093c4f2850b018200642b88348805f0b64031839510e21e747db879b0d863b8423d829f03be07840d5400f80160ce400781b5002a0e042008153242609ec225400f802a002c19c800f005e0afc0798268805f1114550833f16de17ac0a98505070212dc0178273156624ec402827d082216dc68b8f0515b22b5c1cb81cd052e185c41e81e103b2097213ec381088a00bc1204273805e0bea007c00b088a003c1c0833902a600546f480051a66112c15f80f38f321ba42b4402f82a6018c1ca8c7710e2369c23e400f8016054c28283810672005425b833f001e0d2c3bb8005082216dc0798ab3139a447c56c8ad71276076463f8ae90d1e3452007c38102a6049c00786ab005d09a616a844a8027004c2d54265802614a212bc0130ae9095600985c284a7004c815424580264672079c01301e503ae00980ea8043004c010423b802616ca115c013045505ee009817a8473004c4d442378026419211ac0131bc908ce009919a8463004c825422d80264a0a10cc01321d5085600991de841f004c81f420d80261af20ffc013239907e6009861e83b7004c45b41618026058208ec013023907560099050839f004c82741bd8026418a0dac013096906c60098588834f004c85f41a3802641520bcc013212d05de009860682cf004c4c24165802611420abc0131515055600983fa82a7004c1ed414f802628da0a5c013141905160098a58826b004c547410d80262a1206cc01314e5033e009838c818f004c37240a3802629f202bc0131445014e0098a48805f17ac16c806306da247447489cd0e762c6c5748d3903b220c2007c0130bd60e041ed8441024e0b64031836d11d21cec5748d39052a021414b87f91086003c01787830a3e273449d89351b1a211443190a5029644d2017c36d05b21b0400d8d3f0ac224d47d38bd310c6052c891400f80260f6c1c0812706da1104007801b0f06147c4e6893b018e0784402869c80371b04189400f86da0b642b080cf1f4d002e009800b14fa415c00d85ad001e29d45168971005e411466c8a7704960dbc49e8935128223dc3e88693177a34547708473052a1444218853300d6207a017c0150016006c2d6800f14ea28b425b802f10e224943ad8bbd04ee0f6445884fd0eee004c53e8971147e426416c804b8c4a0434678402f8026002c5168a7d00c60ac2012c7590f3232cc492852b21dd006e009800b14fa003c5168a6920ae006c2a68c0716ce2d8c0128f788037002c0078a2d14d2006c7bc802516c609dc1b74025924a1d6c5fc8602803709dc0098a7d208a29dc12587990b2a012a005c013005e003c00582a502c2318c3ac892516c6006c5428a8100c6144c37a919c8037004c007800b054a00bc3ac892511ba201c49787d1125623b44888c6302c200542f5873b15d22a8413c8295161a006c8a28a8f0f3237f407d82650b1e014c1ba8dab0322361c8cd401b96c636c469f86d0801700bc007800b14d628bc00d8f79004a24945fc82ae804b004c5428b6300c6301c3af8a408037004c542837712ea29ac3ac80bf16ce24944968b8b089a)))) (q (q (ReplayFast.packedGroup 6 0x82407d86350e9a021c89283c2819b148416b80090eb624b45ca80cd029e0364086822d026a05140a58aa1224a2dbc3c682791d31033616b80090a421d6c492892d172a0004468892b12222d8c5978bb3019a174c5158a331cce289c4fc8c8f01ca44941f540cd8a420b5c3ad892d172a000449588ed124a2d8c5c5812f15663e5c32786bb019a293450089d50a4a1d3439d40cd96462edc0c1875b124a2d8c89280cc81df0b5c00580270256018673682b302da018407782fc82570b5c04fc0930015009e5fc810905ae00240a8809f02ce053c06c810d026a08d40a280571c4a193c591879909ea249449582cf072e0e642c98b2f173e1f3414b8279078a009a04fc009013e399c643409f8012056c04f82d700121d64492892b17162d8c4888ab3025e3e5c35d812b12da37545268f230f3211b4292412b8eb224945b18c87001204aa0adc0091436287c50b8a130c9e0ddc0f44151801236ac2c7825300160024736854904ea191c3cc8b6706ee399a097c00914de3f0452a412b9f823a3a013c027058e080a08bc39d19c103de71a8bed01ed03ce68f80f281ef0ff43308c5d032a13c2079cce3149903367cb8d3f1efa0a5c76e820281973eac07a871281771ddc84640b39f2e3e3c0658202815f26345518a1a813b024c3364097947e421451e40098012025c04e83bf0701027604b83890011025e00480970702088c04b838102b6002204bc2d7001102565b18edb1a7206ea017c54d14990046339850305660fa4736816d084a128c132400f87ea3512004c0110012003c2d28ee2802f0e84404400f86aa003a008c02f002e00440a983810a0a1ddc028c33f0882054c20880050b6e17cc559893d11ee469c4c1869307da345478282a3086214ac14a806b0fa5012e2f9892516c61fa43c086930a563452019c45306f20032008c0090c420042010c6a11965004600b834b005e0024007857d002225740a78a2f144e15442558021141e194c03b8b67196624941bc837b165e21945de8e4507da042c14b8453089220346184021805e0024007857d0022289c2558a2f029e257400b8777146200844fc86d518e224945b18ce3177a0f643db402182060022008c0090a12003c2be8673094e005c0178021006600441a4803f08460fe41fa804b0031013632989f680971f7c3f04033821a2944502855109f23052008c777044e15f42ff8033028a052c0ab8c71095613e406985f3124a24ac4918c7b103e2cbc476854f05b60b742678bbd1c8a0fb4008883107722e3a019c777044e14240198551095631ec503837701c21be449d879b10b631fc1cb8399009500ce2be850906ee1ddc52984e312ca089c0198299048e216c63f804b9c8a345414a858f161a139c1f7911b171d00ce2848673094e006460e812b07f219f404a83df0e6a0a84247402180121424007857d0ce6005c0178021021a29442a884ab01c224d4429810117c600641cf84ed063a36a41fa82b9043a0ab42c783e30a7615fc097809c804300242848017004236a42c78777041d00860078009005e040c08485090afa005c2d6802100661d643298da90b1e1ddc1c740338aa23ee4492402192ca284c1bb865300ee2d9c492892f0aaa2e7c3e88bbd07da02bc0854017801216b4007801707020cfc0268126802f005c0a7802106c20b640198009001e15f40a28f810ec2052a00bc021005e002481d8017072a003c25386730afa289c7e88c5912821ba460887d10d9209341d74017804200cc0b8802f0012005c81d85ad001e1c842be804b00a2018c43882d92076294485e80970aa21c9c62c86910389014600b82d92492391412f88b509fa15447e88fa7127624fc01480ba804300bc0108008806700cc093800f00120e0419f85ad009b15f402d83ac80670024284800f0afa19cc059802f0066059c0a7810d00a6051416c84ab02f20d840bf83b1075e3e040cd82bd0296014432980570bb601341fc83f50942006412b816d022e08440f7825080a312ac16c8759159a24940668d631b3e17dc18583ce80670024007857d016615240178033145e289c81d90d316ce24ec3298b8b141e31c408189f88067003c2be85ad00420b6400b836d195e00cc7d3893b126a24fc0e8802b10c603cc84885990096165c05d8a5114fe42f43938c590d22014205dd24901760a52025c10909f2012a05dc87d0ffe0db416c80f709fa02ec39385f7033d03ce33981748043003c2be80f3004103ae5b187d101d63d1a059c009001e15f4253802f0a1205440a78a25144e40ec2a8839518ee02cc6634151801214240178151001e15f401082d9030a40ec03181c1124a1d643ad804b02ba1c9a025c06310e20b644b289fd072a012a010c053147227ec2a884f90041061616c857d0ce6129c0868179028a0d84255817f22560ec415e819b0bc2163c68a81570d921c2c1f1417f90e62e2c422875902bb18b462c4151801200bc0798df5053503ce007857d00a6290451c903b0aa22d9c3298103142102ce2c78fe4805f002404c86f5016600242d6802f07020cfc1d6812700b7054c031887106da0b64220826d0b420e5462c8ee107622e1c3828318805f02cc004802f00b503ae7468f050019016e2ce814f028a014c16c83611f020a6c0a5402f805e289413b8c1118b100be81d80090b3a02cc2d6827701e6) (q (ReplayFast.packedGroup 6 0x5408584b11a420fcc3ce86f3047a08fc0ee89fb033a0604446886909f204540a680b10fdd01463258759124a23742f58b63025a248c65987831ec20dc43de83d3032612f40cc401f8016011c00f8167021a014c05180d9028a192c27a8c97125e1f449248d3916de0a5c0bc806d08860e6c03f401f808e01847bc91ed124a23745b1880700a2017400485eb124a2d8c05686bf0d8224b4468892b11da458c39d8069012a03fc061826106ce148400f4069815a28f40d3863b09261b9a030c047044e08043ad892516c6014402e864b16c602b402e86b500a22374403813880bb40dc83d405194d63fbc88a4047808e01847bc80510146015c029805d00b6002428089e5021a17ac0b38ce70eb2249449588ed15d21cec08b829500d206bc63b8c590b1e1ba40de84e709d611bc1f786330416103c43482e102be0edc08280b90cee099c9234069925623b4086823509122f22028c04700b601847bc8759124a2374403892f0fa22d8c034836700a23002034cf79124a2374403892b11da29045088a3f1a36458c2c6810a80c3011c030810d0012028c3258759125623b42f5873b00a6492449787d10a02339c031822721760d7c0bc80cf1dc22c8c1d782710fad018e00481f703da391c0b940618012011c280806300c2339c4f2833500d2191c15280b9094e27b40fb83f100322fcc0f5808c80d31d6449288dd100e24bc3e8892516c60d9c41b80519e8e0e541d783b10aae1554746805080c7089c00a4061808e016e280856d09b613642ce89e5064e050c2a38277078e10dc1e4405184060f3a022c0451cd5011e0288167021a014c05180d90bd6192c3ac8925125624bc46e88ed0fa21cec5748d39052e011c02e814b188212147b38ff2808f014c3ac8d39125623b449287e9044e011c02acc5304ed014602a91ed1ef22494495892d171623b4468805d00c20d9c02d80551ef247b44928b8b125623b449688d100ba0144030c8dd100e2d8c5208a3d147e27ec5748d1b15f62dbc55081a509f6124c13c838680bb00240e4903c80ab002411381ad002a0d9c02a805b00ba192c5358a05217a2c5a02ecc5314d1016e3ac8b67124a24ac2a6855711da29ac4b680a114d101560048367035a014413b824b01b63522028c759124a2d8c03a8f46802b09145208961147e1c8409c400b85ca0026005800901220024005801509661ddc00581530012023c0544015a42a0052005c01500120ca40054027a24a032a005c01501ee002a00ac015070201441df802680a30054004833f0702009c2d6816500a20eb402d8127075a002420086ef02a614141c0805512762504454885b18fe1f443cc879b1dc2163c1c8805d028e3bc4284834313ca30dc0b481d10936006480884e707ea087c082405d801210043778799224a054c28283810882089402e85510956391414b829500c2080c70880d50e9a01ac80984d080c30a5444686bb1fce1394092405d8b5a0fcc28883430e761d346024055875a054c1c080e10de9014600a800908020cfc37781b502a614141c0802718b2049c3bb8051027d00763bb86da802b009c0048061002a17fc00e810d046a05143cc8009026a2c8c0a78f0f125623b42c783910c9e16b402a814b0202143418e87cf09dd01560a78009026a3c3c49588ed122224945cf8b2f04aa2c8c1cb81830c9e13e4069805d00c6015416483730e7a0a0c17f406389f2060c392844f1e520e9422989dc80bb38441f3874d0a3901560c1816700ba080c1e18903052e328c3638c78803b009c1c48061003a00244ae85d3145e28cc7338a270eb208945918397124a24ac5b1891111da3e3c6908068803b0184013801d00aa02bc492892b125e2e2c5b189110fa23e5c031897514a2286c22c83771dc23e3c05982cb0cb612c40c490e080c724945b18f97125e1f4449588ed12222e7c2d686ef0c9e2c8c1bb8c071566052422a8087096234845a8873b1e46020a02ac01d00c2009c00480630eb22a8c2fa805518e22812031c227003a018400a85ff004e24945b18b9f00c63e5c04f897514a229041bb8f8f1a4203e40e0823d140a0b6c41281e5186d027e4928b631f2e24bc3e8892b11da2e7c11385ad0c9e2c8c1bb8c071566052422a80870962348439d8083868e3c5200ec061004e0024540801d0eb619b402a8c72803b00241bb806114aa25f454080150bfe009c2d68925125624bc5b18b9f0fd2018c47687d11a4203846038ab3148a2ef477083f30ac6282405d8c37003a1e641418829107609e4041800c80c3009c004806104aa043409a823515462c8c3278799125605e42c788ed0a021ddc27383ef043101860048061146628bc0018a3116460e54094408786ee3b8489286ef0c9e042c043835905960aa2043c10b06b2021c3a682db01f61cec4184061864a002c04f815100c1027e192809e804f00240138401067e1bbc22281b502a60e0406083ad1b06321c1a14027804e0b5c00480ef0a421d6c492892b125a24bc5978b9f12222e543e88001019a03940a780d9045a04d411a8145154244947918ec1078a3e5418740e5844e0b5c00485210eb624944968b95000223445b18b2f1766194c0728a2b1466289c72f836316de08942588b2281cb0d2429082d70eb624b45ca8001125623b44928b63025e2acc7cb86ef16462edc35d8391062a) (ReplayFast.packedGroup 6 0xcbc509402180120adc378401f80120054009801f066203740a5401f80260c7c01080090026005408d806300fa002400980150236018c02e872100fe021c3ab892511ba201c198801e810f004c11384f3066227ec50189fd072a0d9c2f585510f361e143938c770e0624ec16f858f0b3231fc694864880ff0024009811b00c601fc3ab892b11da09dc284861921ae0c9a03fc009023613cc4f282770e1a18641828ffc80fb192c036c331140501760098015063e0172031c3311409017e00485150602339c10981ed01720b4c0d4405d801214044f28ce700c60c1c06782d30352084c10b83fe802b0054029c0090026440c15b920b19de38a200ac01500260cc45fc814a802b014c009831f00ba00840098bf906620054500405d80a6004c018833113f6314c500405380a608040098bf901060cc450289fb140628044fe83670c96079a029c01304ee00c430c8331140a37044fd403180be002200aca05140606344fe40138062005402e801300a6314c04d80d88063004c018813504ee055c0bc8d4c80bb01740098031026a028c54e892500a600540368145095601f4629831b01b101f63f480a3026a055c10a82391a9a0d44434406d802a01740098031026a058c03e815680bb004c018813501462a7449287e911ba09dc089405b87fa16a42d840318026014c00a803118b1011e350804680872c8467c402f8aa200ba01ec0092416308c11080890086063a009c01501ee01b4009805d00b601b400a92150b3e1d644928b63063600f202ec01505761514562893b0a62302202dc01300da005404c92150b3e1d644928b63202e017405686b503a9004e02d8013002a01f402dc06d002a48542cf8759124a2d8c80b854904ee092c0338ce90012005413b902100b617f40b183cd04fe022a03ecb030636041c66e80e880ef460c00440758012086c19a86ea80db01b4143801480db01b40aa80150cce0ff45628de90a621d6c4928b630a8a02b454f86a1082608ba036c821002901a6099855306ca3d5a033c75916ca417a030c5070011011e25580d6807b405c04b854d14de21245344035828a1d742558c0a804340a4004401f816a27f200ac01f021a05e4118803d003e05e4029801500421c84086803500ae194c0348f0518b2055c374884f0083002433984a71d6e19c4311874307be07d40d982ad020a048a01ec01f02f20434782827702ad00d600487bf037a3162010c01f02f200540868f0500c1007e004801f0042005401a897514822a04215875b015e074c0498050806b002400f8021002a17fc01a8367072a2c8c4be80751aa6194c2fa8a1f0aa2074c3368c12806b2584522864f164603d411283970215007e0048021002a007c520806d06ce15f452885511802304c32384f900fa019c502401f80420054023803d0082007c3ac875b00ee191c01a807d801213cc0fd833522b20a4c100816b01ce2dfc09d8e19133a2794022cbe3011101060048015004200f451c80410aa207ec8ac82930cea0d7c0738045182500f60048047004200543e2803d18a6007c03b857d142d007e1ca8925125e007c5b187d11e8e20dc7228f05022e4924746845522a500f6010896121fe290c01e8a111256012c32988ed0d661ac437e810a808f00243908021002a17fc34386c90f7e01f402080470eb201dc3238a130c4631c40e489f6808f0e541b38925125e007c5b187d11fa23d1c41b8965008d01060108961147200f45088551095624945c5865316ce32cc597837906f639141f68bbd0216097c02084531022161409b407d9b360052028ca5109f22812010c07d0042014452090bd14a20d9c4ba83f304ee281453f84f918e23524497801f0fa21edc3cd8ee10859014603e85ad002a09dc0288653001209dc1038a11006b00d462c4051802a17fc3ac892b11da424402885f316363c1439d84c080a34254521897900a101f60368021002a01f4323865300fe020c004806713ee284c50b855b10fd020e103800880ff002431d81a71422300c609407d802a09dc03680210bfe42442c78e290eb224945b180ad125a2e5449588ed0a42000403a8a4314722ef469086ce80eb0e54028406d948242f421c8a6a80430054010806b8c8e09d2034c14501b213d468b829080c3055c4278cce80b301f450f402180420052022c4f913f5008600483e91cda0acc022876d0a920082028cb230eb23004492892f003e2d8c3e88f471e0a011e74684550019007e1ca8f3a802b0054051810d0c9617ac023814500a6059c3ac89251256248c46e88ed24921cec0bc8c59037a007c7b083d304ee12ac08b80a6803f002c051810d0c961d644918c59037a3c1459185eb125623b439d9249125e1f444928b2f11ba05140b38e8d04ee12ac08b83d9175a21a414b87f511f60b8418586c507a601641318f671fb10056004801f008e005453a8a3f12e24264527836700a23de408d8061140501465918759180224944978f3b0ac603aa00ac01f008e00544ba8a41217a29441b38051054a3de40cb806189f2304c6a4855100e901461b38759180224944978f3b0ac62d8c3e886cb18ee31647708823075d005600f85ad0c961d6449288dd1a36201c00a80ff00a2092c07f8276802b002c2f5864b0eb224ac476873b22c6249446e8b63025a201c4968b951a36007c2d680471472))) (q (ReplayFast.packedGroup 6 0x2e5400580030a4e00044928b63165e17fc39080f1002300ac0088a52804f03c40168759125a2e54000892516c6009c543802b817a04643db88a2804f00b43ac892d172a00040788f4b004d009600183cb001500462a88fd119c600cc7404003802200ac25b80f50eb200b4878908d007600f4001897d0cda009201ec759124a2d8c69080f5125624440098a8712f2323c01386f48057004407a802b01122952015c759002203d4878908d007618e42c78503005500ee4958911124a2d8c53f8a811a5a0e94863402b81ea1d6449588ed122224945b1801309ce0fbc59286f5150e25e40788c8f004d00963ac882d124a2d8c690892b11da17cc782873b073200aa008c01101ea0092015c279052e1edc6598d490ac61cb2012c72100261bd43ac892516c62cbc00585ff0aa212ac7e88ce302420a14690802509f23a04229802b001900960168a05140e1be4012403580de027c05a401181ea1d64009801114a2259488c8a530dea03c401240118016004c07086f50afa00b401f80110015009649588ed177a1b3c0254015895613e4076400b805a002c0a58015028a13e40518013069631c4492892b11ba1fa448880f502ae20b401a8135041a08dc0d882391616315c8fb8024806b1c8401d8287001600540a2802d029631c407a8157105a028c49288dd1876085449588ed0fd20cc427c816700260d2c086817b037a2c6c39d8d151e0a0ef40c1883d006a05f476883c31e4e0f04068875515a214ac59c4035801600540a2802d029631c407a8215125623b4086873b02ae20b468a8f0503060214417817b077a21e458d81bd124a1fa419884f9032200d40a0403b801600540a2802d029631c407a8157105a028c49288dd1876085449787d1125a234419884f902ce03641168aa10f4e0cec13c829711360e6c0884025836e1a3a00ac0150016009409a80a3005a052c1988a9d1256244407a8157034608dc6a6808b03fd0096410801581ea0054016800b02960cc40de87590f323344495858f11da08ac694817a802b002c08680f5042a055c051802d0296004c1a581bd06621d643cc8b1d124a24ac46e87e911da2ba40bd873b1e0a060c20e400b801600b400a803b0a621d5c49288dd16c6010c01280f50f72014c2a88087149e01cc52a403b804a014c07a824b002a002c016816522061d646598067124a15242ab854d11ba010c1bc803b0a02136406b8f13082a037a01dc02714dd00960058013012a030c0608ab1002e0e4400c840300750056005802d004a092c00a85310eae00f449288dd16c633e43dc815900a615542a8837914a600ae05e8192804b37a400540159042002e07a824b001600b40298015220601743dd401580a603d466c824b001600b40529103004a1d743dd8d4917d6249449585550aae0de401588ed0326005405e8a7e814b014c07a8cd90496002c01684f3220602940124051805a014203fc02d081900561f681ba80170054113802d01ea092c66c80f70e42022403f80d30eb2019c6598e3706f60de449289230ac6002c46e8b63037212f440f40f781ea0054113801301ee1d5c49288dd16c6201c3dc82e9005a27f452780f914a103de00980951562005c016870d0a41034e53c8a75000629da00ac0f701ea336407d8025012a0052012ccd9005a29dc822806d00490056016801509e6029430c806301a60f5a052ccb30eb2152449280a509b103ee0098095002e2ac42d39015003103e6198813880bf391c02f40f7849603d63bb801281170e44060407380e6284a044ca510006294a02cc08900b1009e1f68026805b2b1401680130116362c1c8877721e1002659a800881df456400440eb8f7e0022074c1d30011039e31b8008815702ac00440e59c0a002203dc07b001103863e2800881bb2b1c00440dba416002206bcce70011002e00585fa81ab0a4c00440d390260022067d0a3001103360b78008819741dc00440c3a0020022060d007001102fe1c280088177386400440b596f20022059cf25001102c600587f2815f002c17140ad99960022054c00b03c5029e186800881430e0c004409f83fa002204dc1f50011025e0fd8008812b0cd4004408b866e002203eca130ca62942016c013005a00248c082b4805b01f400480130dea00b43d780d8805b00b403ec013008b002419b8c231b16040400b804480bb3de42a8855512ca284c527805d14a244245de810a805f284c32c8a4e805b025402980090e42004c04d802d0cce025a016c02f02123de403e802d011501f600483370026362c3bb83910496090c3cd87bb0df201f204dc009066e1744009409780f20e848eb408b8eae249446e8807125623b45b18a13149e01745268a5115422ef488480bf011606ea016c4ab0059025600480dd17f102363ad8b650f71022e249820480a71bd40094043808625f2018ca510c96293a016cccd005a02d200ac009007a3dc45f5401380a6002410380130062005490a807f866208ca018c01503e200240e98009023600c400a81db054a09140b08c97072a2494495879d16c623b42c7807e8113193c7ff408794260ccc4fe407f80120054009831f1b160e443cd811d083e450a01ecd410ead0056004801500260c7c03a91031b160adc1d18cef02022da401e401f80ae0ccc0a540158026005400f8021220501f61978a1a80bb) (q (ReplayFast.packedGroup 6 0xde41bd87e90dbe271200ac6f50027003400080050611004600680010821003e0068003000a000436d400d8eee003418d80098002002c19f86ef0012003c1d6801118b2049c00f844b234a24345b181470006001c0058001067e1bbc3cd8f8f19c60894258803904ee1042008c00100160cfc37780050006000436d87770af1003e00580030002002419f86ef0026024c09f83e9089600448d2890d0bfa14f45b1854901ca1e1c007812680230004002800307d2145436d80e501ae02e2004c00b00020cfc3778013001200540a380950022305c18b40158016000c000833f0dde11141d68579002a3344622893b127a31fc47b8277038d00560028001003a000a004c00b00060004222833f0dde004c04980610896051c1a182cb034a0cb40048cd122f60d9c0714009800a000400183e90d421b6c00480e501b9004e00280010369004604b809301d202ea005c00500021002002c005050e002a002c0030002002c008865d0026096400283ad088a156c3c0893f11a22f841fe8487158a016c1a1859119090046000800b0cce00440098ac5050e0ff41a1853118ba07cc2c78e5917ee0412008c00b0132000c0008445002609641d6855b0f7200541a189410fa200442258edf01c50056562800a80272084005401180ea002e0008003002a004c1d68551095600441a5800b0bfe0cfc00b8411000a16dc2f9879919c61e6c0c585990b2e24ec49e8391072e22a447b80db052a097c34a86930686220c0e18429086202bc0648130802f1ddc008c0010016049c2bc80110dd21b24075804104b1004e0008013002a002c668857d0889004e00080130015005637a801a8027366c2db400b8002004c1a5833f067200541a180170046112c00583ad000e000c2f5864d095615447228393065a2ef48848019004203f200cc007000644242f5839909620a5c14a893b1282080c4468c7f108a0dec0d080d10fda02dc0a680b08017000c0008339067e008c2258bbd2212193400b801900261404000833f0eee104400580250b323452005c0010006104419f87b9001624ec2c78c7f21b1009600180070aae155410182970b2e3452011c019003e004a010c3450005007e284809513ca2ac438640198002111400b859104b2002a00bc6f50025005600980450002096471e800a802700040018007002e0d0c19c833f002a112c884864d0026049c008839506ce17ac00c83ad0726006c7e8857918ee250438185990fa2187200dc001003d00660008003000e0d0c1968339177a1934093839506ce17ac2808277003215e463b8837198e1c0c2c78599127625040d084e7052e201463f87d100360fbc1d78613045218ca00cc00700062ef488485570aaa03f200bc021002500560008017002a0cfc19c82270686006400fc12704ee004200cc003000e00041d68127072a0d9c2f587270aa212ac7e882e105be15e463b893b12821c0c382859911521f440348295052e013c412801b07a6047c26584d10152043c7bd40178206004a00ac001024e0044009850101ae11bc00084a70d0202e416987430dd215e2009c001024e0964008c0010ee10036000812700aa1112005c0010b81001e00084408007054c000c013005a000c32380010016003409a81f90cb6149c02b80b3012e02b4003846501ce032c1e68145018a1d6c4928b2f15ee1bd2006c00b000200340038026801b0004005800300ea05da005c0010006191c016800b001a149c00891030eb624945978b6300a61544023878080230054008800b006e000a00ac00b005a003400080112206149c00980810eb624945b186f50006191c03b918100f219e405f8071074204f4137809b18ba02ac0e58cfb019a101420386a1030e03ca008c007001b002c0018001005a00340088531005e440c046855100a5004600580030b3e2084000400d8016000c2cf8de90001002e90a80018002000c009800b021a193c329813500f6015a005c0010006002c00680590bea0044029801512763f441af80ee802b22a47e680c501a900460018059000200b4028864f0139003600580010bfe000c0168721001a440c03e80530956154407a80150eb62ce4609892500520dec5978b6300210056001807d005a014427c804c801b000403d801280170004003c06b0005000600f80170006006400580310092004c3ad892516c600041258ce30de90006016875b125a2e54000892516c62cbc00180130d0e1bd42a880071d023f44671801508a61824142800c803f002c001807f0c96014200cc0030146192c0864017800600b4036864b00c5002e07a80031ef20a9428180030c8e004c04a8017019e017c558801902aa127480a848d0e7e008c0634003804a00b4001814b0016051427c81670026485402b801f0eba24ac4888027026a449416580f502ae08dc6a68c571e4647dc22780650406005437a4027805a052c0a280130dea092414380d8804b000c086800b028a00b40a58c71177a24ac476892500260d2c07a81570be62c6c5928f050e760e6413582951122014c2558919037e411c058400b80160f2c001810d001603d40ab8053004a024c009800f8a7a028404f80a70a02279401a806f13da10f410f800f0b3500960018d1701b1000e001802d2206020c0054003801600b4001852701ea014c013802500a603d40168759125a) (ReplayFast.packedGroup 2 0xd0006003c002800b0002002404792150896005400383ad19c624f4488809118c9001e00483cb000a003400480010026023c00a800701820e443d08591003e1112003c00d0002001400180070022002c19c808f0896167c165918d1a9a242c48683970732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472487 : (runProg 6 (evenMask 217) (s2472487,get4 s2472487 0) p2472487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h58 h59 h61 h63 h64 h91 h96 h100 h105 h107 h122 h125 h127 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472487 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z4024,Z894,Z894⟩,(R u107 Z1786 107),Z2545⟩,⟨⟨(R u7 Z296 7),Z3633,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4154,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u71 Z1993 71),(R u100 Z2692 100)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3816,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1309,(R u107 Z2250 107),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z704 7),Z3933,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1506,Z2371,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z939 91),Z4045,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u100 Z1849 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1122 7),(R u100 Z2048 100),Z2753⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,(R u32 Z1386 32),(R u100 Z2266 100),Z2859⟩,⟨⟨(R u32 Z751 32),Z3958,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u91 Z1572 91),Z2412,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3522,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4084,Z977,Z977⟩,Z1905,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3749,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1170,Z2126,Z2771⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,Z1415,(R Z2302 u61 61),Z2907⟩,⟨⟨(R u1 Z808 1),Z3976,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1655 1),(R Z2459 u64 64),Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3570,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1028 u5 5),Z4135,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u70 Z1947 70),(R u100 Z2676 100)⟩,⟨⟨Z453,Z3780,Z453,Z453⟩,(R u57 Z1235 57),(R Z2169 u122 122),Z2796⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1482 32),Z2345,Z3096⟩,⟨⟨Z863,Z4002,Z863,Z863⟩,Z1724,Z2483,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3439,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z898,Z4028,Z898,Z898⟩,(R u100 Z1828 100),Z2553⟩,⟨⟨(R u71 Z302 71),Z3642,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u71 Z2002 71),Z2701⟩,⟨⟨Z527,Z3825,Z527,Z527⟩,(R (R Z1318 u89 89) u122 122),(R u107 (R u100 Z2254 100) 107),Z2833⟩,⟨⟨(R u71 Z720 71),Z3939,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1525,Z2379,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3498,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4054,Z952,Z952⟩,Z1860,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3710,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),Z2061,Z2757⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,Z1390,Z2276,(R Z2880 u64 64)⟩,⟨⟨Z769,Z3964,Z769,Z769⟩,(R u32 Z1593 32),(R u107 Z2421 107),Z3304⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3546,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z992,Z4088,Z992,Z992⟩,(R u6 Z1915 6),Z2648⟩,⟨⟨Z425,Z3757,Z425,Z425⟩,(R u32 Z1178 32),Z2135,Z2780⟩,⟨⟨(R u6 Z635 6),Z3897,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1427 u96 96),Z2329,Z2911⟩,⟨⟨(R u65 Z821 65),Z3982,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1679 65),Z2463,Z3331⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3596,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z4140,Z1041,Z1041⟩,Z1958,Z2680⟩,⟨⟨Z460,Z3786,Z460,Z460⟩,Z1271,(R u107 (R Z2218 u105 105) 107),Z2806⟩,⟨⟨(R u70 Z674 70),Z3921,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2353,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z871,Z4006,Z871,Z871⟩,(R u100 Z1733 100),Z2487,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4034,Z925,Z925⟩,(R u100 Z1835 100),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z310 71),Z3651,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),Z4165,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z2011,Z2713⟩,⟨⟨Z545,Z3829,Z545,Z545⟩,(R u91 Z1356 91),(R u107 (R u100 Z2258 100) 107),Z2839⟩,⟨⟨(R u71 Z727 71),Z3944,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R u63 Z2385 63),Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3508,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,Z4058,Z963,Z963⟩,Z1869,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z376 1),Z3725,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R u57 Z2081 57),Z2761⟩,⟨⟨Z587,Z3866,Z587,Z587⟩,(R u32 Z1394 32),Z2283,(R Z2884 u64 64)⟩,⟨⟨(R Z789 u96 96),Z3968,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 Z1610 32) u64 64),Z2437,(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3557,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z4117,Z1000,Z1000⟩,(R u6 Z1923 6),Z2654⟩,⟨⟨Z434,Z3762,Z434,Z434⟩,Z1196,(R Z2142 u58 58),Z2784⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1439,Z2335,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,Z1699,Z2470,Z3339⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3615,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4144,Z1057,Z1057⟩,(R u7 Z1971 7),Z2684⟩,⟨⟨Z469,Z3801,Z469,Z469⟩,Z1277,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2812⟩,⟨⟨Z686,Z3925,Z686,Z686⟩,Z1491,Z2358,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z876,Z4010,Z876,Z876⟩,Z1758,(R u57 Z2497 57),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z4041,Z931,Z931⟩,(R u100 Z1841 100),(R Z2567 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1110,(R Z2034 u36 36),(R Z2725 u61 61)⟩,⟨⟨Z552,Z3835,Z552,Z552⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2262,(R Z2854 u127 127)⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,(R u63 (R u32 Z1544 32) 63),(R u63 Z2398 63),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z4079,Z973,Z973⟩,(R Z1900 u69 69),Z2627⟩,⟨⟨(R u1 Z386 1),Z3735,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),Z2118,Z2766⟩,⟨⟨(R Z602 u5 5),Z3875,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1405 91),(R Z2297 u61 61),Z2895⟩,⟨⟨(R u1 Z800 1),Z3972,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1644 1),Z2448,Z3319⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3564,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4121,Z1004,Z1004⟩,(R u70 Z1938 70),Z2662⟩,⟨⟨Z443,Z3773,Z443,Z443⟩,(R u57 Z1223 57),(R (R Z2164 u105 105) u122 122),Z2791⟩,⟨⟨(R u6 Z653 6),Z3905,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),Z2340,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z854,Z3998,Z854,Z854⟩,(R Z1716 u36 36),Z2475,Z3353⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3620,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1067 6),Z4149,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u7 Z1977 7),Z2688⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3808,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R Z1292 u58 58),Z2239,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z695 7),Z3929,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1496 32),Z2366,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z884,Z4016,Z884,Z884⟩,(R u107 (R u100 Z1777 100) 107),(R u57 Z2505 57),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3433,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z4025,Z895,Z895⟩,(R u107 Z1789 107),Z2547⟩,⟨⟨(R u7 Z297 7),Z3635,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1076 6),Z4155,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u71 Z1994 71),(R u100 Z2693 100)⟩,⟨⟨(R u107 Z513 107),Z3817,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1312,(R u107 (R u100 Z2251 100) 107),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z706 7),Z3934,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,Z2372,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3489,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z942 91),Z4046,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u100 Z1850 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3701,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1124 7),(R u100 Z2049 100),Z2754⟩,⟨⟨Z569,Z3858,Z569,Z569⟩,(R u32 Z1387 32),(R u100 Z2267 100),Z2862⟩,⟨⟨(R u32 Z755 32),Z3961,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R Z1584 u96 96) u127 127),(R u107 Z2413 107),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3524,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z4085,Z982,Z982⟩,(R u6 Z1909 6),(R Z2645 u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3752,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1172 32),Z2128,Z2776⟩,⟨⟨(R Z627 u69 69),Z3881,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,(R u125 Z2305 125),Z2908⟩,⟨⟨(R u1 Z809 1),Z3979,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1661,(R Z2460 u64 64),Z3325⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1030 u5 5),Z4136,(R Z1030 u5 5),(R Z1030 u5 5)⟩,(R u70 Z1949 70),Z2677⟩,⟨⟨Z454,Z3782,Z454,Z454⟩,(R Z1237 u27 27),(R u107 Z2203 107),Z2797⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),Z2346,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z866,Z4003,Z866,Z866⟩,Z1727,Z2484,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z4029,Z902,Z902⟩,(R u100 Z1830 100),Z2554⟩,⟨⟨(R u71 Z303 71),Z3644,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u71 Z2003 71),Z2704⟩,⟨⟨Z537,Z3826,Z537,Z537⟩,(R (R Z1319 u89 89) u122 122),(R u107 Z2255 107),Z2835⟩,⟨⟨(R u71 Z721 71),Z3940,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1526,Z2380,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3500,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z956,Z4055,Z956,Z956⟩,Z1863,Z2594⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3712,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),(R u57 Z2070 57),Z2758⟩,⟨⟨Z578,Z3862,Z578,Z578⟩,Z1391,Z2278,(R Z2881 u64 64)⟩,⟨⟨Z772,Z3965,Z772,Z772⟩,(R u32 Z1595 32),(R Z2432 u127 127),Z3307⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3547,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z994,Z4114,Z994,Z994⟩,(R u6 Z1918 6),Z2649⟩,⟨⟨Z428,Z3758,Z428,Z428⟩,(R u32 Z1181 32),(R Z2138 u58 58),Z2781⟩,⟨⟨(R u6 Z638 6),Z3898,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2330,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),Z3983,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1687 u105 105) u113 113),Z2464,Z3333⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3598,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4141,Z1043,Z1043⟩,(R u7 Z1962 7),(R u100 Z2681 100)⟩,⟨⟨Z463,Z3787,Z463,Z463⟩,Z1272,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2807⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2355,(R Z3103 u123 123)⟩,⟨⟨Z872,Z4007,Z872,Z872⟩,Z1736,(R u57 Z2490 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z926 91),Z4037,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u100 Z1836 100),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),Z2019,(R Z2721 u61 61)⟩,⟨⟨Z548,Z3830,Z548,Z548⟩,(R u91 Z1365 91),(R u107 Z2259 107),Z2844⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1537 32),(R u63 Z2390 63),Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3509,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z964,Z4059,Z964,Z964⟩,(R Z1874 u5 5),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z377 1),Z3727,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u57 Z2083 57),Z2762⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,Z1395,Z2287,(R Z2885 u64 64)⟩,⟨⟨(R Z790 u96 96),Z3969,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R u32 Z1612 32) u64 64),Z2439,(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3559,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z4118,Z1001,Z1001⟩,(R u6 Z1924 6),Z2656⟩,⟨⟨Z437,Z3763,Z437,Z437⟩,Z1202,(R Z2143 u58 58),Z2785⟩,⟨⟨(R u6 Z648 6),Z3902,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),Z2336,Z3052⟩,⟨⟨Z847,Z3993,Z847,Z847⟩,Z1701,Z2471,Z3341⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3616,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z4145,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u7 Z1973 7),(R u100 Z2685 100)⟩,⟨⟨Z472,Z3803,Z472,Z472⟩,Z1283,Z2223,Z2813⟩,⟨⟨(R u7 Z688 7),Z3926,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1492 32),Z2359,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z878,Z4011,Z878,Z878⟩,(R (R Z1768 u36 36) u43 43),(R u57 Z2499 57),Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z933 91),Z4042,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u100 Z1846 100),Z2579⟩,⟨⟨Z315,Z3689,Z315,Z315⟩,(R u7 Z1113 7),(R u100 Z2042 100),(R Z2726 u61 61)⟩,⟨⟨Z553,Z3837,Z553,Z553⟩,(R (R u91 Z1373 91) u123 123),(R u100 Z2263 100),(R Z2856 u127 127)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,(R u63 Z1549 63),(R Z2404 u43 43),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z4081,Z974,Z974⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨Z391,Z3737,Z391,Z391⟩,(R u71 Z1156 71),Z2121,Z2767⟩,⟨⟨(R Z606 u5 5),Z3876,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 Z1409 91),(R Z2299 u61 61),Z2899⟩,⟨⟨(R u1 Z802 1),Z3973,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1647 1),Z2450,Z3320⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3566,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4132,Z1022,Z1022⟩,(R u70 Z1941 70),Z2665⟩,⟨⟨Z448,Z3775,Z448,Z448⟩,(R u57 Z1225 57),(R (R Z2166 u105 105) u122 122),Z2792⟩,⟨⟨Z656,Z3906,Z656,Z656⟩,(R Z1454 u61 61),Z2341,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z856,Z3999,Z856,Z856⟩,(R Z1719 u36 36),Z2477,Z3372⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3629,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1069 6),Z4150,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1978 7),(R u100 Z2689 100)⟩,⟨⟨(R u91 Z503 91),Z3810,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1293 u58 58),Z2242,Z2818⟩,⟨⟨(R u7 Z700 7),Z3930,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1497 32),Z2367,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z886,Z4018,Z886,Z886⟩,(R u100 Z1778 100),(R u57 Z2506 57),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z4026,Z896,Z896⟩,(R u100 Z1826 100),Z2548⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3639,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1077 6),Z4156,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u71 Z1997 71),Z2695⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3823,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R Z1316 u89 89),(R u107 Z2252 107),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,Z2374,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z947,Z4049,Z947,Z947⟩,(R u100 Z1851 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3707,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1126 7),Z2051,Z2755⟩,⟨⟨Z574,Z3859,Z574,Z574⟩,(R u32 Z1388 32),Z2268,Z2863⟩,⟨⟨(R u32 Z758 32),Z3962,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1589 32),(R u107 Z2415 107),Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3534,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z4086,Z986,Z986⟩,(R u6 Z1912 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z421,Z3754,Z421,Z421⟩,(R u32 Z1174 32),Z2130,Z2777⟩,⟨⟨(R Z628 u69 69),Z3895,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R u125 Z2316 125),Z2909⟩,⟨⟨(R u1 Z811 1),Z3980,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1670 65),(R Z2461 u64 64),Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3591,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z4137,Z1031,Z1031⟩,(R u70 Z1950 70),Z2678⟩,⟨⟨Z457,Z3783,Z457,Z457⟩,Z1269,(R u107 Z2214 107),Z2804⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),Z2348,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z868,Z4004,Z868,Z868⟩,(R u100 Z1730 100),Z2485,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z4030,Z905,Z905⟩,(R u100 Z1831 100),Z2557⟩,⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),Z4162,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u71 Z2004 71),Z2706⟩,⟨⟨Z540,Z3827,Z540,Z540⟩,(R (R Z1320 u89 89) u122 122),(R u107 Z2256 107),Z2836⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1531 u96 96),Z2381,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3501,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z957,Z4056,Z957,Z957⟩,Z1864,Z2595⟩,⟨⟨(R u1 Z370 1),Z3713,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R u57 Z2072 57),Z2759⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,(R u32 Z1392 32),Z2280,Z2882⟩,⟨⟨Z778,Z3966,Z778,Z778⟩,(R u32 Z1601 32),Z2435,(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3550,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z998,Z4115,Z998,Z998⟩,(R u6 Z1920 6),Z2651⟩,⟨⟨Z431,Z3759,Z431,Z431⟩,Z1186,(R Z2140 u58 58),Z2782⟩,⟨⟨(R u6 Z642 6),Z3899,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1429,Z2332,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),Z3984,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,Z2466,Z3335⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4142,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u7 Z1967 7),Z2682⟩,⟨⟨Z466,Z3789,Z466,Z466⟩,Z1274,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u63 Z2808 63)⟩,⟨⟨(R u70 Z677 70),Z3923,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2356,(R Z3104 u122 122)⟩,⟨⟨Z873,Z4008,Z873,Z873⟩,Z1744,(R u57 Z2493 57),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4039,Z928,Z928⟩,(R u100 Z1837 100),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),Z2025,(R Z2722 u61 61)⟩,⟨⟨Z550,Z3832,Z550,Z550⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u100 Z2260 100),Z2845⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 (R u32 Z1538 32) 63),(R u63 Z2392 63),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3510,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z970,Z4060,Z970,Z970⟩,(R Z1875 u5 5),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z382 1),Z3729,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),(R Z2086 u43 43),Z2764⟩,⟨⟨Z599,Z3873,Z599,Z599⟩,(R u91 Z1403 91),Z2289,Z2887⟩,⟨⟨(R u1 Z795 1),Z3970,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1613 32) u64 64),Z2440,Z3317⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3560,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z4119,Z1002,Z1002⟩,(R u6 Z1925 6),Z2658⟩,⟨⟨Z440,Z3764,Z440,Z440⟩,(R Z1210 u96 96),Z2158,Z2786⟩,⟨⟨(R u6 Z650 6),Z3903,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),Z2337,Z3072⟩,⟨⟨Z849,Z3994,Z849,Z849⟩,Z1710,Z2472,Z3351⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3617,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4147,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u7 Z1974 7),Z2686⟩,⟨⟨Z474,Z3805,Z474,Z474⟩,Z1286,Z2235,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z691 7),Z3927,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1493 32),Z2360,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z880,Z4012,Z880,Z880⟩,(R u107 (R u100 Z1774 100) 107),(R u57 Z2502 57),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z935 91),Z4043,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u100 Z1847 100),Z2580⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1118 7),(R u100 Z2043 100),(R u125 Z2728 125)⟩,⟨⟨Z554,Z3840,Z554,Z554⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u100 Z2264 100),(R Z2857 u127 127)⟩,⟨⟨(R u32 Z745 32),Z3952,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u63 Z1550 63),(R u107 Z2409 107),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z4082,Z975,Z975⟩,(R Z1902 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3742,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,Z2122,Z2768⟩,⟨⟨Z609,Z3877,Z609,Z609⟩,(R u91 Z1410 91),(R Z2300 u61 61),Z2901⟩,⟨⟨(R u1 Z804 1),Z3974,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1650 1),(R Z2456 u64 64),Z3321⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3568,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4133,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨Z450,Z3776,Z450,Z450⟩,(R u57 Z1226 57),(R (R Z2167 u105 105) u122 122),Z2793⟩,⟨⟨(R u70 Z661 70),Z3907,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1475 u89 89),Z2342,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z858,Z4000,Z858,Z858⟩,(R u100 Z1721 100),Z2479,Z3373⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3631,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1071 6),Z4151,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u71 Z1988 71),(R u100 Z2690 100)⟩,⟨⟨(R u91 Z506 91),Z3811,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1294 u58 58),(R (R Z2245 u36 36) u43 43),Z2819⟩,⟨⟨(R u7 Z701 7),Z3931,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1499,Z2368,Z3158⟩,⟨⟨Z889,Z4021,Z889,Z889⟩,(R u107 (R u100 Z1780 100) 107),Z2511,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z897,Z4027,Z897,Z897⟩,(R u100 Z1827 100),Z2551⟩,⟨⟨(R u71 Z301 71),Z3641,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1079,Z4158,Z1079,Z1079⟩,(R u71 Z2000 71),Z2700⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3824,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R (R Z1317 u89 89) u122 122),(R u107 Z2253 107),Z2829⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1514,Z2377,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4052,Z951,Z951⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3708,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1127 7),(R u100 Z2054 100),Z2756⟩,⟨⟨Z575,Z3860,Z575,Z575⟩,Z1389,(R u100 Z2269 100),Z2869⟩,⟨⟨Z761,Z3963,Z761,Z761⟩,(R u32 Z1590 32),(R u107 Z2419 107),Z3302⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,⟨Z991,Z4087,Z991,Z991⟩,(R u6 Z1914 6),Z2647⟩,⟨⟨Z424,Z3756,Z424,Z424⟩,Z1176,Z2132,Z2778⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,Z1421,(R Z2324 u105 105),Z2910⟩,⟨⟨Z814,Z3981,Z814,Z814⟩,(R u65 Z1673 65),Z2462,Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3593,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z4138,Z1037,Z1037⟩,(R u70 Z1951 70),(R u100 Z2679 100)⟩,⟨⟨Z459,Z3784,Z459,Z459⟩,Z1270,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2805⟩,⟨⟨(R u70 Z673 70),Z3918,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1485 32),Z2351,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z870,Z4005,Z870,Z870⟩,(R u100 Z1731 100),Z2486,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z919 u27 27),Z4032,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u100 Z1832 100),Z2560⟩,⟨⟨(R u71 Z309 71),Z3647,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),Z4163,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z2005,Z2707⟩,⟨⟨Z543,Z3828,Z543,Z543⟩,(R Z1321 u122 122),(R u107 (R u100 Z2257 100) 107),Z2838⟩,⟨⟨(R u71 Z726 71),Z3943,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1533 u96 96),Z2382,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3505,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z958,Z4057,Z958,Z958⟩,Z1866,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3715,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R u57 Z2074 57),Z2760⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,(R u32 Z1393 32),Z2281,(R Z2883 u64 64)⟩,⟨⟨(R Z786 u96 96),Z3967,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 Z1609 32) u64 64),Z2436,(R (R Z3313 u96 96) u127 127)⟩⟩,⟨⟨⟨Z188,Z3555,Z188,Z188⟩,⟨Z999,Z4116,Z999,Z999⟩,(R u6 Z1921 6),Z2652⟩,⟨⟨Z433,Z3760,Z433,Z433⟩,Z1193,(R Z2141 u58 58),Z2783⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1430,Z2334,(R u57 Z2928 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3987,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1698,Z2469,Z3337⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4143,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u7 Z1968 7),(R u100 Z2683 100)⟩,⟨⟨Z468,Z3792,Z468,Z468⟩,Z1275,(R (R u107 Z2221 107) u123 123),(R u63 Z2811 63)⟩,⟨⟨(R u70 Z679 70),Z3924,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2357,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z875,Z4009,Z875,Z875⟩,Z1746,(R u57 Z2496 57),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z929 91),Z4040,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u100 Z1839 100),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z313 71),Z3668,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),(R Z2033 u36 36),(R Z2724 u61 61)⟩,⟨⟨Z551,Z3833,Z551,Z551⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2261,(R Z2853 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 (R u32 Z1543 32) 63),(R u63 Z2396 63),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z4061,Z972,Z972⟩,Z1880,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z385 1),Z3733,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1153 71),Z2117,Z2765⟩,⟨⟨(R Z601 u5 5),Z3874,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1404 91),Z2291,Z2893⟩,⟨⟨(R u1 Z798 1),Z3971,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1640,Z2442,Z3318⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3563,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4120,Z1003,Z1003⟩,(R u70 Z1935 70),Z2660⟩,⟨⟨Z442,Z3771,Z442,Z442⟩,(R Z1213 u96 96),Z2161,Z2790⟩,⟨⟨(R u6 Z651 6),Z3904,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1452 u61 61),Z2339,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z850,Z3997,Z850,Z850⟩,(R Z1715 u36 36),Z2473,Z3352⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3619,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),Z4148,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u7 Z1976 7),(R u100 Z2687 100)⟩,⟨⟨(R Z495 u27 27),Z3806,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1291 u58 58),Z2236,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z694 7),Z3928,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1494 32),Z2361,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z882,Z4015,Z882,Z882⟩,(R u100 Z1775 100),(R u57 Z2503 57),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3483,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4044,Z937,Z937⟩,(R u100 Z1848 100),Z2586⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3692,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1120 7),Z2045,(R Z2749 u113 113)⟩,⟨⟨Z556,Z3841,Z556,Z556⟩,Z1375,Z2265,(R Z2858 u127 127)⟩,⟨⟨(R u32 Z749 32),Z3957,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u91 Z1571 91),Z2410,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3521,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4083,Z976,Z976⟩,(R Z1903 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3746,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1168 32),Z2124,Z2770⟩,⟨⟨Z612,Z3878,Z612,Z612⟩,(R u91 Z1411 91),(R Z2301 u61 61),Z2906⟩,⟨⟨(R u1 Z806 1),Z3975,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1653 1),(R Z2458 u64 64),Z3322⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3569,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4134,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨Z451,Z3778,Z451,Z451⟩,(R u57 Z1234 57),(R (R Z2168 u105 105) u122 122),Z2794⟩,⟨⟨(R u70 Z664 70),Z3908,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2343,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z860,Z4001,Z860,Z860⟩,(R u100 Z1722 100),Z2482,Z3375⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3632,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4153,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u71 Z1991 71),Z2691⟩,⟨⟨(R u107 Z507 107),Z3813,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1295 u58 58),(R (R Z2248 u36 36) u43 43),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z703 7),Z3932,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,Z2369,Z3178⟩,⟨⟨Z892,Z4023,Z892,Z892⟩,(R u107 Z1783 107),Z2541,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472487 ok2472487)
