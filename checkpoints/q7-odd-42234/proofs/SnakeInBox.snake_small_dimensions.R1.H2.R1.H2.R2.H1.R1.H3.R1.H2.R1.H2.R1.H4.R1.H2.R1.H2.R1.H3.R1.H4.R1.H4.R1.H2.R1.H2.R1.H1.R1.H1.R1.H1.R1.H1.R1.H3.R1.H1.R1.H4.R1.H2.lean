import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 10920688686960707141640) (lf 139654889193596) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98530627489893313900199942) (lf 131407143526567)) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 11879702697) (lf 14027432133) (lf 69826438291503)) (node (node (lf 118208171532435) (lf 17046683655) (lf 118208171532435) (lf 118208171532435)) (lf 12416622761) (lf 188022797295686) (lf 140754200232120)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 12819325087) (lf 995415378645057692) (lf 3244301))) (node (node (node (lf 565253) (lf 3211615) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 8486466157489704943750) (lf 132506789159081)) (node (node (lf 1543675923) (lf 14228168788) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 13893198023) (lf 140203773452495)) (node (node (lf 119307817394327) (lf 14630469649) (lf 119307817394327) (lf 119307817394327)) (lf 103916399583387) (lf 119311441764505) (lf 141304224653501)) (node (node (lf 2617548835) (lf 131954818023496) (lf 2617548835) (lf 2617548835)) (lf 17248526497) (lf 52232909938719) (lf 3408153))) (node (node (node (lf 79790579942186610048679940) (lf 3424615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11611234469) (lf 128107668971721) (lf 1071986469458690250)) (node (node (lf 46731190509587) (lf 17046741118) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163571364) (lf 132505178595529) (lf 132507192107241)) (node (node (lf 120407060603027) (lf 92369177608216) (lf 120407060603027) (lf 120407060603027)) (lf 11658617006051033448476) (lf 122610379350219) (lf 140754602934462)) (node (node (lf 55528357437477) (lf 15705227350) (lf 55528357437477) (lf 55528357437477)) (lf 13624729795) (lf 6376103969) (lf 3506473))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 129206509461699) (lf 132507057873069)) (node (node (lf 6641530511650192507012) (lf 14362001415) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 104465551376534) (lf 51132995510293) (lf 1859795)) (node (node (lf 12684861595) (lf 119858042454056) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 8389369947) (lf 3195139)) (node (node (lf 56628003266595) (lf 16912449636) (lf 56628003266595) (lf 56628003266595)) (lf 117111478853827) (lf 195720318328900) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 127007083520195) (lf 1071984270166999206)) (node (node (lf 1695919) (lf 1106053) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 15906480325) (lf 132507192090831)) (node (node (lf 1253401) (lf 11274616849) (lf 1253401) (lf 1253401)) (lf 136901614280873) (lf 119311441748167) (lf 1040509)) (node (node (lf 14966579355) (lf 12483067962) (lf 14966579355) (lf 14966579355)) (lf 17114325167) (lf 1826911) (lf 3162383))) (node (node (node (lf 1613957) (lf 3440993) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 1477224663142154308) (lf 1080992019110232232)) (node (node (lf 10403094675) (lf 819205) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 119309428007061) (lf 15435874321) (lf 119309428007061) (lf 119309428007061)) (lf 102816351084699) (lf 136903762026697) (lf 140754468831420)) (node (node (lf 15235063971) (lf 117661971955796) (lf 15235063971) (lf 15235063971)) (lf 855787295642878112) (lf 140202699612375) (lf 3244321))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 8560262138234951729288) (lf 1071985919098699946)) (node (node (lf 46732801155093) (lf 10200743943) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 1080978823360086160) (lf 141303419347177)) (node (node (lf 120409073901723) (lf 10201366552) (lf 120409073901723) (lf 120409073901723)) (lf 12685107357) (lf 121510733373595) (lf 141304359002353)) (node (node (lf 95119098552483) (lf 139652339056726) (lf 95119098552483) (lf 95119098552483)) (lf 15235375299) (lf 1585318752055590944) (lf 3309873))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 1053955576194228418) (lf 139104396091565)) (node (node (lf 1237015) (lf 819207) (lf 1237015) (lf 1237015)) (lf 66524279119897) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 14832378013) (lf 138549740404776) (lf 14832378013) (lf 14832378013)) (lf 1432179320012783646) (lf 8389369941) (lf 3416479)) (node (node (lf 127004935774371) (lf 136354877866086) (lf 127004935774371) (lf 127004935774371)) (lf 918844288368394372) (lf 1892455) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 118211393151171) (lf 136905372803303)) (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (lf 1482931) (lf 5436465223) (lf 132507192058031)) (node (node (lf 10330428900450345598996) (lf 12482723857) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622809) (lf 122609976533143) (lf 1040443)) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (lf 17248542909) (lf 6376087583) (lf 3293455))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 128106595147973) (lf 131407546245323)) (node (node (lf 12013723795) (lf 1916933) (lf 12013723795) (lf 12013723795)) (lf 1387141674136010772) (lf 5436465229) (lf 1974385)) (node (node (lf 7969822186296669536392) (lf 16107044881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 1117012018962530504) (lf 2089087)) (node (node (lf 12013887651) (lf 15705210964) (lf 12013887651) (lf 12013887651)) (lf 1153025970560958624) (lf 140202699579599) (lf 3195173))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (lf 15906349229) (lf 1486230763086635074) (lf 62129722662957)) (node (node (lf 117108257235091) (lf 12080021511) (lf 117108257235091) (lf 117108257235091)) (lf 12819308711) (lf 14295916739) (lf 141303419314353)) (node (node (lf 1286173) (lf 136349643374616) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 999920078253867210) (lf 17249067249)) (node (node (lf 774711505958748292) (lf 131956025983066) (lf 774711505958748292) (lf 774711505958748292)) (lf 46734412128323) (lf 193520221159456) (lf 3522869))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 16040583343) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 10256524826167014998022) (lf 1916935) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12416622745) (lf 121510330671253) (lf 25233924152)) (node (node (lf 1302559) (lf 119858847760436) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 121510733455565) (lf 3547567)) (node (node (lf 11745419427) (lf 16644915320) (lf 11745419427) (lf 11745419427)) (lf 1630279) (lf 1612349146650951718) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 7896134315035445444742) (lf 136904835915945)) (node (node (lf 1319057) (lf 12482723845) (lf 1319057) (lf 1319057)) (lf 1532083) (lf 14027448523) (lf 131407411994831)) (node (node (lf 88520954929301) (lf 14227767313) (lf 88520954929301) (lf 88520954929301)) (lf 105016045559979) (lf 999917878962077846) (lf 8389501021)) (node (node (lf 10625473221738958618640) (lf 119860189937736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17248542881) (lf 8523604047) (lf 3277077))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 128107668906183) (lf 131407411962059)) (node (node (lf 7748434236364146507923) (lf 16644087928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447573) (lf 7583965257) (lf 1657386792662171728)) (node (node (lf 32437673615379) (lf 16912449553) (lf 32437673615379) (lf 32437673615379)) (lf 33539064504349) (lf 1117012018828214424) (lf 141304358756543)) (node (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 1144036915530088606) (lf 3309863))) (node (node (node (lf 630829) (lf 3457393) (lf 630829) (lf 630829)) (lf 7449485359) (lf 120410282221763) (lf 68726792429613)) (node (node (lf 99516339658901) (lf 13422362631) (lf 99516339658901) (lf 99516339658901)) (lf 104465954128038) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 12685058205) (lf 999919527894007962) (lf 17249018097)) (node (node (lf 1368103) (lf 15435874404) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 15772442819) (lf 3277119))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 14027432139) (lf 62129856897103)) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (lf 2039993) (lf 990909030104334484) (lf 141303956054201)) (node (node (lf 6375596055) (lf 131953475846196) (lf 6375596055) (lf 6375596055)) (lf 2089151) (lf 139103053766813) (lf 3227913)) (node (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630151028807) (lf 131407277777095) (lf 3457353))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920724715757726105608) (lf 98531217785703672605851654) (lf 127008828350631)) (node (node (lf 1695879) (lf 3441023) (lf 1695879) (lf 1695879)) (lf 132503030849705) (lf 14832771277) (lf 13503584177088541343790)) (node (node (lf 14429642899) (lf 17046757502) (lf 14429642899) (lf 14429642899)) (lf 12416622745) (lf 188022797295638) (lf 136904768684216)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 17114325179) (lf 1135028616763703452) (lf 3260685))) (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 1646665) (lf 136904835670185)) (node (node (lf 1812127763) (lf 14362386518) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 14966972619) (lf 140203773452463)) (node (node (lf 119307817394325) (lf 14630920282) (lf 119307817394325) (lf 119307817394325)) (lf 105015911276715) (lf 136903762043081) (lf 141304224522429)) (node (node (lf 1306066984232058915) (lf 136352864600136) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 17248493745) (lf 69825364418639) (lf 3424537))) (node (node (node (lf 79791760533807327459983364) (lf 3457383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992683) (lf 8560262142083443769540) (lf 1071986469458690218)) (node (node (lf 46732801122323) (lf 1187847) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 120409073885339) (lf 98966247473176) (lf 120409073885339) (lf 120409073885339)) (lf 11658900734477227884572) (lf 122610379350171) (lf 1153061708313116862)) (node (node (lf 55528894308389) (lf 131955757547606) (lf 55528894308389) (lf 55528894308389)) (lf 14161600707) (lf 6376005665) (lf 3522857))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 7822122132367603810436) (lf 14362402902) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515577) (lf 186923151433796) (lf 1859763)) (node (node (lf 14832345243) (lf 15704850472) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 6241869853) (lf 3219847)) (node (node (lf 10846892702916925472774) (lf 17046683748) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 117111747289283) (lf 195720318328868) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 118211393167559) (lf 1044962122311188646)) (node (node (lf 927837191354318982) (lf 1187845) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 15906611405) (lf 132507192090799)) (node (node (lf 18143619768341) (lf 11275477032) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280857) (lf 119311441748119) (lf 1024091)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 17114325151) (lf 6376087639) (lf 3211535))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 1477220814650114056) (lf 1117020816129196200)) (node (node (lf 12013707411) (lf 1089636) (lf 12013707411) (lf 12013707411)) (lf 1387141674337476644) (lf 16040845519) (lf 9372026984762365821102)) (node (node (lf 6789122479188201341064) (lf 15436226662) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221098) (lf 119311307448473) (lf 140754468700348)) (node (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (lf 1153025970829459632) (lf 122610245099679) (lf 3277089))) (node (node (node (lf 7379382255801213173892) (lf 3309933) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 46732801187861) (lf 10201653272) (lf 46732801187861) (lf 46732801187861)) (lf 12819308723) (lf 1080978823225868432) (lf 132507057856721)) (node (node (lf 120409073868947) (lf 126454038577176) (lf 120409073868947) (lf 120409073868947)) (lf 16980091067) (lf 122610245066907) (lf 17249067261)) (node (node (lf 99517145063587) (lf 14630551642) (lf 99517145063587) (lf 99517145063587)) (lf 8338874188302428700867) (lf 193520355475488) (lf 3391797))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 1679437) (lf 1135039063399416012)) (node (node (lf 47830433718291) (lf 1106020) (lf 47830433718291) (lf 47830433718291)) (lf 66524279021593) (lf 121510599237829) (lf 3080313)) (node (node (lf 12684861589) (lf 139649252048936) (lf 12684861589) (lf 12684861589)) (lf 11732696719070832476190) (lf 6241820701) (lf 3449251)) (node (node (lf 11745435815) (lf 138553901154406) (lf 11745435815) (lf 11745435815)) (lf 954873085387358340) (lf 196819964190790) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 127007486173379) (lf 132506789404873)) (node (node (lf 401425) (lf 11275378728) (lf 401425) (lf 401425)) (lf 12550840499) (lf 6376005711) (lf 140203907735759)) (node (node (lf 10330428896601853558792) (lf 12483436602) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614182553) (lf 999917878962176198) (lf 745531)) (node (node (lf 2214846493) (lf 138550948364346) (lf 2214846493) (lf 2214846493)) (lf 12819308721) (lf 6376054863) (lf 3522835))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (lf 1417261) (lf 110514274869385) (lf 131407546245291)) (node (node (lf 14161207443) (lf 1917061) (lf 14161207443) (lf 14161207443)) (lf 11363464596172608667668) (lf 5436465225) (lf 62129856946257)) (node (node (lf 7969822190145161576584) (lf 16107315312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855786745484361882) (lf 977398781112287384) (lf 1720444884026638398)) (node (node (lf 15235113123) (lf 131955623329876) (lf 15235113123) (lf 15235113123)) (lf 1153024871049330848) (lf 140202699579551) (lf 3227941))) (node (node (node (lf 630801) (lf 3375473) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 1486237360290627659) (lf 68727060930637)) (node (node (lf 99516339626131) (lf 12080701492) (lf 99516339626131) (lf 99516339626131)) (lf 12819308695) (lf 14295916691) (lf 132506789224625)) (node (node (lf 2214830101) (lf 138548666662936) (lf 2214830101) (lf 2214830101)) (lf 139100906021037) (lf 999920078253867162) (lf 141304224751857)) (node (node (lf 810740302977712260) (lf 136354072559706) (lf 810740302977712260) (lf 810740302977712260)) (lf 55530505150531) (lf 15772475619) (lf 3277117))) (node (node (node (lf 385041) (lf 3342715) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 6241755205) (lf 1135039063399170220)) (node (node (lf 10256777031044682629126) (lf 1917063) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711622837) (lf 990910679573217476) (lf 25233924152)) (node (node (lf 2214846487) (lf 12080414772) (lf 2214846487) (lf 2214846487)) (lf 17114325179) (lf 139103053766869) (lf 3383707)) (node (node (lf 127005338427555) (lf 16913350780) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 131407277777123) (lf 3375433)))) (node (node (node (node (lf 73733) (lf 3490135) (lf 73733) (lf 73733)) (lf 8560118009301034107016) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 1450129) (lf 12483338298) (lf 1450129) (lf 1450129)) (lf 1466531) (lf 14027448519) (lf 131407411994799)) (node (node (lf 84122774184073) (lf 14228267092) (lf 84122774184073) (lf 84122774184073)) (lf 105016045559963) (lf 999917328870719638) (lf 8389500989)) (node (node (lf 10805829785) (lf 13422592072) (lf 10805829785) (lf 10805829785)) (lf 17248526521) (lf 8523603999) (lf 3211543))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 128107132035269) (lf 131407411962027)) (node (node (lf 1220629) (lf 16912449541) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 101553901283135817486237712) (lf 1657386792662171696)) (node (node (lf 102815008792731) (lf 16912621692) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 1794139) (lf 140203773386943)) (node (node (lf 55528088969251) (lf 119861129461846) (lf 55528088969251) (lf 55528088969251)) (lf 13624713411) (lf 1144036915530023070) (lf 3408169))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243495) (lf 129206375243971) (lf 13429788193594314162220)) (node (node (lf 117108525703317) (lf 13422878792) (lf 117108525703317) (lf 117108525703317)) (lf 104465954128022) (lf 14698569923) (lf 9445818464107209818288)) (node (node (lf 6241624093) (lf 109962437656616) (lf 6241624093) (lf 6241624093)) (lf 16980091061) (lf 1810525) (lf 1157564759124410608)) (node (node (lf 25841275035683) (lf 1917028) (lf 25841275035683) (lf 25841275035683)) (lf 55531042086981) (lf 15772442787) (lf 3350935))) (node (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 13758980293) (lf 62129856897071)) (node (node (lf 10671562903) (lf 16644104312) (lf 10671562903) (lf 10671562903)) (lf 12416524441) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 17114325167) (lf 139103053717709) (lf 3326217)) (node (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 131407277777063) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (lf 10920724719606218145800) (lf 113812943986883) (lf 131407143297191)) (node (node (lf 1433759) (lf 1105925) (lf 1433759) (lf 1433759)) (lf 16174686383) (lf 15906513101) (lf 132507192090855)) (node (node (lf 14429708439) (lf 10200743953) (lf 14429708439) (lf 14429708439)) (lf 16711622837) (lf 188022327394326) (lf 1153058409375531192)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 1135028616763637916) (lf 3293453))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 44535120453701) (lf 1117024664621465800)) (node (node (lf 1234000593027235859) (lf 14630469637) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 33538930286629) (lf 16040714443) (lf 9372026984762366017742)) (node (node (lf 101715094446217) (lf 819217) (lf 101715094446217) (lf 101715094446217)) (lf 105015911276699) (lf 119311441666201) (lf 139104127525053)) (node (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 17248493729) (lf 105785658223678075989245982) (lf 3490073))) (node (node (node (lf 79791760605864921497911300) (lf 3506535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218155) (lf 7969930299079227113608) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 1105937) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 941365585509941392) (lf 141303419363561)) (node (node (lf 102815008776339) (lf 102264782405656) (lf 102815008776339) (lf 102815008776339)) (lf 12685107381) (lf 121510733439179) (lf 140203706269886)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 15235342531) (lf 6241787937) (lf 3178801))) (node (node (node (lf 1417349) (lf 3424633) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 129207314768067) (lf 139104127639725)) (node (node (lf 7822230220957683957892) (lf 14630469639) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638497305) (lf 186923151433748) (lf 1728691)) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (lf 9298010295745849426076) (lf 51133398294557) (lf 3227907)) (node (node (lf 96218610196643) (lf 15705358438) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 195719848296484) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 1089553) (lf 1187857) (lf 1187857)) (lf 16174686377) (lf 8707854109071898132676) (lf 140203907735783)) (node (node (lf 18143619768329) (lf 12080021521) (lf 18143619768329) (lf 18143619768329)) (lf 12416524441) (lf 122610110881991) (lf 1024059)) (node (node (lf 14966579351) (lf 15704997946) (lf 14966579351) (lf 14966579351)) (lf 12819341489) (lf 6376087631) (lf 3244303))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 1477224663142154248) (lf 1117024664621220008)) (node (node (lf 14161191059) (lf 15435874309) (lf 14161191059) (lf 14161191059)) (lf 1387141674337476628) (lf 8781650092566125297862) (lf 9372026984762097385646)) (node (node (lf 7969714099905612644488) (lf 1916945) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844221082) (lf 136903762026649) (lf 139104060407996)) (node (node (lf 12013854883) (lf 14227898452) (lf 12013854883) (lf 12013854883)) (lf 1153025970829459616) (lf 140202699612367) (lf 3359011))) (node (node (node (lf 7379454313395251101828) (lf 3342701) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 8560262142083443753096) (lf 68727060930661)) (node (node (lf 83418980840616371454885892) (lf 11274616839) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416606375) (lf 14430150867) (lf 132507057856689)) (node (node (lf 837756402579759250) (lf 15704719384) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 122610245001371) (lf 141304358969585)) (node (node (lf 99517413499043) (lf 126458467762266) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 1585318752055590944) (lf 3473717))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 5436448843) (lf 1135039063399415980)) (node (node (lf 47830836387863) (lf 15435874311) (lf 47830836387863) (lf 47830836387863)) (lf 1515701) (lf 121510599237781) (lf 25233924152)) (node (node (lf 14832345237) (lf 102266661453876) (lf 14832345237) (lf 14832345237)) (lf 1564859) (lf 8389369933) (lf 3482023)) (node (node (lf 127005338443943) (lf 139653412798566) (lf 127005338443943) (lf 127005338443943)) (lf 954875284410613892) (lf 196819964190758) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 127008023044291) (lf 132506789404841)) (node (node (lf 663569) (lf 12080021509) (lf 663569) (lf 663569)) (lf 12148170915) (lf 6375989319) (lf 140203907735727)) (node (node (lf 10330428900450345598984) (lf 13422362641) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1531963) (lf 999917878962176150) (lf 1702429936700833850)) (node (node (lf 2214846489) (lf 139650460008506) (lf 2214846489) (lf 2214846489)) (lf 17248542905) (lf 8523604055) (lf 3178773))) (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 128107132035271) (lf 130307900334283)) (node (node (lf 12013756563) (lf 16107044869) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 7583965263) (lf 62129856716849)) (node (node (lf 7969822190145161560200) (lf 16643981329) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 1117012018962530456) (lf 141304358887647)) (node (node (lf 8338730055520019054755) (lf 136353669906516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4765294659) (lf 1144036915530088654) (lf 3162407))) (node (node (node (lf 368669) (lf 3408241) (lf 368669) (lf 368669)) (lf 1433647) (lf 120410416455883) (lf 68727060930605)) (node (node (lf 117108525670547) (lf 12482723847) (lf 117108525670547) (lf 117108525670547)) (lf 12819259543) (lf 14698602707) (lf 9445818464107210014928)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (lf 139100906021021) (lf 999920078253801626) (lf 17249050873)) (node (node (lf 810742502000967812) (lf 138553095848026) (lf 810742502000967812) (lf 810742502000967812)) (lf 55531042021443) (lf 15504007363) (lf 3309885))) (node (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (lf 1450033) (lf 7315497029) (lf 1957999)) (node (node (lf 87421443301523) (lf 16107044871) (lf 87421443301523) (lf 87421443301523)) (lf 1515689) (lf 990910679573217428) (lf 141303956185305)) (node (node (lf 6375612447) (lf 126455917625396) (lf 6375612447) (lf 6375612447)) (lf 1564847) (lf 121510733455517) (lf 3178761)) (node (node (lf 15503515811) (lf 17047568510) (lf 15503515811) (lf 15503515811)) (lf 56629748359235) (lf 128108608643271) (lf 3408201)))) (node (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 8486466154191170060422) (lf 136905372803273)) (node (node (lf 1712273) (lf 13422862408) (lf 1712273) (lf 1712273)) (lf 1466515) (lf 14966989007) (lf 140203773485263)) (node (node (lf 101715094462613) (lf 14362001425) (lf 101715094462613) (lf 101715094462613)) (lf 103916399648939) (lf 119311441764553) (lf 1711436585126035516)) (node (node (lf 10805813401) (lf 126457259802696) (lf 10805813401) (lf 10805813401)) (lf 12685025441) (lf 52232909938767) (lf 3277079))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 128107668906181) (lf 131407411765419)) (node (node (lf 29138736029715) (lf 16912523388) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 114912858317001) (lf 1657386792661942320)) (node (node (lf 120407194837147) (lf 17046683665) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 12765570287955624935450) (lf 140754603065566)) (node (node (lf 55528894275619) (lf 14362116182) (lf 55528894275619) (lf 55528894275619)) (lf 14161584323) (lf 1144036915261587614) (lf 3424553))) (node (node (node (lf 1286289) (lf 3506545) (lf 1286289) (lf 1286289)) (lf 7449468967) (lf 129207314784459) (lf 139104396091627)) (node (node (lf 117110136316053) (lf 14227767303) (lf 117110136316053) (lf 117110136316053)) (lf 101167016493206) (lf 14698569875) (lf 9445818464106941382832)) (node (node (lf 10805813403) (lf 116559507521576) (lf 10805813403) (lf 10805813403)) (lf 16980091053) (lf 6241869909) (lf 3162371)) (node (node (lf 56627600613411) (lf 16107044964) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 1053968771877191842) (lf 3547567))) (node (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (lf 11879702701) (lf 14832738507) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 16912449543) (lf 118208171548823) (lf 118208171548823)) (lf 16711622825) (lf 1761367) (lf 140754200363224)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 17114325151) (lf 139103053717661) (lf 3178765)) (node (node (lf 26940786663461) (lf 138555109113976) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883331) (lf 128108608413863) (lf 3539273))))) (node (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (lf 10920724719606218129416) (lf 118210990497987) (lf 1071984270166999238)) (node (node (lf 1695903) (lf 1089543) (lf 1695903) (lf 1695903)) (lf 11879686313) (lf 14832738501) (lf 140203907735787)) (node (node (lf 7895918115861830975622) (lf 10201735192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973658265) (lf 1540282755446259734) (lf 1153058409375531192)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 1135028616360984732) (lf 3326221))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 40136939708425) (lf 1117024664621465768)) (node (node (lf 10134659219) (lf 14630821978) (lf 10134659219) (lf 10134659219)) (lf 31339638464533) (lf 14966972615) (lf 9372026984762366017710)) (node (node (lf 119307280490633) (lf 1187940) (lf 119307280490633) (lf 119307280490633)) (lf 105015911211163) (lf 136903762043033) (lf 140754468831452)) (node (node (lf 11476967587) (lf 139651399532616) (lf 11476967587) (lf 11476967587)) (lf 17248428193) (lf 122610245099727) (lf 3522841))) (node (node (node (lf 110512261243017) (lf 3539303) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 8560226109437932765320) (lf 1062978719843958954)) (node (node (lf 46731190542357) (lf 1187975) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 1080978823360118928) (lf 132507192074417)) (node (node (lf 120407194820755) (lf 119856968712216) (lf 120407194820755) (lf 120407194820755)) (lf 12685107373) (lf 121510733439131) (lf 141304359002361)) (node (node (lf 88253503491431971867082756) (lf 138552827412566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14161633475) (lf 193520355475536) (lf 3211569))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 981897982156300482) (lf 139104396091597)) (node (node (lf 7822230220957885309060) (lf 14630838362) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279119913) (lf 186922681532436) (lf 15168323762)) (node (node (lf 12684894365) (lf 136350717116456) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 6241820749) (lf 3326211)) (node (node (lf 11342766243) (lf 131956831289446) (lf 11342766243) (lf 11342766243)) (lf 7822338331541218279556) (lf 1603340847750348836) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 127008023060679) (lf 1071983720075411622)) (node (node (lf 139273) (lf 1187973) (lf 139273) (lf 139273)) (lf 8855234388183685070992) (lf 1695823) (lf 132507192058063)) (node (node (lf 31338296188937) (lf 12080783412) (lf 31338296188937) (lf 31338296188937)) (lf 16711622825) (lf 122610110881943) (lf 1040475)) (node (node (lf 14966841503) (lf 131953878499386) (lf 14966841503) (lf 14966841503)) (lf 12819341473) (lf 8523604059) (lf 3260687))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 1477224663142137864) (lf 131407546245347)) (node (node (lf 10403111059) (lf 15436128358) (lf 10403111059) (lf 10403111059)) (lf 1387139475112755220) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 7969822190145161576596) (lf 1917073) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855787295844155546) (lf 136903761928345) (lf 1153060608667254972)) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (lf 1153025970829394080) (lf 140202699612319) (lf 3178789))) (node (node (node (lf 237585) (lf 3211631) (lf 237585) (lf 237585)) (lf 15906218149) (lf 1663051) (lf 62129722662989)) (node (node (lf 99516071190675) (lf 11275395112) (lf 99516071190675) (lf 99516071190675)) (lf 12416606359) (lf 14698586323) (lf 141303419347153)) (node (node (lf 981871590655615122) (lf 131951596797976) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 120410684874907) (lf 17249067257)) (node (node (lf 99517413531813) (lf 15705260122) (lf 99517413531813) (lf 99517413531813)) (lf 55530236715075) (lf 193520355377184) (lf 3506485))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 5436448837) (lf 1080994218401956012)) (node (node (lf 47830836371475) (lf 15436144742) (lf 47830836371475) (lf 47830836371475)) (lf 12416622761) (lf 119311307415701) (lf 25233924152)) (node (node (lf 14832607389) (lf 109963242962996) (lf 14832607389) (lf 14832607389)) (lf 12819325103) (lf 8389369885) (lf 3514795)) (node (node (lf 15503532199) (lf 16108044400) (lf 15503532199) (lf 15503532199)) (lf 954875284611965060) (lf 196819494158374) (lf 3260743)))) (node (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 1187977) (lf 12080685108) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 7449862223) (lf 140203773485287)) (node (node (lf 10330428900450345582600) (lf 13422960712) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4094124075) (lf 972895731106496662) (lf 2072701)) (node (node (lf 2214830105) (lf 117661166649416) (lf 2214830105) (lf 2214830105)) (lf 17248542897) (lf 6376054815) (lf 3195157))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 114912455614601) (lf 130307900137643)) (node (node (lf 14161240211) (lf 16107217008) (lf 14161240211) (lf 14161240211)) (lf 103915996995733) (lf 7583965261) (lf 62129722499121)) (node (node (lf 1269787) (lf 16644186232) (lf 1269787) (lf 1269787)) (lf 33539064504365) (lf 1117012018962432152) (lf 141304358887615)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 1450199766641705027) (lf 1004422578034032798) (lf 3211559))) (node (node (node (lf 630813) (lf 3441009) (lf 630813) (lf 630813)) (lf 3288719399) (lf 129206509478091) (lf 68726792429645)) (node (node (lf 117110136283283) (lf 12483354682) (lf 117110136283283) (lf 117110136283283)) (lf 12819161239) (lf 14430134467) (lf 9445818464107210014896)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 12685058221) (lf 990912328639266970) (lf 17249050865)) (node (node (lf 810742502202318980) (lf 139652607492186) (lf 810742502202318980) (lf 810742502202318980)) (lf 55530505183301) (lf 15504007331) (lf 3211583))) (node (node (node (lf 9961593105864873607174) (lf 3391869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 7315628109) (lf 69826572574823)) (node (node (lf 10268893331) (lf 16107233392) (lf 10268893331) (lf 10268893331)) (lf 1515673) (lf 972894631594852500) (lf 141303956185273)) (node (node (lf 4228112407) (lf 15704948788) (lf 4228112407) (lf 4228112407)) (lf 1564831) (lf 139103053766861) (lf 3211529)) (node (node (lf 15503581351) (lf 136355548954736) (lf 15503581351) (lf 15503581351)) (lf 47834058006599) (lf 128108608643239) (lf 3424585)))) (node (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 8486466157489772093574) (lf 136905372803241)) (node (node (lf 1204243) (lf 14227767301) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 16040730831) (lf 140203773485231)) (node (node (lf 119307280507029) (lf 14362484822) (lf 119307280507029) (lf 119307280507029)) (lf 103916399648923) (lf 136903762043093) (lf 141304224653533)) (node (node (lf 725166411895472272) (lf 15705112648) (lf 725166411895472272) (lf 725166411895472272)) (lf 17248526513) (lf 69825364451415) (lf 3326231))) (node (node (node (lf 40134926082057) (lf 3408231) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 128106595131529) (lf 129207851638955)) (node (node (lf 46730922074131) (lf 17046683653) (lf 46730922074131) (lf 46730922074131)) (lf 6936804533563976614036) (lf 132505178595533) (lf 1657386792527724592)) (node (node (lf 102814874558611) (lf 17046839422) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 122610379350227) (lf 140754603065534)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 15235326147) (lf 6376104017) (lf 3457321))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 117110136348821) (lf 14228185172) (lf 117110136348821) (lf 117110136348821)) (lf 104465954029718) (lf 1744981) (lf 9445818463007429755056)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 16980091037) (lf 6241869901) (lf 3187075)) (node (node (lf 56628003282983) (lf 16643981412) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342723) (lf 59930162274341) (lf 3490115))) (node (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 15906480331) (lf 69826438291535)) (node (node (lf 14429659287) (lf 16912539772) (lf 14429659287) (lf 14429659287)) (lf 16711622809) (lf 52232641372183) (lf 140754200363192)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 12819325103) (lf 1135028616763703500) (lf 3195149)) (node (node (lf 10920724719606218145828) (lf 139654620758136) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56630687948871) (lf 131407143526599) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ff617e82dc97f70cd43964bf986121bfa5fbcb8d0bc52fd604d809705c62e9a5f9ca650bc52fc60fa860e97df07d43054bed88d215625f5c7490e512fa63a4872697cf17743734be585e60a441604be389721ae25f0c4b90d7d2f2604d809717912f7e1fd85ee97bb026c04b81ef04252f6e1d7834b12252f6617683b297af0b8c3774bd587ae17821f9c3cf07e610aa5e9c3cd09f12f46325872c979f0a5414b8016979b1d1c3934bcb8a46147c48b83d912351d8643887608f171e2c03b4a2387f612e4429c6b910a622045114bc985fa086a5e3c09b01322ec25e2c0c505591df63be805a976f16242c78bb697870db41d44bc186e60eba5dfc52f120e2ef606484e49777186c175890a97730f642f04bb78aa2248a3afcacf0bc11d763af875c976b0fec2804bb38dd603244358ad309c92ec61bc83b0975f111c48b4ba387b2178456684e295ff135457f43c78dce0f1c5d185450e4d1ffe43787fe975b0eec23d83ec9757133c2a94af78eae2ea456c866715ed2ea639587290afa2d025d3c1ef04312b661af8ad88d231a440f98608974b0bd416c4ba394e2119a5d0c73d0e820df453e4b9f890e0fb25cec05f00c2027433886de97372e5c3348667147201bc5ccc35f0e552e5e393872906ba28e25cac4d50ab2154428d80af0af2053251cc5791471130634984c10db92e4e1bc874097230d6c1614ae98a422ba258ec16909162c725c7c28d07552e3653286ea97171da441385ca9713072c0f28216970f079c16e4b8590161da45c1c8630dd52e0658886ea96ff216c3fc4b7d839e2dee14882c48edb1fe43b68b7990d21baa5bbc40b0a312dd60fa82dc96e7162c2e546038c06146a5b8cac710c51dbe3b7883896df0bfc3804b6d86161c0244fc30b0dfd20de44f8aed101e1db441b8b5296d71a1c53d4b6990ce205a5b3c88110252d96546883096c701dc1b487d98f1e21443ec4b6187f617aa5afc4cf0dcd2d762b9872c960b0c045824b5b85260d141604b5986020a341d44b578972173a5aac6e30c852d4e5a188a896a3202c43c8826969f0ee420d46038c061b9a5a6c2f90e052d2e179870296930d443964b4782960cca3e1c35b0e551dc63b887c28f7b219c3de4b45959e2a2a5a1c021003e17925a0c66716392cfe1bc8ae69427284c4064b3d8cee17aa59dc6770bd92c0e1b68b02967307bc3044a558532295259bc87f166b1dcc43086ea966716c4598c6a10e792cbe2078606965b07bc56a4b2b84da022a594c76b10512c9e1f885ea8f4b1e94592c76f10d61bba591c3050e012c8643c87ca963f21e44194b1d8cd201ba58dc6ef022e2c664358b17905e1e9258ac61d0df92c4e1f284f296231dac4324b0f8c462b12586c55b066a1caa585c29306592c2632685e2960f0a6416d839b06592c1614683b096070a6416d4b0185220bcc16d47bf8eda1efa57fc5a708c6156257ec34b14912bee30c8af9861e1bfa57bc57b0e4d2bd64318af390f221da578c51f0e052bbe28f870095db008400e84e695d70c1437f4ae9899a145a573c29105da0b6a572caa504052b8e2d5851a95c32a5c1554adf88ca15623e8c7710fa12b76405876915b7218c3774ad986ba01ba56bc6f110c621e43e582ae95ab0a4417782dc95a71dbc4084ad18eaa1c02567c4e7159b20dc42d880e95970abc408882f0f9d2b263fa8ac790f2202a562c3090e051f3652987cc9587220443f4ac18bd62afe5468860957b29943784abb90ca219c42b4ab98b52146a55bc7f910b621a255ac29d0536005a559c75515630be437f4aaf8ee621843784aad8c962aae3a5872695530be43804aa7881e2a62552caa50f7d1fee3b787fa954b1db443486f095470ffc28084970bd52a8618287590dfd2a7e207860a953b217c3f6459d8b3a0ffc2804a9b85da2a5254cc4cd0a3a145a54bc6f114c7298c3e54a9586b60eca549c29105e60b72548c74b06b61ca2547c33b05552a36440883c95170f642f24a8986ae01ba538c47d14e12a1e266851f0a2929f62548a7c950b1a8c254808a950708b43244a8183d218643054a7f8d0a192253ec271011529ee3a6873c94f3175c00b4a7788ca08b400b4a7588fe09140374a7388fe155a538c47f0e4d29be372831f0aa529b610e832e94d7138c1f883cd079529a63498a678e921cf2532c83314c721e44314a6190b6210a52fc3870b661d1252ec4d30dcd296e196818f0aa529660a5855294af0dc41964a5587060cb2529c76d106d29461ec84e2949f140c2728a419482204a526c48b0c81292e1c1874494930a6419646338c661cd43944a478ba61b9a522c6870e7d290e06184e494831dcc4044a3f8ee628f64098500944b000c0e28a249477137426d8016947315dc0374a3786aa288251ac29f0542005a519c6430c92094423f806e94630e0c1954a2f85320caa516c69f0d3a022a3c5c78b0eff016c3b1c7630efd1d763ae8002945717642328646945317642ed8016944f000c512c05b0eba21bc3be48038f1221bc4014a23907a17aa510c6650cc601ba50fc4630b5a154250ec293068a0cb2504c6e31411286e2028a1988be0f2a50bc00300ee1d84438878a942b1e2c03b4a138ed621ea508c3bf07761902507c2fb0265283626b84d9002d282e07f8516941307bc3054a0783960b12502c0dd09ed280e0a6800500dd) (ReplayFast.packedGroup 6 0x245a3e5c2cf0f9624bc5e3c6870e891f2e62e82cf00f601e402f805d0e8a0a64195832d178e053c60680110f961b9a5e3c54702962f1c3734c7395ea1c72636c6e508ca28ac194855898bb0b3c463806100ba223c3918c5d0dca28d418f85850ab211944974c5d8e460b3c03e806100ba1d442c38585099e3172635c64d0bc131763a286e7178e004c0a58559066618f42344bc780fa01ec463888f14f228a435447cb8c7608c23b9c0e90a0d1dae3268926859f31741678769926e0f1e3a7809b01320de417c83b0859f31b449d8c5d059e01e44638769078e2cfc08380af06f2287463c43c78ed231cc49983c70b12156c04c809701ba0c0c09a852b18d51da662e855b18da1bac4318769178e21943b588290f9621843b98813059e247c2c4807d00f216dc2e585431276243c386891318f60bdc4838a55066a140c08582ac98f70de404d809900be01741d88c7b07512f1e37588610ee6204c63682cf123e31742c4809b013201f403c805f00ba0b8c5e387390b6e0ea42a18c7b86ca2c1c074850298e731743a88c7298f31c344894c7398e6317263bc3830e7d31d65b3882498e70de4637873e98e3192c36d8c6f8d0e24ba636c2cf078e01f403c85730b6d31ae61e891690eb2a3443a4c698d5a1902633c3350751319649d8c638e1224fa167c2cf18bb24fc62e8c5e98c3040c60c4c5f8e1224ea62ec3c700fa01e42b985ba859f017403085a90b0a0b3c6144c57802e29e4628c29b0dcd0b3e1e3855b0b123144499805d00c216a42c28c57126e30f448b84cd05c6317417a8c5f1532040c16786e714f2189a62fc40f0c4d317662889330ab60f1c02e80610b52161462b89370b12027404b851d089a112c1e683f1081e249c49586ed10c2218c43287730ed21dac41e8833105217ac2f086b30b8d2a0e2ed8a8298b71d1c5914c598c961ca2602c3f11809315e3a3851f1551315633a873e98a7035c1634c5180ba01842d48585189f1d2460d4c4d81fe2ba2624cc250dcd21060e185e2878f018402e83c7108216a42c04841949e246c2c4806100ba24fc2c08543108224cc4978c490cba027404d87570db619d45ed887f0ee620c443086eb126e187430f8729122e242c493835b07b230244874bdb8136026439983670e222f6a625c52716d9312632e809d013630e433a86df0e461d4c49b8b3718831ccc38883671492244a61cc09d01361b7438f86d890830f1c030805d0b0213542a0855b0b12246c6208917108224dc37588610ee620f443f892f127e30e42e986e70532311e388891298731ac449f8589013a025c03e807b00c2223c49586ad0cee17b462287330bd607641f6871106ce0fc448984450532143c1704841927e1ac42c4809d012e01f403d88c700c2223c2918c3912561ab433b892f188a0fb422283f10a2217ac420876b11061ccc388836712260a6437382db05c2176c17e81f8988b01ec02f80150bb219243738299045d310661988270ed2202c6204c43853608ba620cc1509c530fe32585e0987b30cc61dcb290dd530e604e8097081e185c291844a986f148c3814c3581920aba619c4b90b8d30c643388408f9b070c15587cd151530be32e86ae985b03fc17b8132984f174c3204c118cba24ba54dc0ff026529ae04d80991535293e030805d0b0d0f1e03e80790b7a018402e858700f201f42db85411236247c5278c110b120f1c613829b126e1b8c2c4855b118e223c14e801714d61bbc615c2e318531d2c5e34a6b90c2218c3b987691026202c5358500984f246c17c829b0e8e1bfc371891f0ab6231c4478927125e309c34b892b1482245c21c843d07960a7400b4c278dc601ec02f873f0c920c8c1174c2387f6307e25c850110261dcc41285c6878f30443738c2312561d2c48d891f149e16242ad809b0132249c5208917183e309c49b892f0df60f1a613c55b0b12246c48f892b124e290448b8c1f0e96293c04d80990dd214d44978c070c4e0c341e3c3b107661cec1b98725078d309600880130bb9308e523892e984303dc05c4b8b9716202a520c3fb07b2140452084e2983f027404b8c1d078a0efc2234c1d813a025c03e88c700c2223c21083ed088d306e603892e983328a44974a79918e223c2ea8a78949f307448d8c19126e293c2ad807d00f216f460d890717621bbc4318769101613940648b3f121d2ec604d809905c62ec260dc099012e306a60ec07d00f2018402e85bd0e96161a60dc133025a0b8c05d8adc96532ca44324c1980fa01e4030805d155216f43a38586982f070c1594c1387e2027404b83fb122e111449383cd1813070c2f24bd790261dcc41285ca949f246c2c4855b00fa01e4030805d0b7a161c52789370e8e2aa2527c91f01d2026404b8a4f0a0602ec4098c090ee6243c43080c9120e2f5c09a4c0981d2247c28188130ee6202443084e3079a302400980f7120e304c48b8c1587b2249a609c09d012e01f4463844d088a10845dd86f09813026404b8079118e30240834c1180c2017429f8580981f2d9c4304add95ba1392606c07900ba02dc0a74c0b80f2231c0598106964b140c592881a98130bc409a43c78e4e01f403d805f181208bc0d881b3078e1902604c07d00c2191432185410792119a603c09d01361a1c32e86da980b19d42f54c0389ba0532600c5730aa12ffe2c486750e79)) (q (ReplayFast.packedGroup 6 0x204c27285eb154617bc282850104ba02842cb878e902304b449b881110ff2cd4409481187e232342b9812d0bfe13f42ad82cf126e0f9c29885351236026404b8811127e1654375850310c603a443c880b09ca02ec17b812a902324dc2f4809d012e30ac378886310f2202c62784e3079a111c313830d18511dbe2718acd0bc90f9e493891b07ce24fc2f484fd013a025c03c805d118e01f43758c9510d221841e683d910b6220460689171086204c22285ef0a0a10840ec80e90026136c1e08559188605341c182e087cf16543758c9510c20f344408c0d147904b66178933147624ac1f385ff191a32f42b982cf00f6223c03e80610ab604b44878c5b127e1ab42ca8677194230341f6892f14221c7c591412d924e246c04c809700f2017444780610ede24fc3a387411832204460685eb107e210c43c885b10162064272850501760324096481187da2eb400983bf09b61564373832502991dbe04e80970b2a19dc520891719420fc4606844b079a188c271890b10221dbc60943e7878e0f9a412c3d90852205e56484e2901b19442f143e78ab617fc51d8cbd191a15cc48d8c2f125e24cc03d888f00fa018449f86ad0b2a2e54391871f0dea28a4441887f175e219c44083cd14220f9c4068817104a13a429785030b96042c4834a29947624ac61789330cee32342ff8595111e231c62087110a92244c320814b14512e5651d892b185e24cc49f8677191a32f42ff85950ab615cc48d8a9517b6243c441887f10ce22044068825177e2e5448b4ccb8e8e1cf2617ccbd0ea6306c6468cbd0ae6246c49387530bfe28ec495855b127e30bc2ca861d1482245a664c74d0df9331e3ac86de998b07642f74cbd946a24ea606c09d012e0fc41fd8c0c99730f1c49f4c5785220b0a60cc6750cee1cf449f4a4f85320b8251dc92f059e32e460c892f191a174c65c8a4f0dca223c4638a3b0a8a151c62b89130e2224fa5d7c09d012e220c43f88671102205c412850118660fc45d74c57845a191c3928330949f323465c8c57125e174c16786e7156a11942ac8a4f18da1c7c5584bcf911e231c5e74cb9925e174c64682cf00ba01842c384cf0dce2ad42e9805f00c211942ac8a4f065231b453f8672996b219c4064c6f86521b9a62bc61118ae24ec02f80610ce624bc2e98c8d00f6017444788c70b0e133c301869718c5315e30b8917124e184449785ff191a0b3c2ad857312360f64271880b10f2209c5ca8c198e8e32ca5cac933127e16546194a6b959a178241ac867106917fe6468a6b123e135460c86e7118e0b3c2ff8079111e2e5260cc92f059e323448f84d50bfe146c44788c7020628a22ffc91f0bfe24dc60c8523118e01f462b83c514f2106a62bc2cf191a247c26a8c430dcd3066646891f09aa0b3c2898515111e231c0818c4318311e8e43387a2988732e455a83c10ab130e63a7870094d724ec2ff8937146b0f1c63147f790ce1fda2ffc91f0bfe24ec6378c628c071b9c320864308ca28d22ffcc8d123e180c49984d5059e29ac28d85151886105455a86e70bea17fc61c4c4398de3234301893309aa0b3c463807d188630bc21c841b078a32f2621c603193d29ae48f86031266040c07f8907196a0fc462b87571256310c5358ac10ddd315e64684d518ad32d648f892f191a1354167810300f2223c4638a29196931be301893318de0b3c30189330ea21cf2661c6970ff30de43a24603991a180c3fc851d122e12e42b9893b0dd621a442d885918ca0de416787450cea1dac35c4cc18c7e0cc265fc63f066532ee33b8c61925629e62e9892e949f01e402e8cb68c07323452784d5059e180c375886910b6210c53c8cbb18c2135465ec3c10ab232e43734cbb859e323426a8a4f0c061bac434885b108629e449784d500f2223c4638cb498c32ad43734a79911e231c53c8c610a3529e649583f10bd619dc6534603991a1354167807d00c229e407f851b082a2ad430186e70ab2174c2344ab5911e231c55a460381fe135465c860305ee0b7265cc07900ba0a6465bc29d02992e565ca892e94f30b3c64684d50ff21ba45278539081e146c0818a7900f2223c463892f196b1b9c5cac4d50a36040c14c829b172a119400b4cb38d2e1cf2658c64d17711fe664682cf0ff2135428a81031276223c463870d125e244c5148caf85321b9a62bc88f118e105462b4cad8cea1ae2655c3d909d1320644788c7179e1b9a60ac30d07511fe6640893f059e323426a857312361bac434885b10861fe428983f1167a24ac2078917097230542144ca9815e0cb260ccc190dcd329e63e893e994b28a43734ca387f6328628085eb155f298440c483d955e20f2617c09d013601ec03e8c39185e1b7a621c09d0136310a096c0e9025a241a64fc7571265327642d885899370fec25c842899330a4c3734c97879a32563758b7109c5324e266851299230d6c4874a95813602641828a948f1b1e3403b4af595ea1baa535c2e914d6243a646c92300ba018464685848f1f01dc3c788510f3a03c2621c67518221b6a51aca351885323e03b878f10a21eac0cc4c8d9902322e387893e99130bb41d44c8785221b9a642c2e90ddd320e44788c718c132061678c7c98ff1a5c4974bf585d62fd44854c7d8e962e4a63dc6eb126d20b6417882c8f970e0c3e54c5d8026052c5f64c0d888a) (q (ReplayFast.packedGroup 6 0x5a041c083002d00de01b801680b71f6c02d40038fb6000a3cfc7db0f3d1dee3ed877a80ef208c03b476790a21d9a3eec8510fdd1ed642887e48ecb217c3b247b390be1eca3bcc85f0ef11ec643888008f5b21c43d8479790e21e5a3d3c86f0f691e4e43c881e834722040d1479191022072052c7dd01491e1e3ee87a6876f20bc1db4783905e206a38ac8730e290ede3ef83b683471eb40d140a58f26029203bc79100ed016e3c3805a8f031e0402d47678f06016a001c76700051d963b2800286d719dc1b54b1d81322c72624c03b19a502d605a8c4898bb137462e4ba180762e825cdc75717352e7604d8b9c960f0e0c5834c418626342a542c29b19b92a0617b8c408d23175c3484a7f80762a1213cc09304f106662e98a7e819b02440cc401d803a033213bc09304ed071e00f81c681e700bc07940f1805e03c20f1c03103c510060198400880700cc20143dd80420f72021c5d71501006e00d80428083006c02044bb812a12ea022c01b008934261208d089a9b1d546884d4b860a2d6a54ac755152930be04e8c2e969f00ec5a74c078e92301a5cfc029173d132604e84c8884300ec21044198076106220ec03b0839107e01d841e883700ec20d43eb80520faa026c0350099132e04e84ca898b027426244c7813a131a070c02501c1038e01280e281cb0094072428f81360a3a024c0350091012e01a804a833f02640cf4a7d807629f2083c037020d039e01280e683af009c0eb41f9807207e21f6c02907d90fa601483e887df00a41f741d5804e07520e8c02703a1074e01381d299ef026467b481188f620425d6c0291759352614c8cde9a8f011c0994d4588c615426a1c4630c8d350625e84449a7f105c3074d3d8cba1ca269dc4630c8134e623185d30d321902409c36d102534de23184ac9a6b166c6724d33808e04d2698c6370aad34be0ae83ac9a5b06241964b1d8e522c743954d2b8cbe19840374d298c961aea693ca210e513496112832a8f131e2403b4d23848a08c2690c4af0b9d347e062833f05591e1602d88230f092e065c088569a3b054c2e84d1b8ac226aa42dc6d7090a1b7242cc85910b620aa68cc18307611d863b080029a2f09dc3b1c05b0ec61f1a5aacb550655345602d83dd0f021f8e42f87e29a270cd405d82ac9a230d2c3944d0f8c461bfa686c0ad0dcd342e311852f0e0934260d381d49a0f011c0954d05835a06ac1954d0384820caa680c6970e891f6667686ea86d719e433d80770fb20daa67fc6230a461c12401c4bb100601da67dc22d065532a6149832a90870a8465448338cee1bac431886910f2216c41988591086178c35d85ed036e33ea67ec5a90e8933ee13a81d9042533e626a86e699ef05f40ae819e957f2afc3754cf5879a33c6257844499c71aec0db8275042521de30f86fe90270bd440989b519c61bfc48d88df05ea2c0c14c82d903d6204c4da8877137208341d5834b194b1c244db4c378c4630da53bc20d076121de3a78876941b188c3814813902628344d44a2d88c20f2a506c8df05ea0a6416c8b03020622840f38a0d194921de39f874109560634045481399e226e417a8b0301d21bac431886110f2220443b8813145a06140c68a5515fa1d143a08335136e1d4453b89b30c9a26b2516c8df123633cc3a28a2d136133ce2c4850299e31bac17a8b0301d22184440881319df16542814ced90c22204409850299d70764375886910b6210c2f64ce986660cac0b08a3299cf0d141d4466d80ee1e243ba466b8cd601b43364c49816e312253bc8df1236228438e870b0e1a156c4d58983136229dc0a48a2c94ef154c2aa86e509ba29dc1994ce584ee01dc3c487c48fd321bc3f44ce38eaa1d3c670c9b70e1226e266fc1ef05b1329665289b099bb07d41704cdb80d601a43374cd9899e15cc3958bab19af1544128816114e201ba66ac3fb0dd6303c2834bef8bae2fba669c419093612a436c4cd18afa15ec0374ccf87360e4416c4ccd8dda316e55f85ee98870b14160816b01c531061bb80fb05b530be24284c4965700e45954c1b8706293a606c695177f0e1439f4b358c3e2be251dc74d166a2fac32e8a3b183230343a08a6907162efa60cc69518270e2439f4c0d8b6616c45df4bdb804a00a427b4b158a462c5259acb350d2a1a4c3438a3b18fa16cc5dfc8f301152ebe1c58740966b28ec3a6873d0e7e16c42d98b34972b133428f84f4966b0dec1ae835f071a022c4448b4100de1c9c51ec4830db528ee3a68c1a94530e2c2d98740910723ec04548678316146a432c1610aad1e26437878890230eec234480b93a614a44cc47ed8bd62d942f047a9804a05ac5a04603804a00a427c45ff925617fc49f83e7059e24ec497870d0d2e292c48945ff98be0f9e49383e7059e04b449b8c8d0bfe15cc48d84fd013a025c2ad86eb192a180c43083cd07b214d44408917088a204c1f885010b2a329a301c92b0bfe32342b9891b025a24dc2ad86eb192a218c432886107b20f5443c88671102202c414881309ca1ea42ca8603127d1ea608488c3011a140428185c70b9612440b9815308061fb442f87a90331180e64682cf00f6017c44788c7125e174c34b873d0e3e19042a2860287cf17fc6468573123613f40968937059e230c046855b07ce14d408488110dd6218c434886110f2216c440880b1086) (ReplayFast.packedGroup 6 0xbfc3814e5f89721af224dc49b098d39765e886ba9cb735942ab4e59877210c41f44e4b9c96154272bc56b1cab032c2724d9989ba0a7437340cd8b96171c0b980cd096e3662729c4b9186605542e74e518536393e2ed86e69c9b0b9c6f38de3066a2f42725c1890aad39260fb860e9c8f00b40188203038623a2722c1f105b1390e0af80a901c136de019802d1b6e2362720cdd3123938fe6ee8a149c7b0fc45e2c42d12290ce619c8bc49c7713546e84df185ce1bbc5318df09c470b9c7114dcf9b0e373a71cc659118938de23c84c49c6b243c005800f001a20ba68dc5691a3538ce26684f6896712cc1fb842c952f2a5c1564e31801a206a717c00d10e12ba62908ae89c5b02842814ae981fe0b6c57482df05360a7427983b9007138ae46e8db9119138a637789349c4f03fc0984e25885e24520dfc2ab037e06e451340a38146140a711ca971bb5384670883151aad1c1629786170e09388632b8a269bc315cc393872b099e378466b4e1f8ba6183a4bac9790cee25d270ec3f1085103063c48a151bba2b7427183db07aa1df406087609c370f6421543d18f1228546ee8add018e02fc3be83d10ec138467088e198e22280270bcddd177938560d5822e9c2713542938dd09c23368c3888e10992f156c64b4e11927e23046fd8b97144227d2707c4d51c1e07d428d85a71bd9383e0fa84171bd938361ec84e69c17023c04982069c1314946e84e0784b209740ff4e038dde218c5638e029c0b1e2450a877d1bba0f6c2744e038f121e3450a877d1bba0f443b280c315b90f461e884e29c03209c6194dff8c2e2ac26fec8911b4e22726d9c5231b6537e639487271bf20d742ad87cf14722b4c00280070012228c17c87010a4e148c4488851019232aa6fdc579173137e63948727066a0d7409682ad147203246fbc8a316de22426fac52f1b6537ce2ed82230c8537c619c80cb055937be0c183ae9bdb003c00580389bd700fc2174de98c9e12dc35c4de783862b826f2cb1f1bc7070c2f34de186be2b6453884890aae378427c4cd78e561c9c66b85529b5b36842bb85791b593366251881090cb15cc395872704a2133c3018cd910ca05ac0378a710aae37860548d6490cb094426785730c0613d427c852909120fa403783bb10c9377e34286069bbb15ac2b3877e9bb70b9c0df4acb81922b2c5de4dd98aba29425b7c52716dd213632d805b1099375e28f86fc9bab24a4476878a9ba713342908dd181fe14526e7c0cd0ba137360ef81dd142d372e3c487e0866f03fc16d41bf866e06fc1554dc98fd21f826e3c5c71b8b27bc25c899e9b872d442714a3f947e21826e0c16f0b0136fe064855d09c936f6254841892471b8c16d48a785ce1bba3b1c10b0b9511b6453892313aa36bc4e742798ec609e2228c46d08a136ee07482da9b7314b45b74db7897210b26dac5291b67185c37e4db1812a02442e74daf9b4215f42bd8dad944236ae56c87289b53248c007800b001a1fba6d3c52f16dd369617f86fe9b471c4438989d69b431c9c395835f1441367e14d81f89b3b192c3934d9b819a36663b387aa9b2f159c1ed84e29b2b26ac2c589a89b271c446c8c70f130d363e6c7858f0b2a26ea6c7c9c90b16275a6c6c21f0c89362e2d885b3001d127624e84a7089536261168ce89b0f12dc25a878a9b0b037c1ac82c29b0701f403c85ba9b03060c0cf4d7f84d609bc0da4d7d83e6183a6bdc22d1a56190a6bccd2b0c8135de04484a31aeb1924463822e9ae71c344c64d71894e128c1e54d6f80fe020c2db4d6d807600dc28b4d6b893a13226b4c4a70841359e38589ce9acb06240a64cdd99ba27ba6b1c4b9007e10b26b0c4ab0d5a357e04285bc9abb009c01282c48b73176c14a86e68b6b16e404385b49ab7020c03f85bc9ab31b1436486409aaf1c346aac7091329354e26885d90dcd35460c681069a9f0f842224d0b8baa181a684c2c305920a540e8404d812e013266ec64d13b5334e2ec85db002d2bf627b816d09e5297614b8a5c91bf0b3c2b888de951f040c16d49038e1623fe386898691f715843f748db80220a5c46d48f78c12183c21c862c91e700dc01c82de91df01ac0a648eb807600e430748e78c82231c33948e383862a3a46fc5410aea231c03748db81ae235e16282c3049a0742469c529119f185c38148cb88ca0f2a463c641048a1922462c1c10bc522f62e6885990b21afa00bc8b7002d2206451888090f3228443c4873917a21ca438c8b910e121be460886e90bf22cc42f4851913a2142417c897105d208e4488822903f22bc40f481d9156207240dc8931035200644d88008fdf229c3f7488986da2bf2045c88f01151f9644787e48fbf22343ef4035804600d2015c88700551f6e00c87da910b009c684404d80460132024c0230091012e011804a8037023c00d4041811e0102022c08f0089006e016801a808300b40204045805a0112045c8890115003e007808a801b0034045400b8016022a00bc8f7002d2206471801690f3237c00b487391fe005a438c8fb002d21be481801690bf23cc00b485191b6005a417c8d3002d208e4658016903f23bc00b481d91d6005a40dc8cf002d200646b80168fdf239c00b47e5918e005a3efc8c5002d0206040801680ff01fc00b403b8076005a01cc039002d00d601a8016805700ac00b47db910a)))) (q (q (ReplayFast.packedGroup 6 0x13e2361c37905990fd670888c107ea0de439f87410d2a1a4c3618d1901150fd670888c109be0fd403180670e4e3b3c1bc8c7d0e7e1a542c085af01150fd677888ab1c222304003800500120a44417810f10e20194031887307ea0b9c449828d05320de41b283aa87eb00240038005021e21c444688870046006401386f110c621a458f8b2114c20aac15681c3037a071406180cb11260a346fb86210c2a084c44e881f03b20f642f785e107ea3882778ce111182001c0028009052220bc19a872910e60cec4008373181a1cfc3a083ad0d26060c0454e118012001c00287311c22214a6fbc023004e37da775c009000e001408786eb10e13b960e18bf397e61bb276bc18f03120cba767c06300ce29a42d685809d632d9c6794df7851a086a586c50311450b3676d873e821f3b5c0048007000a3b3c4398755000a001c0048ecf10e60b3475888a1021e1bf437f88ab0a46149c171889d10460f640648b0d1bee0bf44494df7913a1d7e0e18a8a821f22ac772889d000a001c0048ecf10e60b3475888a109fa0f646fb80c91dd60b94449861f002e043c2ad87270c961d7a087c4b909d2203c5638b7f104e10bc08785d09ddf1624776cc7d11813bae772889d059a3ac445084fd1bee03241ec8005000e00247678873111e018c0338b0d0bc2192c3938df90b012c3641c883b15a61f441568b0d09d13ba62938ee786261c02772c2cd0a462aa2713c0250046389a166c2cd1d7d3ace75988aa9dc71d5437f4ee18cba190276ec5730e1e1fba24dc0290046019c224849b08993b5e14888969d670024003800514820f6445784e30c222b1c700801694070f64191c1c30edd0b3614c88a31d6600140038009064621cc50187470dca018c0338edd0e7e12ac76b86a3011616bc0c6858117b614a420c82cd0dfe3b7e2fd82de859b1b8c16686fb0c153b5e002800700120c8c43987471dba1cfc33a88a31d66280c76b86e500c6019c40f8edf0b5e16045ed85291946227276fc8a3001200140038eb3064621cc50187471dba1cfc255808b0d3e22ca76ec8a31d6600140038009064621cc501818f1dba0e240454edd8e761b8c0038d7711653b66304860f0c2e1062501c74719961d041388a030d420e2c0454a039db2332c76b855b0dca018c004800700ce001440f8a030b022f6c294889d176a2da44148c33116e3b6e34388b29db31d1c3a08ccb04e20e1c045869d11653b5e3728009000e00142c485950b1623043f7874719961d041388a03070e0c9476b808a9407332c3a3874104e21b94447806500c6019c1c5808b14063b5e25285589dab0dcc765c74f0e810c8e4518eb30ab6018c03387170b0a1b942c38bdb0a520c8c765485385322002191c89d11561c5c37180650012001c03380050dea214c30880170ce6193425c8ed5186620ac64e86b910be1c2438686750c86230440083230e7d3b56372800900ce16242ca88c10e7a1d0434b86a10d463b52429c8ab113a00240038005103e0fec76b861f002e193425c87091182307c2c4873d0cea214a76bc6291d923b5c2d685af1832022a76bc6e50012019c53d8b6b0e821a543498ed588d2022c0c385589d67002400380051d663b3c4394ed386f23b462c487409d9f0a647614ecd8c9a005a765c2f90dfe1d3c764c70911813b1e52181c5037a032c762c3db07aa289a761c70d11353b0638888c09d673acc75fc8c11d7b0a6475dc71111353ae625185569d6f0094011819b01f604aa759c6e50c061d1c3938c7d05f20de45588aa90e7e1b042558eb31d6a03ec090808b04ca0ec275ac02500460b7c095826f0336022a759c2f900ca018c0028d511b0214cc16f83b10c4609bc1474eb18dca147c5ed4eaf81ba0b0a756c505155e17ba50bc3fd07fe285a755c36106c601ba754c8650ae61cac393835306aa12240374ea78286155a752c3b908413a8e196824306653a8635c8abb0dd9348e585833104d2348a744c6e11d12178242acb1f10a928960de8a249d3f13f42f781d905b20b741c581069bbf174c6ef4e9d85e60b6274dc5b10d421d1274cc5d51d2f175c42f4e9583de0bf410b4e93817a0ab2544cd85151135d63718d749d230f947264e8f801a003c01b4de785ce379a746c6850c113a2e012802909f52d3e28b84a7169d3a261e684f29c4b02540478e249d0f029c0704e8585161b6a531c0c9190a298c1564e838192044a740c64d0d7d28fe51f86ec9cff0cd41554e7d993a1ae2734c0951cd139ee70581c3124939e6019802f0a09201e02d88069c8b0a6c7224e0989aa382273bc3bb1ccb11ec1f44e2383b637c6388897e9b9f154c5e9ce4309f1076e18a8d570e223844500875503b51eae732842883b71c44500896b127a240445f8e1113fe0b9c5e989b9114e218c434886110d6388c6f88b1f16421efc41689e30386379c15783170192030c54585e30bca1d5c23a83d509c227ec3c087670ef21d943d5801b0346081c0ed86b71b9e39d62e381750ba139ce25b84750d712f4e388896b13fe0b9c376886316422c7c50089e303860abc05d8da3099e2f4a726c4cd0a3a13ca5e9c57317a63932738c4cf0ae613d2737c6530d7139b623d85569cd713342678d8e9cd3024c35e4e67986626626c3c0951b0d39965b387f28a0f141c40c8b7f1b6d398e25c86770d71233e29788ce9cc3) (ReplayFast.packedGroup 6 0x1c002887b10f237f44388ed1103e1bac4348a6105c6357441782e71126008c01382e91122331474f821303b217bc1f8886b105a00a401281351c4e3a2c0c888a30ab60fec2e88cf110a13a7e0128023051a0e9c74f81349da30b8c0048007000a21ec43c8dfd10e2357441782e71126043c7768cde998b0024003800510f621e46fe887105c6357441782e911220b9c4498023004e1bac434886b14c220b4768852b0a423a7c44e88a3051a0fec66282129da30014004800710f621e46fe887105c6357441782e91122009401181351c4e3a2c0c888a30ab6172c2c485951726230274fc5e90046009c2958521113a189445183fb198a085a6fec2e30012001c0028d5d105e225c41182e5112634467618f11103e005c5888eeb1146225c00380050012043c2c28529113a0fec68888731e161fbc2c58ca10a0219dc40c88c114c23a7a688c3fb0e1234444608ed3183d2c460048007000a1d543a78ec910e516162c28aa8912f36e429685858eaa161243dc89710f62da458886eb117237f477682e30012001c0028f471e7623044498f3f1d86188c40f8f41113937f6003800500120b8c44b887b16221bac45c8d5d105e30c4087882305ca224c7618f111e4e207c00b8f4f1181225e171810f0012001c0028897117235744178dfd107e3b444608f4b10460b944498ec31e22207c00b8f4f9676076416c8f4d8e220db44004f4b9da223046fe88151d763d1a7a4c5271c4d3aee1b68eba9e8f0b8c0878f4585b603a407f8f4399de228a7a0c10f05b60b6407480ff03b2228c1fd8eac9da337f440a82e3112e22e408783790e9e0b6c0748f2701fe3b444514f2785c6043c1bc82d905b61d3c003800500123574417806310460b944498f3f041a0ec40bf819e9bfb001c002800905c6225c45c8d5d105e043c6fe88c106f21d3c16d8f2710460b944498f41031a1d02793c2e3021e0de416c874f1d6e3d0439f8e21800e38847934f4185c6043c1bc82d90e9e07ac3a0873f1dbb12ac0454eb38ad2138a6fecdfd000e0014004889711720db444d8eb30e1a21ca759c731000e001400482e31aba20bc3aa86ff1dba076a6fec007000a0024171889711723574417810f05b63d0440d82e5112203fc451871110021c24439875506963acc6fe4f41912e22e41718009000e001476e87091dc621ca79fc2e31e7b1d3c37f4f3b85c6043c16d80e9000e00140048d5d105e0b9444880ff114633bc460874f1da33b442814d5d821e3572790c023004e085c0ec8009000e001400b8b3b1e413b764558009000a001c5638b1f05c6043c311889d07b22a2c6ae882f054e139a761c023004e3a5630c8e94912f1bac44b889110c22d9c1718ec31dba3bb61bc8ebd86da3af276eceb7021e002400380051dda21cc385870d0e12217c3f7880111820cac7998edc9ddb3cec07f8b0d114616242ca8eec9e77043c16d4ec3912e22441718009000e001416688730696226c0878711118231f41bc82db0b122c32166cec3066a22ac03280630e2e15a41b2871d06da1c2432688c1116e1d441664ec38012001c00282cb1d85225e171810f004a00240038005004e0ba444b82cb057e3b0e43983451d853ce616288969e6f154479ac4ab0c813cce34e85ad0e893cc63a286c50e813cbe17b8f2d81fe2c0a795c2e105ee041a794c26d03f13c9e13781f89e4b0bdc0cf4f238ea23bfa790c37911813c7e17782c49e3b0d441634f1b870a0caa78cc0c3014938ce2908e329e2f08ac1994f158a221112710c6a11c41168e115838506650fde2d183f70a013c4e30c87029b3b36742f0458580c600a4012806709ee3a2c26785849e23187c6fb4f0f8eae1ca2238c3d708e210a2786cc0f0a0934460048007000a344447d4f0b80520094784c5731e0f133c27c4f058192223400c8bb309ce056c2398f0386863bf63b387d2971f1d5c5c74eeb8a3e2f6e2668bda9d671cac2ad86ff0b2a3aca688c009000e00142b48d11099e21e276ec22b01150d063b387d306813afe28d851d08353ad62d785509bcf0dcc361c34b06550b2e0878025004e0d6c163410f9d6a156c775886b105a00240038005021e21c4148882f0d860b2c0328ebf0e9631f41bc8f030b12172c0c88edd10363be41d783351bce22aa77cc265051d3b76775886b105a3ad42ad80050012001c3618ebf18fa16242e581911dba0de43a582990dc6019417a83ad07621c94140822f0c8e217a75ecec111353ad677c88911dd621845b386c31d7a230477e8b0d1e060bdc63e837909563ad2781c6c31e031d2c77fc3790e7d2c3607480ff16193bf675e88c10d863bee2c48c7c9df31b9430188a11dd6218c5908009000e00140878871052220bc14c889b0d860ba406482ad066a1cac3a58ec09def0ba45314ef582b63bce0ab84e49de30c741174edd8012019c251854108cd3b6e3a587288d87002400380050d853b3e14082729c431a8c0454e1183d60dd416f43f58efe05e450a42cb8012001c00282cb07ea1d5c43943f587ea3b2268cc22b0c8534460048007000a156c2b4860310f10fd63a882cb87ea34444608edb05961cfa688c009000e0014384871110be21cc400865d1a21221e15785df09d1214e0cb85d087eb0024003800507ea1b0e439870d10a50fd60038009000a0fd443c86c3118200a401286e51dba)) (q (ReplayFast.packedGroup 6 0x43e0c281068117070c56b402587b22b3c3af402387f600662c585008013106c28d40079a421112002c8ab003221ec0048007000a0be417682f705ea21c4417882310361bac0e18ee510c62c7c5638b21004600944604067820a0b82011c379115600240038005004621cc32688b710be018e3a88a4480471d2c011402590f6002400380050e121c443878ae110e61fbc11e8f05004900a619f80c50565009e3988e22804722ac0e188410c9639fc3944019821e002400380050032009c460837905b60b6403182bf10e233c44308b67041a008c39f8741031a3882011c1d906f221ec01480230012001c03380050ea2022c40f81f9199a02241f882ca8117126c014802300ce07dc04587450c0a1a84165c4c7088d022e0748009000e00140c6850f0596022a106c02711820de40048007000a006403182bf10e233c44308b67021e0b6c07482d9041a1d4431381f70bf61d140c6808b1d360b2e2d688a3198a1fba106c02711820de4003801900c60afc08782d9059622dc309820c8597043c1bc82d90d62189c2fd873e857f001c087837905b21d3c79e8617041b07e4032c26f0e7d018e087802711820de416d8019000a018c45c874f188233fc745406380120014003810f004e23041bc8cdf103e0064031801705b20b6c678886910c229845b38e9e80c718846fb40278e1221ec0048007000a21cc16582cd1182018c77188710dde21a453080651136388c0118009000e001401382171bee07bc0ec820d002d01960048007000a018c771887110f60b3446086ef10c22d9c15f886914c2043c032836d11120d2c19582d904ce076467b83ad07521d5c147801703de083659d881e80c70b34003800500120b2c00c80631172188c3aa87010a4614bc7118c09100231245814063859a230400c887b0de621845b382bf0b0a3aec031819f059a0024002800710460b2c417810f05b60b64083820d1136167c43c851d17b50836087806506960cac1d683a904ce1d5c106828e8b3f388c531820d18cd161616688c1021e0ddc16d80e9020a3d0a166c10f06f231f4166818d05b50afe75b82bf059b043c1bc8c7d0e960b6439f826f1db90afe08788c11d7a3d12012cf0b10f1006643d88ab004a008c0048007000a22742c288710de6218c4308ac716ce006445083d9059a228c2718531057e15a44488873026203a45868cef1ddd0b3644e80191142002400380050b0a21c42cf8e2710460afe45583d910f61bcc4318ac70012001c00282bf10e60b2c213882e857f2bcc56388ab021e00940048007000a009c2b482cd19560afc064882e8b3f00642c2810f1dda0b6c07f8538803321ec00c8009000e00142c288710de621ac416859f1dda2f6c0048005000e3b4c2668d5d113a043c03182db05b20414287819f111e230476488731e16180c3f7814f0ab6163c4448c33113622dc711875714ed223e08788b305b1167e087859f01d2223a2cfc8931d6e002400380050b0a21c4451887b00321bcc4308b67021e167c460837905b233143f783790012001c0028871113a22cc2c485ad19aa022c0fb88ae8b3f001400380090b3e1fbc78588978e1221ca449c009000e00142c2887110f6006437988631642302444b81071aa20b5c0c2817f112622244398ec911671d043a287510bf61892449c007000a00246ae882f10f622ac032806311361c444608c7d10e60d9447183a9041a224a44bc10f111f2c0c16d889b06f23b022c2c019113a21ec0878009000e00146ae882f111e21e477588970b0a1bd44598c0918922c0c16d889b06f2076a624c065000e001408382d7010a05fc0fc83b10c220a3a604c10f000a2c4616c82dd06ee041a459c009000e0014688488f9156001c00280091aba20bc1ec888f1036070c459883910762b4c3e884e30ab615a443987551cfe1caa459c75f1155223e45583d909be001c00280091aba20bc447806300ce3b0c788881f002e2c4425c88b319621784439864b0e4e156c2c08df907f62092459c8ab07b2001c00280091aba20bc41c8ad30ff610a41fd88811e92208c213c0c909cd006600c88b916221bfa00cc89d10f6043c0118009000e001401386f310d2298400c8893042e07ac0f78df703b2207c00b8b3b199a3c8446083fb0bda0b6c4408675020a022c2d887448033043c01280271e72006443d88ab0de621a43df8863163e070c60485e31156070c151864b116600140048007115622741ec887903f6043c624881f1e4e0b640ec8ccd084e080a793c36d06f2388c44d4c49913a002434285d31bbe18240ec81ff040609d401f8c4911223b4e2908e2698133024455401983f621ec45586f310c62c840048007000a005c6ae882f03863b4c325864f0c9a194400c488d879e179200cc0050012001c4178019055e055c1554019800a001c004882f111a00643b387d305560014003800910e60cd41a187290e96388a769c009000e0014455887b0de6218c58f8d5d108220ba768c4af088d167e2cf85029d3f00140ec81eb0bda2cec33a88c10e8a16240c68b0d011616c46a84e8b9aa21d026cec55b1b3937f63a4874099e321ec3794cc58b16140a43dc009000e001443d88791bfa21c41718d5d105e0ba444882e71126008c0138ed1103e1bac662886914c23a7c10981d90bde33c42958521113a0fec4514cf18012) (q (ReplayFast.packedGroup 6 0x39e297852901cd0f1e1e3874f127e1c2460b4cbb877e0fb25dbccbb125e1c445db891296cb1b8403d807900fa01842c48595123e144c28a858f16ca0f146d484690aa6176c05787e4982f1d5449d4bb78bb617643f286e30dc201ec03c807d0e661c3c1b38da9029632fc2ab4b658dc22eda51ac14b0aad0f1e38082e30dfa04b4370807b00f2017c03e8061124e3b0451a893b0e561c9c19a864b0cde17641798e35078e246c27984f51d120fa405d883b0c461f4460b890a878f249c03e807b00f21bf43808ec1126604b451a893b0e4e192c1e3893f1976017c030866f0ba60bcc71a892b0bb2027404b84df07da215448b8623088a242c1f8884116ca2cf242ac4b907b21ae442a85e09d830f1c49f8c5f025a304275ec569174531c604e809b18e13aee1df83e89783026c04c8bc09d7318bc77f4eb7877e33c2608cc110e4d3aae1d8837306c90fde5b383f69d5315446d44e9f81ba13d2747c44b1d4a11323dcc7b903c533363768ccd10d20fec5308917167618844994ce7813602646734e8b86da3a2c0af8a1c9d170bb41614e7f851a1b5a73ec35f113532a61a88ca89ccb28447324e2785ba3ca416d4e218026038a707c22d0c8d381e1a6834f00dd37e6115832b04e2190a6f6c4cd1bd937de26e85ab028e154a6f6c51f09e53786245816f00dd36be1498eae82bb05740a74dad8e561c9c1aa8a449b57226c1b1872a9b4307b43044bd58cae2f526c4c74b1af71a8c6094d798e9e2bea6b7c4cf1d722eaa059c0b31aa135b6483800d001e002c4114d5d896e159c4494b118dca2c426adc16b01c134ae0ec86191256188c48b861f126634ac37a8efe9a57192c33a8d2a9a930b140568ace9a5717b4618885717c5085604d8097042a1bec109420d838a0832693c3b50a0100160028ea8951300145444d21800a3aaa689c0051d1d34460028d2699d300146d74cd7800a335a574c00515d133460028dac972f00145cb4cad800a37b2633c0051c1d310e0028de0981300146d04bdb800a35ea5d4c0051b1102060028080973700146ad4b71800a35e246fc00511bd01fe002807e806f001401b48f3800a23ca041c005010500e60028038968300146b6403b800a00ea475c00511d52c760028b1c95ef00146684ad9800a33a256bc0051a552b3e0028c4294eb00145d44a45800a2d0251cc00515ed28de0028ad8946700145cd4a27800a28e2510c00514e901be002806e91670014519489b800a2882367c005146d0e8e0b78163065d0ade76384e480570014372803b006a1f94513864b11662074604802b056e14a443883a3002e1bac4318b1f15ae13e422387a90d9e1caa1d1c005103a00ec0158c09056e14a44388a270c9600d456786eb10c62c7c56b8447090a2dc215bc8b3056e1cac5ed800511660adc39586e5144e33c427c80390056207432580350dd6218c58f85e3036e226c06f882f1082206c10a83a3042d226e0028a270fca226a15bc0050dca22cc5138cf109f21f940b5889a805730244598a270dca00ac294852d0dea33c415b872a8057001460488b3144e1b943f2802b0e56319c21e84f90f5205ac5108a4498cf22cc015872b144e192c3f28cad18cd0ade27c816b056d33c624483e8995b1b9433387a907d213e2633c00510a221c437180390076005c31284b90c1e1bac33a8e7d10d100ae0028871144e192c3718039006e00ec36486eb002e21a464e802b11022a644288625097232b4307402b800a21c440e8a270d92005c01584fd0e96356a624c29101c130260028a270fca226c51386e5116613cc1e684f5103a192c0b5872b0bc2294c43486eb17b71d544384b71800a289c04186cf098d00ae00286e51166289c3f2802b10be288433183e909f213cc00280370dca00ec28d86e9161b036c29b402b8056217a3efc52b01c100ae00286e51166289c32587e511422884417802b09ea13cc06d83cd1046321443187db963e1782015c0050fca289c5108151114220bc33180370dca00ec28d88810d6222cc3258035010600ac3ef87db0a561bac41184c710c621a4430886b05d22c7c5908c9d16ce2c5c56b84f9088e02ec0af888f0b3e0abc2a981c3038a1fbc40d858b198a186c28080eb103e0ff450b875d0cf637a43be4ad7879a1782567c0050d6222cc51387e50e5636bc522c2510dca19bc66d83e509e613e429582b7856e0382459c005144e1f9438f87250afa22ca513c0050dca00dc01d8a27002e29142ad8acf10e21bac435882d15ae220428d8a990b1230cc4284ad7800a29142b984fd1ade0a6463e88010e2221ba567ca450fca15ec00287551b5529163938a450e5929de23d846694c7090c7784a45800a0e441cd88f2944f00143f28af6944b05840a648c18cea183a45cc16d0b0213c42768444916f090411748b39a4e217a457c169033d22ae0b1814e91470b0c163830903a122860028039006e0a4417682dc913b0bbc0e8489b9442217a449c5950b8d21ee1ed83d51449114e2b984cf0e5a344c27c43b795460ff422983b6837721ec0dd8891112506ee2f188c50375224e6e68a1503fe08dc3bf489183be381c2f6488f81da140c0ba811090f707040ddc1bb144d180e17a836d1a91167e0de82ae8b0b0de424dc2f505bd0b365b884e6804b032401242cb8ba61a6c68c42bf8d2e1cfa106c33d15c1) (ReplayFast.packedGroup 6 0x39c49b86eb10c62c845638b1f0bd21b8c2f085e305c224bc2ed85d90fca027c0db80e7059e24ec1f382ad121e0f1c313865d09c31c9c1c8872c878f026c04b82ef04250ab610a891b124e230c046888b056e21ec270815b0559083e07389370bd21b8c03d81d9035e07e41078ccd05b60de449f421581ce24dc49382cf12760f9c370807b00f201f41e383cd077e085427a80bb125e176c3f280d101ae241c71a82e90dda218c58f8b210bc2192c396833505591f2e170820f05b5085610a892e88a71bac53285e4842b039c49b8061078e3aec28e891f087a0f3449382cf12760f9c370809d013601ec03c807d0dd6218c4308b1f158617843258453127e16f42ca8bb70e1e24cc6d482150db1114e167893b07ce249c0738937078e0f343758863163e2ab42f043c7859e24ec1f3809d012e01f449785d30bb2114c1e384471c9a10821e3c3c7059e24ec1f386e109f213cc49785db0bb21f9406880e700fa029c29b88071b0616763a58eb90e4d114e03c807b00fa0f1c6d482cf12760f9c37084f9124e13cc49785db0bb21f9406b8e3501a2241c073893705d202ec2e9892b0dd6218c590859f10d62c5c4308b6710d22984053809f118602344458453100e247c447858b0a02285c3e58c070b3a1a0449f47cb81ce24dc375886115860b3c49d83e712662edc6534453878e0b3c49d83e7125e174c073807900fa360c2db8c071c9a18921e3c2cf12760f9c37084f9125e176c2ec87e501a2241c073893700fa01ec03c80d71c6a0ba43758863164202a42ab863508a50b3e49380e7126e0f1c64682cf0ab61b8c38486eb127e218c579887514f21c743868335122624bc3e585d90e7a1f9431d8a9582960cc253cc64d12661d4463848078bb2174c3708ebe8b3b1b84461808d111617ac2f683f10a36247c1fd859d07fa245c44786211b9a242a1e3c92f0bb2176c3f283c700f601e403e870b1b5231e43708a58900b0cfc570476b8206146a1e3c3c718c519c637182f505b50f1e07389370e2e017c03083c70c9620143b589170ce2176c2ec86350fca201c53c8c1715ea2a5253cc6e1013a025c03c807d00c210842db84450aae32ec05484f4900f0f1c38b806100be1dac48b86710bb2176c3f280e7126e249c32585890dd6218c4308b1f15e62d9c2f08a95079a305c48f8d271791201602f80610ba619c23b5c0e7126e1bac4318af308460f1c32587170dc2017c03089270ce23aec75e85db0bb22a5448d87e5182e13cc27c853181a214da1e3c3c70a6224cc04e809b125e1a1c3a886da8977054c40384ba8df3201425d453181ce24dc370853109e6246c2b4876a8a6329e45e58c1701ce1b84298853709f2034437c892e982f01ec03c807d0b5215846d44bcb81ce24dc3b5caf5125e1dac54a4a79924e039c49b8a79123e162432686eb10c6218458f8af316ce24bc2f085db0bb2349c3f28a95179311cc21180e7126e1b84046807b00f2222c03e85690ade246c1ee84f90a56035c3f389071c6a016c174820c952b17642ed87e50dc61b8403d807900fa1c74385870d066a36a4489814b1982155a53cc07b00f201f42d4870b1b5121d62ed892e878f0efc1e680e7126e1b84030892719760fa443a8933078e188421e890b09ea1bac4318b1f0bca070c497890f0bb6035c3f2487581ce24dc1e6862f8c9a109e5c685e0878f027404d86d90e6a1b7a073c0e7124d04b62c4858b1d51039e1e3812d0dc60184073893314f2109c60b892f0bb617643f280a710ea18bc37d861f1c4d21d603e807b00f2109c030812d078e305c49785db0bb21f9406b8e35015229e44958529122e147c48f83fb1d761b8431a8bc90aae20c46d48b67003118be04e809b0db21b7c343875318c9109e53c80e712660f1c04e809700c2246c65d862f122e148c30e84268c5f24bc07389330c5e0f1c37a809d01362a5443a86da952b039c499862f078e1bd409686870d8224fc3938c5e8c5f039c499809d013624bc31786d910eb192c32e8ebd127518be0738933013a026c3178cc68df3176c2ec87e481cf039c65e4427983a0f1422342158c721542073c0e7152a243a073c3c7025a026c04b805f0546039c49785d30bb608540ea85230a3e2f2c48b891b0bc21794658864b038624ec48587270df21bd410d4215923e24ac07382a3078e230c046805f111601842ed85d903aa1f9404f8427122e3aec1fd8bc91c1a24ec3268bd51612178442081c5037a0f3c4858765042a1e040ec856f067e17bc43a871c9c1b04b4645c7550e4d2f262ed805f054607541e3812d0dc201ec03c807d0c9618d42f0884107b2242c48d82150a5a13e47218bc90aae34ac6458da8884f0f1c0968529183a188c37a890b1082192c32687271275039e1e3812d118602344458061107220ec56987d101ce305c48d8427122e148c2978907177a03242b5856909ce24bc49d85d30bb617643f28c1d013e188c37a887b12161cac17283350565109e030812d078e039c60b891b10721fec1ec8427120e149c48f84b908520fec630442780c204b41e380e7182e246c1ec883915a6109a60bc6e10a523aec27c40e790721fec5698831151a0a8c1e3805f00ba24bc2e985db125607540738917182e147c296891f120e0fec25c85ef085a076401f82151215305e02e82a301ce245c05d8e0d1235))))) (q (q (q (ReplayFast.packedGroup 6 0x1f843d381e2877b076c403893e83fb01ec03c807d12360b3c33a81fd1c6a0f0c32583bc8787018449586eb10d229842f68c9d17721ae435d84b504ae04b21dec3e717f63bda0fec2cf0cea076c49f83e705462ab4030892b0dd621a453085eb07e217b448d8c9d0dd2042404e80970bc62ee42f086b90d76068448b83cd07aa12d411a81fd038e11143d785350fd213f420042cf83b63c0449f412d8dd6218c59080c90b3e21ac58b8ac71186023444588410bc6071470b83d10eee065416740b187e201ec03c807d123e108428083c3078204b2030c1090162245c2ff8769121e2f3c55a87ff0a0a01841de45058162245c55a85fd0a090ef6073809d012e183c2228535077a24ba3f2c1a5159d0ef60fa8291148e136426b87e480c301841f68bad077a311449747ff8bf617e43ff4ab5979e17fc058891703b624fc0848c7f15691da60ed893f0ed2076c49f892f0d2e17fc48d80b1122e042437482e9156a186c48581c30dda218c5908c34956b039c04e809700c2181c59784090a6a0fb422645ff925e02c448b85e90bfe042402e8ab5002613441f08d53189213e255ac1db127e1a5c058891701ce01f40308ab5148e133c26984670fca19240d585048163076c49f87690162076c49f874b18bd02c649786e90846320457a862d0212076c49f869701ce01e40f783790b0a183c31a8745016214440834af5990224cc49d864d00be018433984b9084617a42ff81db127e039c03e8bf50de621a464e8b7f0d7219d430383f108520f6448d8af5125d320664081db0ea224fa640c1db127e317e62f892e95eb190432183c10832119c26685a915ea154a0d0c1a10bc5317e1bc82be97a324dc5e7c1db197129661bc8ba48a0b2f3c49b8a5903b624fc5e789370dda21845b387ff0812141455a80e906f20b823ffc0e703b61ffc49f450587e2103c282891e979f039c0ed893f0c2e31fc30441db80fa01ec03c8bcf1c6a1cc462f81db1226242c5e88863163e2104325870912760f9c632c34b0e59317e388891318be0d2c5e1c09b01320bd45e14c1d88ea3c0a447c2ed111d2f3e5e78c5e97a3307463d4bcf81320d6c04d8c8917a22f3c1ad83e701ce017414887c3072a0b0c68680e298c706dc5fb4bd186b60f9c1818291058206dc5e88c1d17ee24da608c30305223aba5e7c35b18c60f9c02f8061078e19bc6328bcf182131961488d5298c70f9c3964c6180260382623c755155130a617c88d2983b1c2449d87550136026417c83b30696311a60bc3db19293046073807b00f201f438786e7180f133c6d44bcb85223a725e4c1a503a12eee14c8cf8976f19743964b65843608640d281d495eb01e402e8af5002208b40a64af580f6017c3f2814b045d29e61e0841a94cb19743934a5997762fd250bc6ad0c85223e1b68ce6904304d409980a701c91ffe63f860e8ed70b6c6cf82de8ecb136c373463585ea337a2d2c4dd14b11676073892f0aa2119464044938926125c35c449585220b1a238c4650aa10b3e022811681cf039c630420f87b2114a073c92f01ce24fc167893b07ce1672073c0e7126e1bac4308ac3041e0b3c49d83e7176e24cc3ab8c1087eb0b140538ace842b06542e5420f8b12083c2f486e100fa08542d2825d878a106a10ac92701ce24dc10a891b0dd621a45308863163e162410786e1111e0fd42f083d5125e09742ed85d903421f942f783f10ed509764348a610846125424b8589041e13f4167893b07ce1b84461808d00f601e4445807d125e176c2ec87e5013e1d843b287eb080217bc12e878d0b2211c46d486350aa1125610784fd1186222c2f585ed092a10040d087eb125e1d842ed85d9013e1f921fac0e7126e1bac4348a610b12083c37083f50bd60fc42d2cc830a350fd644789270bbe039c49b821512361bac4318ac707ea11dc27143f5892e223c49385df0c96039c49b821512361bac435882d10d229844318ac70b12083c27e86e1118602343ff85ef07e2144c1fa882108e2285434084e30aba1692447c423124e039c49b821512361bac435882d10d229842c4820f09fa1b842298bf707b60f5444785ef0bda0fc424a84010a260fd43f5488f859e24ec1f380e7126e249c5fb864b0e5a1c9c371887583b2333a238c2cf12760f9c393859b08e11ffe12e87ff10ea166c49f4875859e24ec403c3e715591ffe24b82cf12760f9c32587271186023450a83f516ca11c63a5893e87eb0b3c49d83e70c961c9c2928907193e085448d8927011a222c35986511bba214c3bf420f924e039c49b82151236230c046888b123e1bac431886910c22c7c5638b7f14c22d9c551820f122e2a2c5dc83d907f62ed411d84e309ce17ac2f7850508e2056412e83f4841f01f42f483b701ce24dc10a891f0dd621845b3806119760b3c49d83e70dc2027404b807b00f2111c10780e90a06162449785db198a17643f28da9015e154a1e3c7570f850ede1e28420841f039c49b86eb10d229842f482cf12761b8c10782e305ba0b6c0ec81af1e5218844998b3b055b30a449f420f923e0b3c49d83e7041e0ab4325872d19220b3c49d83e70c961cb419a80e7126e1bac4318b210556249c0738937042a246c375886116ce21a45308863158e21ac461808d1116177c11d81bd09c6139c23b80cb01861e043be87650ffe15741db42ad924e) (ReplayFast.packedGroup 6 0x58c5e04dd5870a0cac13587449a5b063c6964dcd853a004454982f3014e235a6cfc5710aad360e69584dd09b635f64398d778e1221ba695cce71a3f2804686c70b13ad339e384870f13a933364fc870913f5331e4e9870f13fd3306323864104d608ba65ec05d001a002c00788009973190465c86448f2f1e5c3cd4cb98bb609a41174cad80ba15dc2bc8d211a21329e02e8dab0e4d327e02e87110e120db46c9899319a22632648c05d0eaa3342647c8450f0616545da4c8d89420f042334c89802a11841184a9f8c362a7a641c10305c13206009810698ff1a8c3a24bc1830a2f0263dc3d9085131e60a183309277188449d4c718d261cf262fc37d06f638d2627c18b017131261898d328933126471b4ba583d62e920f4c1e9042d31160d28ecf03ad30ae17c82d8981f1a7c4bb4c0b88ca1062603c47d08d12fd62c585c697bb26240e1895897a315642a8816302992f3e03485869787263c3268988978302bc0a64bb180ba1d0453c873c886f01740058d12886710cc21b848c973b126423c84c6965f2eb42ac855102c6121c2c34b2b83d60b62593c18d126d2ba61c48ae895eb16c434e873c95d31a7c39f47ab87f60f6425c87ab17692b6e13886a895731a744f94ab58d3e27ca556c05d001a003c0058872951f1124225848107d929e60c58a7c94c7070c565493f808e086a49dc047043124de137876980ba1da2499c05d0b66362c006800b10f700e401b82e0804f07ec01346a7853a2a3a352c05d02be01ba2c1c6a501121a9a2bfc57f00d6160a066cdb10199007e00f887a925f00c46e6492b85ce3b92493c091191d247e4568dd4923713345744917895635da489c5d71af9243e2ed8e0e92171a5c70f490785ea3842461c299146122de1338e14911f128453c488b8362298a403c1a7116d1ffe2e98e988fcb0174006800b001e207a087c0af021d1f8602e800b001e003447547af80ba2caa3b4c00d195917fe5008cef138d17f61a5872a8b3b03a43ec407b85220bb403d43f5853e1b9a1f3c4cd0dcd0f3e1ad8f0e817b02f4157405d80ba249a1dec29907060b620edc29101fe0bc416e40e780220382058c67b1c7d02761488acf07ea0044713409b86020b0204cc52d012f0c4c381408d85421b9a03ec74f1b7101ee1bc82d880f30f046ba405d979e0172030c1a703a101760ed893f01ce1d2c02e405f964e111202ec061120e0bdc03e807b00f20f3c71a83bd0d6224ec3268061120e076c49f809d0136026404b805d06e60ea419a8c7b10c6218458f8af316ce1c742f1855b0ad202340db81c30bc2246c48583cd0436017c5ee8625016214ac222405f80c22ba4483405d879e076c49f809b0132017c02e836506f20ea21e7c93b00c2241c0ed893f060631e41b98ce6877b039c0ed893f0ea224ca096c52b09e9039e49b81db127e04b449d83bd01cd0ab626a8ab881cf076c49f807d00f601e471a8bb11276018448382ad061a242c0738ada855b026c04c805f00ba3aac1d940e7963e039c420412d926e01f403d8079079e38d4156890b07ce1c9c325812c855b018448382fb0559142e56384e28a0b079c16c42ad83b60ab21e7c1db127e0f9c16743c38dd6303c662412d83b624fc5d88ee481cf076c49f864d18e224ca030c06114a621a43758bd0811b01ec03c807d0ad21584603891a80c3076c49f8061126602343a881db127e31c42f1408d825a24ec030893303b624fc461808d00f601e4445807d0ea231c407385e1078638d40e181c5037a242c30f8621126e245c37582e917aa0f3c4318b211a3e1c343be89130eba2f0419a8e92878704b449d81db127e01844998751077b31e41a28bc083fb1a1c3a88c76825b018449981db189e24fa073c1db127e027404d86dd0d0e2e72030c06103fa24ec3268b0903b624fc3a789370dd6218c57980e70e3a1c3419a89131786242c0e1888f121d039e03081db127e1d3c49b81fd127619342f083cd021201ec03c807d0ab615a42b68561123636a426784f309f2039c29b8423025a243c06b83c281cf039c02e85a90dce167405580e080c307f449d864d0bc20f340ed893f00f601e403e8bcf126e1bac4318af300c20ef42ad85690ac2246c6d484cf09f2035c1e185a90b390f0e0848079020e2cfa1dec64d03b60f0c49f406180fa01ec03c8e3503fa24ec030892b0dd6218c5798b2105d2347c3268841041a21a464e85e103b624fc1de812d08e60f0e386871d12260cd45e0412d83fa24ec030892b0dd6218c59082e91a3e08344348a610c9a1784046888b00b61f9c09683c30bd60ed41ee412d83fa24ec326806112562104375886316420ba468f888b011a083402d87e70efa1e9c58481bd10d229842f0867b0cf204b4210c3dd076a078e0f185ee877b1934046888b17aa12e45f0877f1d421f1c33d827683fb076c49f83e703fa24dc3a38727077a192c0ed893f00f601e403e8e351082178c48581b705fa026c04b86ff0e0234ac10943bd83b624fc1f387470e4e1ac40ed893f00c20424073829105e62c8c37386ff077a2a4c69586291c4e14a41e8c0110fc90ef62858c0a83fb076c49f8c2b03b624fc1f381fd059f1d2c3e141fd80fa01ec03c8e3503fa19d416741fd83fa137c030892b0dd621a45308c9d0bda17ac6f483bd1082178435c86bb03420ed425c825707ba)) (q (ReplayFast.packedGroup 6 0x40362f08988859b0b34375500b89aa144a804ce231319401e51b872ca00b3d14800c2ed05813f8e1b68087002a00441f68bad07d601ac036843d029a40047f18555095632e455487551aae27ca801c56913593f8e1b68087175a004400a83ed00d60534800806d079a15542558cb909c23f8a800c5ad0aa93ffe2f28ffd92ee3fee0e189629ff31c244f94393872a0e4c36d4ff786063aba7fac9ff14023f7c4dc4fcd8b5a1a4c7e64ff393fe114c4f14ff185820b1c17880e29fdf28042ca89c69fdb16544de4feb8b2a26fa7f4c9fb0b2a270a7f3c3fb13813f961fd899e9fc727cc4f886eb10c62b1c3848fe19d6626e27efc56919293f762c184ac9fb70a1c1294fd993e63f5e38489f49fab175c3734fd383ce06d27e8c2c1058e0c1c07143f58bae0fd27e7c55506361cb27e6c551099e0fb41f58481086212b27e5c35500dd3f26037845d16e131e67038c789f8f062c0c283329f8b01ac0368364907b20f42f6447189b611c27e1c1950b9605e408a4f83801a3e0a7e0c64d17ed3efe1408fbd86ea0ec27ddca2706ba15e4444836d02923c961d58f25075d0d861b086690e513c761498f1c9f73133c6b788110aad3ede27c80bb152d3ed61ef844708f20f2a7a5c06f1e8a3d2a0f4c1cb03d13ece0e782c89f3b1ddc0204f738f8a09da3c8c79110c13dc60a989269d1316cc7444f5b81f202e2744c5b10ed1362e14e829b0055320e7ad80678b6616c46c587390e6a019c49986e30fc1019e2d985b1190607dc03386e305363e64307406783ee0b8403385111225320e14e800b03ee320a6c5cf5b0b6216cc6c58103053a002c1c48e889b173bfc7ad85b30d461a5c6c58f7110bd3d6e7b98f5b17253dce0088f7f1f3a0e241c58f729f3b3dfc14e87450c0a320a7adcf9d0e8a31fc7ae8a851f32146c7ad86e500720b827cec38907161cdc7b88f731f66020c2ea8f9d05ae183a7d9cd130be93ec614d807e9f5f03fc7d6c2f705bd3eae02582129f5307ac1704fa787120e2c00740e189ee2bf40704fa583d60b7a7d1c4f9023e13ca7d0c61b081228227cfc28104253e7600784111eb53e6e07d82de9f33105401d4f5d820a3d727b2c00f10bd019e03382e119063d747b28f93006d019e1c580669f0b3e047c24f97926e182a7cac10506ee0b827c9c4150c1d3e4617a8f469f1f0db41964f8d9b020eba7c5c1031ec93e2653c86349f0f05940cf4f85831e12ac1388f838016003c4374f818956063c138800c9eff040c26c851a9efb0ddc3d7829105da0dd421b82dc9ef7136426b886e9ef31a6c34c84368f671ecc3c04f7788ca33027bac29105de337a7b9c415082e002c01d4f7183ea175c00686a11a7d3dbe007800b001a22022facec30fc217d4370851a9edb0d640cf4f6b8d2a1a4c6894f698d3a1d127b3c29105de2caa7b2c5d70baa00da7b1cacf01c62c6603481d08de71bcc58c81129ec3091c1474f5f83ee0e2416c4f5d8d421a8c21b4f5b9b16135c28d4f5984c20a3a7abc48b0eaa3d5c1d783ab02d20c44037824519ee0cba7abc48b049601bc0b183a3065a097c14f828f0cba08c27aac30f07560eb4143816900dd3d4e3228641036608ba7a8c2f716053c3678686ea9e9f303439f8693086d3d263928f489e9703641614f49858603645224f4783de0b72368c6d10d92094a7a2c35906ae01ba7a1c55d15b92db65b685529e83133c5d58b6d8aa2050c22e806e913f227c5b6852f0c512c563ac8b149e7f147c6494d2586a6349279dc6230a520bf43814f399622079c01c4cc98a5218746644f278e521c9c2bd8d209b8715741ec8dc317e93c861c48c7e9e231d546744f0f8e561c9c3338d209b7b18246de860a9e171c444c24f058d3e2702780c389001908a6114800c9bcf133426789bb1bce1c4c4c24ef18d461cfa777c331030e053a776c37f00193bae1a4834700dd3b961aa8ed386a601ba6f3cde7099a2724267870f1375379e2668ed30dca3b946f389c69dcb13342678edd8e1626ea769c4cd09a61344440822d13813b3e1b682d89d9308841954e7d8aba274a02ec05d1cf9378602e8de09b5701746d54dad80ba36b2002c05d00092a2602e8a889a4301746904d1380ba344a688c05d1a2133a602e8ce899af017466b486580ba2192668c05d19a12e5e02e8b9698cf01746334c4380ba310a604c05d18112f6e02e8bda975301745d44b7180ba2dc2006c05d0019002e02e800a801f01740074d8b80ba362a57bc05d15ed2b6602e8ad895af017456b47a980ba1ea253ac05d14e9291602e8a449473017451c4ba180ba2e8251bc05d146d28ce02e8a32944f01745134a7f80ba29fa510c05d1441012602e8048809701740254a7d80ba29f2037c05d00dd22ce02e88b29137017444d46cf80ba1b3a455c3310656061c4554ec7838a178c11e82aa9d8701743b4800b001e003401d860c95370bec54d4ec18cba191275fc05d0aea15c40374eb98dca134426982c5039600da755c2fb066d3aa602e8d210e523a6612782c69c5f01740078e2e910701742d685af11053a2639f893705c1381e02e8e069c7f094412782c89c6f03641818d089c63017430b8447088614bc0244e1780ba226c3214e1580ba0d541a9831b00de289c22e85549c2301740078e3094f3017416e860b14f21822707c4a509aa156415685511c1b) (q (ReplayFast.packedGroup 6 0x34da3edc8630fb6276a854c5a92015138614984e085a70db416950a78442217a852c18b086d428e00a8fe3122e063c00750a18a82190425586aca13f388c65e509d8ab6401662b9004a1231c344c8507f85820b2414b80e29fc7136c7f150738dce16e414b807e9fc7004c2328fe29aef417c4fa87111aed419e0b6816f058d40ae1778b7aa00b417c7118d77992a260a62bc29120090e4e0da808085ab260c38889b885a70b546bb8393031e150483982d3142212ac00742d39aee0b541c9854120e6063c62b8ebf1a8615cc27885430a7e424424383e9087e40ac2de8b9b0956422432280b9100e08fc16982d720ce084c80d502b8ae6063c80cc5ad2135387e711898913222f742294c57890e2e7c65d8015122e003a1c9cd7705aa121c72c83cd205610f421f843b20fe133c2ba84f10ae63afc1f083790726315c70f86230c2e406413890871a86118c84482f91e5215645e082dca03334dc1ba8aad1efa406270fc75b1c3e19d41388d431fe6002c69c84630c4e156414382f5178204c467b83b3049a084c0ec909d0dd640944ff509d90d229842f6902513d93fce812886e9a87088c00685db1a85387e69b8df3213a1ebc131902120e6020470f86e30a92189c05c82d3042606dc8128ff287273afc267862107261a2c3448377197a00347118e858522415a62bce51213d0e4e69b8df3213e0dd47428393197a0e4462b8e22a13f062c0c3807f053a02e284ecd37213741d4556502b890e40ac1f750919aee0b542438e592122063c2a085a720e6003c21b83ed15320fa2848c2d5090e3964848843d2015424626a848707de39dc2ba84eb212142667a282c29aef0b546bb90978ae640e2815c4cf1cee40ac1f4509583de183a849c7591d09424628c8bc10ab1423e007908d801a410a845c0b50299422614d829d010539b60438187102215626bbc2d5175a2e7c00984db1aee39b42ac50858eaa2dba736ce6d207d420e4d68c9513bd41fe5cf84db175a40ae0098fe39aee15627c2c9b7192a27f2736c5ad1f4d35de0b181870299138670382c685ab138481584cf05aa1cb41a98355063639b403742d5a0fe40ac81884e11aee422483782d51fc63e141f08d7c9f0b40c473b90850956420c7c2508986fe13826bbd02b2062138416a8fe308e216945d5808101060c6c3968aad20fe35da841c709155941fe1c184e0a057138416a8fe3175a404451a907f2106421439d8f850956003c44b902b0c8e0c6439650878c3a185c35650858c82191437083270aad420e1388a11010141fe2a885550dc20c9c323507789aa414a6a2c4dd1a8a002a732c18700fe13742a944e189c241fc7f182d520ee40c426790812106004c0058d6f095640548078e64a10741fc7f182d520ee40c484184cf210a10f41f090531735421673b8557029a01ac0348ebb1981420e83f8fe305aa41dc81884cf143e2ab47f182d520ee40c483f84cf143e41d63868cbc9ccb399483a83e8a103133c2a885531cee4054807507f9fc60b5483b9031099e0224138907314223994040843d086213d480a80a717562a641c485bca0fb2a5c4bf507b93fe41e638489fca0ef2eb4808907311de411c2a88917095632ec83ac06d197123be5d688ef001e155c1f686e100da3302839c2711b1a32e2838c5a520b61542837c00b094628d2836ca3510bd41ae14c8764946b137451a506993ca19dc4f750679e8a314e14b8c5295130a441768a89058141962b489b0a0c71aac3f05061a00a0bb423d8b7b202a155282fc99120bb1c444ff50599c46265216ac2d520b23ee418d872d07063f6282dc8110776020a82cc4e120712f765ee896ca0af0bb446b50558eb22aa2829c5a7001e002c5a050518862412a827c51f05fa1c02825c3b9083140ee0578106a0530c1c1614fcf8876120426242d585aa2eb481d8fcf0e4e1ce47f1904b09b640a2825cbad07d610f482590458aae052c81ecb41173540ee7f1903b1fb22eb48089049208940ee16a8bad1fc640dc2ab814b064a40ec04042d59fc60b5481c903d207d41361488b90a07b2eb4808904911de40f42aa504b89aa13745cd50498b5a1544823c4db09ba020a477c00f001623bc1f65045801e410e005885ea0831d5c36d503fa03a27d281ec7390e4d0b567f182d4a06b06dc10950158152405216ad037071202140448bad0aae40d42a885bd087a2eb42ab901f0a2e02bc16a803720770efc37350399ae627ca81bc4db09ba020281ac3eb07de004c477502f887612041f7501f88620ee41f54fe3a05e3f8c80f90311dd940ce0e68252a05f3f8c80f9031205e0032286c50d083140c60c78187175540be81785db204140be042901f099e00540088fb9029a4054035900f07d140b611381b4a04f0e141c3800ca03f407c7f18bad205a409a66eccdd13e540b60c78eeca0571b84814c72d0636155a813c90f1f9e15540a4800d070a3f62812cd570e22264a811c99113063bdc4a2502184e209a4321501f9fc600541f68bad202201ac008814d0aaa3c042ab84d50b7940460c781870aa93c061c58f009fc70db47f19011087a021c26780111ade405427a501d8e22263280dd0132033388c6aa50178536401406f81cd00dd40560af814ca027388c4c95011810e0db47f1801500220fa4035814d1add2f7e4e489ed17be269a807c43d09e9) (ReplayFast.packedGroup 6 0x2ab47ef88789e730f348834e1f8dca07c41704a0f8dca35fc81b45e781920b32072c3ab075e0c3467b40b38166434c2f386e10dca133c26e87270e5a2eb4845807f01ca191c0d58cce8f67408c4b6443f8f66071a0acc2cd02b23252072c0b321a6179c26e84cf07da01ac1f5843d211601fc21f84d51c3e4374393872d06b60e6c1d080e5026a3ce450750dd810a021c5d682d30b5e15543a28185150a1aa2845c5e7099e0fb4036806b175a137437080b321a6422c320864722423302845c0b30bce133c86984dd07da01ac1f5843d0e4e1cb426a908b06b60e6c1d08a0f01ca34cc79c508b8166179c2678bad21a613741f6806b029a15542c48727203e135437286e11c3e0b4c2d68735202627c431386eb10c22d9c4e0850301d21f2a809c7e1122623aa2f3c0b321a6179c0438e4b102223be22e90068bcf179c05990d31c3e0b4c8098625087a10c447783e5200d4206053803691df434c1f68bad00d615442ab8cb7029a363400885ad11de1a7c87450138bce02cc8698e1f05a634e488590130c5a420421e8431221a3fcc2de45e78166434c86e8e1f0bce189421e8e7107da2eb4035908b0aad179e05990d31c3e0b4c2f3872d21963ee40b0843d196e18d431645e78bce02cc86983eb0c36283e396835b2011179e05990d3155502ce70f82d3079a40e450786e1099e13745cf83ed07d62eb4035806d0c82191c88f8cc10356448404386e501661ab42d790fa8167135437286970c36179c05990fba1f61552890c14d045212ac2aa511f8c8209ac3234a0f9c3e283c88f5115955a430e3848f829b1b2e7c1f68bad00d601b42ab8e4b1782359400885171ac216f45c1c645011208ba507ca0f222129765c68c6a941f387c81c8a5d20261894169843d141e10c421d8d37215244842d783cd17063afc2a08d8d222a2ab26c6c69f1b192e0e70f903914ba404c312843d086210ec69b90a9141e16bc169912107ca0f3427a912500de2e0c16983cd163e31ac34f827b043e430a635c00b18d5449606a86eb10c62c7c635869f224744040404c6b955a003440e8c6b002d44862d78b9f07da2eb40358557196e344a507ce1f141e447e1e6907b222a447670c8992a237073c8155119839206d2879c55108c613d484090f321af02143564a0f9c3e40e452e90130c4a2cbc21d843105a6283c2ba90d6a22b1bac4318b1f2229445e38e870d1785445688a870d18d6262288ac70d131d435e69b87450d3e435c2ed86390ab24334889c14700fd435e3a2869f1a6e1b9c7d890d6a2232644887c70d13f93ec614e8fb0a1af10dc49b849a941f40e42a9855114ba404c70f8625087a2cbc1f2843f09ea42048798639030a05f48398a0f1c85404e30d8d390ba6442c73b83e921b619046cf806b0d3606248664a5da072387c16983cd0c5a189c218910b14ba3fce8098d0094bb189c2e985e721ae29747f950138ba634e415f85af0e6a242c32182670fc1179e8098e2320be26244ac8bdd12da2f0c2f382e7157944362e98d390a262a9c2d584371ef2190c307821f116d442e2e98d39173e0fb45d6806d0c8e392c1148cc0a213133c883c9f10dd6218c563903b93e63acc4d84d139a2607ac16c82e105f640ea87fc6a303da183a878c74520ae1542876c1cf0581435e14a8fd4a197432c7dc90e309e9415e2528810a067090c1634e1f9466435c16983cd20661b8437284cf09ba0fb41f58bad00da188432086471ab2330434386c70d12069c1148e1f05da0ec40cd8acea067435c16983cd21da40cc2438b9f09e23afc858828b1c3e3d1487890570d8a0bb41d550579c3e37cc03f829720ad43c62438f45173e3afc14590b121ae0b4c87886c5075e0eac18188aea1e3121c5cf8ebf09e237cc87886430dc6415a878c24118ad40ce87690d7079a43fc725845d175a39dc858843d21e21b1c31e8e1f09ea037c06b8f4500de40cc03f50f1a1ae43fc7258e77087a11748588bad21da0f3427a8e1f01be035c87850ffa1ae0b4c87f90b10c4201ac036847b21b6155c6b280af002219c466050ffa1da435c87f868b0d1240947c1510585c60b7a87fd0d721ea10c421e90ed21fe420427a90f708c644042de91038a2e029c5a051018bb608a432150ff87da2eb4035806d0aa2155c32086451aca02bc2ed822f0a2e02242de50fd8bb6088c32350f1a1e201ba87dc185028e0b840d5807ea1f3145c37381030bb600da87bc55121c6155a87ace770c561a1461350f38aa6420435280a921e337cc03f50efa02a0b1a876d0d721d71a1c79150e9975a23bc322855704ce2f0417050e7938e27ac5da89a481671b9417082d905e202ca872c2db05b200dc0f884369ce33ee473890e383124052870c0b51ac9437e1fe85009a27002c689876905c1435e86b903ea1bb15448658baca1b739dc1f484870aa143665e087caa1af0b4c79890cf0d2a1d4439f50d5838625f2869c573173d434614286daa19f16b42d7908ea19b002c0a650cb8aa24204864c0871021431e03f908ea18b0a0c861c1eb04e5430618282c2a15f133c79f90af0a2d42ae14990aaa17f18741f450bd9766253285dc9b1192a27c285cc3850b5a003a85bc3bf195d42d61128646a0d70efc83550b3895a003a858c62107d142be2d384369cdb063c73650ad903a114c43850ab853e074a69bc5ad0d3a)))) (q (q (ReplayFast.packedGroup 6 0xa0c0598a5d16da08941fa82d30c4e0d1c1958b5521561b1c1294fcd86961d5c397443b835e0472141c0b3050631947ec4283a29e297405982d321d205248a9843b0c4239dc7e6800d0d2a089c0f2828304e510ee8a983f50c5610ec87890cf0d2a1d4486850f194ba0b4c8785153816629748748149229e0a7c1fa82d30c4e189421e8431215243c42d68d12a2a315442a9847b028601ba8a7ca5d016641c48a6ccd920d9441601b80392209452e0a48332a1eb184c30a90f4a28729740598b6d22830d4c3964ff39a720b4c7f98697086233f420c43f594ba0fd4059913d8ba632ba86ac4a717e3175c5f843f594ba02cc86a8fb902960fd442f513193e2267c4f786eb15762f82884c4a70956183a86ac0b3079a4352883c29f21a543566329106a1a7175c81681f30019379611081b4979b0a7c8564a5d81660b4c37284cf09ba2eb48698a5d016635347ec8a5d099e0fac30e83cd179a133c66e89db1bca1782869c90f10f5407e30b83ea94bb02cc6328a5ca007082c1394fdf8dd621a453085ed13c929762678bad09ba02cc1e68a5d121e3f7a52eca5d099e1fb41f58621079a400c7ff8de590722b4c81d4d65a1aa25a252ecde5099e407c5d6902f09ba1b8405983cd14ba35948834a5d899e2eb426e86e1079a434c487911f1a6e297443850d3879a133c4f88cdd084e400a6f2c0b318ca133c3f683eb0c36184c5d684dd01660f34884890f10e220bc40e8873002e206c375864d1bca218a856c081010601fc8315083a27a26ca681c32d0666090c5e4c34900dd2d6603783471d912d2611683328fdb02cc169829321061fb424384f11d7e381c68184e08fdb420c26780b305260b4c1e68b4916b22f2421e84ef0a3e1bd437d8e7707d2436c16286e7146a392c03681a903a22144040881d10e6020c4408b9b0c32187c3f2873f002e0fec33a864d0fd92f260599083099e0a4c27a80d717921b9c7ea85d310bd2f2684184cf09ea035c0598b5905260b4c5e48e7721b642b486991311735434e2d390d2a2632d6405990831692133c16984f51792436c73b90ad121e3f62856c4cf09ea035c14985ad21a52f2606f829307ca381c037832b0dce088411285dc96b302cc84184cf05260f345ac843d09de39dc51a8bc9148e217c26782931fa93c7e14983451fed2f26149862b179206dc0e590ac97933c7c3154b598166420c26782d309ea037c06b8b59226239dc72591410c2a43d465785d701022f228a0d083099e13d406f82d301662d6406b91311eea18b25e4c083211d2d660599083099e0b4c5a48e9f09ea037c06b8bc908f6367c67b83e50c5645041a28b5897930a4c5e4514185260f3431283e521c2381c764806ea2630a4c1f28bc99c0e01bc5e4832aa1072e7c8415129858e04a4160508381660b4c5d68a3516920f341f683eb00d6420c30e8a6b121e44c419a8cdd13b61784529887d225227ca898c2930656069c89d5129a0ca1c72535c879103a005c439864d14d63aca841c0b3175a2d241e68a351fbe243c883500393c2400c8414fdf8102020c03f8fdea1c321c4040808314bb01fc52e50d396020bcc89490e4a05b40b40064fc98d0e3f226b2c90f0106322e320911f0d592f2611290a6816702cc5e490d319152f260598bc91aca185c73b83e9090e43cc37d8e7700d6121c89c84cf05a60b6c5e08d9e9acb02cc5e484cf0be6438430e90bf1cee01ac036848721e6147c2a885571c9635942de8011016a022434491309abf02246af50e181662f242f990e11cee0fa4035806d090e133c879851f170715442ab8e4b1ac235942de8011170602d2898c22f0c8943ce26790f709e943862f980b30c46406c5e483e50166188c2f983051e8a236c87084f11d7e0b240e68d7ca1c310f45e484cf09ea3f145e483e5087a133c27a80df00de035c21885f321e643842dc9102a1c32e6c6b08df2a0c307dc16c4d8d9cee43da5e4c5f301660fac311901b01660fac30b86230c3a10f41f6806b203e2eb45cf85f305a62f2437085510aae36348704bc980da0c145d68b0105223a748948bc920c244c46b0864120713f1626790f71f722044043901498d3447c79b8c688be702cc16991431f8a185c73b83e907d601ac24384cf227243dc37384f50be645028a1c0b30e8e21945cf87269f8b0b4c0598fc52286452621e914785f230e28a2c6390dcd450e2678e7707d2436c03584871b3e16bc2d690f71aca433427a80b50d3e450637a873ea27f0a441798b7b0dce06a446b4fc585a602cc1f683eb00d601b421e861d0c461d3c59187410e7e3f142d78ef907560ebc188819ea27b15a44fc513b858e0b0418580e2a2731b942ab8e4b196d44de17a83aaa26b0bdc6c08b92a26727ac4e389f9193626926c5cd8b0dcd44c614883370139047616c811d05c144be3b4843705bd3f9e375886916fe3f9a70fc4dd1c3d44b6388898e815f02bc01b4ae389aa2b8a895c9930ad2260a894c18d030a1552893c0db09e93cde2318f36a24b087c890c27d04a508a611483929e6b118c79a510d8b2a261204dc2910135442e0b08cb68727190c49b83930d5943ee49b82de9fcf27944cf8dc51fce10a2874c5530aae16b44084e1f8dca0b843b48e1f0071437635e82370d71422e09e806ea0470bd44794ac18dd60fec5604d2f82c234ba7efce2f001a) (q (ReplayFast.packedGroup 6 0x121c1698a5d0be616a42d385ab19f637bc21e84310c46185c28b8cbb086e322c5248cf905224022524ca4914da289a524c58702de29226f7ccfb000a357e24383ee99f717cc2d480050a8614fc16984eb1d7e33ec1f080b31d463b24150903c99f700142b981b30be616a42a084871cb23aec67d911f1fb121ee775832e8be706cc6b085f28edf1dbc4ed45f39abe0b4c0d98a5d000a121c2f9858700d205a40b78e5b07dd17ce6af85ad20a216bc0d98005090e17cc30b83e91d7621ec00745f394ba357c0028ebf09d606cc1698543198217cc1f0862905fa30e26afc1b31abe35863aa8b968edf3ff43b74d5f94ba06cc002848705a6357c6b083ed19760fbc2c380150c2e01a48508231074640e26b0c005036614fc2788ebf1bde358430c9003216e3fca801c0051d7e37bc0d983bf05a628ac79a8243047e16f40c18ff5875e1bdc1d44d61800a3afc6f783e114ba35847fa82829bdf00142a182d31bdd3fd600285411422191411280b29bdf02cc7648ea305422e6a52ec1b3000a150429f848705a6187430f90bf1cb23aec1f784eb09e229746f785ab215e447c7fa4a5d8e9a29726f7c0050366121c30e83ef09e2187c75d853f1bde3fd66578ff3a27e40226f7c0050366121c30e83ef1d7e3aec85f854105a628445158f351ab21b1c1218def0b793eae2d685af1de2003a0d9c0051f5606cc2ad83cd217529b61a98a6c9fe30a447f84fab836600142b9903905a600147c2c5431d7e330614c8ea2836706cc1df8015000a150424383cd14563cd488f800f0b5e3eac7c28cc1100e01a412185871fca322c1f7861b090e156c1e690049fcb35643944f858b5e156c1128a271fea1c247c24fab836600142a083bf223e3cd400785af030628ac1698ebf0ae6090c11f8fab1f931d6c1d74fab836600142a083bf223e3cd40078a2b1d7e08fc121818305a635641d741b3800a0b4c05981b3090e0fb42a18ebf1d923a8c150885e9d930a7c11083328367001416980b30532150c19982251d7e2e7a002c0050026136c1dd83bf1d9206ca769cb0120113b2639685571c961b9c18f8a249cb7188c3a783af1df21cfa0d9c1b3000a0eec1df8063207133ee2d5851f215d31be25586aa98d73f946504bc985260d141828abd8656097c1d543f59dd60fd40374a6b850a0eba52ec5ad0b5e1cfc34a800e945f01ac72d4a17944a43ba43dc6a31c9120ee39683e31da50e4e1c9899e8fa343fc31646d18da242ac195443b868e0fd610e9120872727945da89c0845308748018252836741ac002406389b6392c79b911f001d001652e80b30fda0b4c00281b300c616942a8907114de436c5d6843d09ea32bc21d8d5a80c706cc002806314ba02cc1698cd9146a155c18f82290e4e1d1c37a86f70dce40f40d782d8850727944fa899f138241a46478b60845302cc0d98a5d000a33642ab831f1c9628d403187ed05a645347ea82290b5a003414186e7035206bc1c9914907d50e4e1c9843d09ea04746ad43938c5201f4140830f1f550a0e3a68c0c845300147ec41b3800a297405982d3036641c48a8829f1d9106ce66c906d053e0cac0d98cae800b018c52e80b305a60e4c00285a50aa2154c5b6914314de05241268229228a1d12114c47b217e118c0598d7d0bb6434c11440058726018c52e80b305a62f24002835506a61c9c03787470dea11ec822400585a602cc5e480050b120e4c19a806314ba1fb41e682831fe616a455e881f1102005c417887314d6207432685e1106220ec5b387d1176a214421e862309ea206c05d81c305610a0e16980b31792434416980b31792018c52e84a3197e39dc30b831d0dcd00161c9806314ba02cc30e8e7707d6155c19086450d8a0014141439394ba02cc169872d07262db41128a2e87270b4c0598b5514ba0e4c55e8039006e433c2ab8fc907e90e4e16980b316aa0e4c86843f598de191a1c9c54d065a0a846be428380c602cc30e8e77146a21cc0418081006e00e452e8e4b217e01b403582d319f5018e14183f514ba02cc16983cd07262f24031887b142e32fc51a85571c9621c4040808306424414376864510c61ab458f87350e4e31aa50bc3cd215211ec7728bc9142e2af4870487b80c60b4c059828307262f241e6887b197e1cb451a90e090f70fd403182d301660a0c1c98bc914ba0f3479b887b146a322c32087350e5e438243dc28300c60b4c059839317920f342a6872d065a0a84870406380c60b4c059828307262f2452e887a9793243c2a68b4890f72f243718cbf146a21ea65fc6e30a9a32fa5e4d0a908f642a42a68299066608945e440638506297405982d316aa018c858806b00da11ec51a8e4b0e5a00e401b808110e6020c67dccfb1f931b8c1704cfb9f92430a5aac29f19f5018e1fa862b086210f41c9828314ba02cc169872d00c643442a68bad065a13d415091031735285e854854d16923cdc18e8333044a08ac037816b1afa2d54837431d85420c740408a16a1a328d46be50cf8a9a2952854c5571a270c843234b49853e2d225aac18d01712af62d782a10296168c837439385060fd452e80b305a60f342d285510aa62db48a1847b08c6052411290db1cb210f45aa90b107260cac14f88710102441455e4393844a05242d28a6f049a344c1c985db1af9344e0a490a91a252af655e8c6a96ab) (ReplayFast.packedGroup 6 0x2b7614c81ba919716247e48fee803728cc00d47759dca2eda2ccc6eb10d620b44348a6110c62b1c2ad8c950b8e11bc3ba8598918b388c4c44849801638423bac67f0cb712442f545998ab6289c27285cb0b8e08cc25d4495837634947e542379a421cb200dca9d0182006c11b8353987636c211bcca51fe618ac81287090dd6218c58f8ac701ca365c11b82e305ce25f47fe836d068a01b45aa81d116b508de4318b21163e1ac411b83451ffa01b432f845d09861234487855b03a22b7405d8494846f22ec4be8d6510823b1c32d41ff9c0e0a4c0ddc32d0656050c76f401b9466006c088c70913d5006e00d80c18e1225a200dc6eb06a61624315801b05d61c247f78e0912a5006e4348a61200a33e44318b1f168621ac58b87bf16422b1c21186b10e1224e44db85990b3603043c4805500b223140e082370eea179410381ff07aa006c0ec8849037625f405f829105da139416e85c101d204423c6c2ed0522102c2038f7d0d4e43920eec5d9119503064348a61200a33e44318b1f16862b1c2ca85990b3603040ee878ca00b077c34085eca00711dc2f04ffd9e8a0a441b68e8b06563b7e112806e99f300cc01885ee86a716247f9862b153a3fb426a83531312388c1488cf90b72176440e81031dbe3dfa1a9c65d1fea08941a98a2b152a20742ed829f16aa0fbc3578331030e00327faca2716d930fe22e848c953b1c244f041dd953a0772072c3cd187e0392030c24100c13fce5198fd88183166c06041dd8002077420085ee90970f6c32b85e08cb70b9c32d884b0f0a032c157484985ce1e244248ec70cb53f96783852b1c853f3e3f383dc9f9314748054fad9efa0b6a7c7c0d71e0d37163758869193a27bc6e286b89e9714ac5024f3981ee00da502c4cf14093bb628d8edf887214525e9cec91d7e2f4a643c4d5190d32ee26780df1975250e17382eb12853b6e0a18ed39dd63b2e14c8f8e9d933afc5d54e978b5e16b474b4c0d8ea230348214e9781023d9272dd06f0b4931c62d68c709c5f26941fd89c69bdf0c9422f8558897f12fc36d4d7787023bb254ac2a11529346614c833099f711941e586410952322a65dcebf09f12f3e20383ca94d7136c2a98551028611640374a5d82961694751832d0ab23afc0b7847d0b0d29262678ebf09f21f7c2794a1b9436020a508c3031e951b460058e2e8d8b1b9419946af8d16346229fc88f0a350026007843700110fbe23186890c810fb61b68fac87d30dbc53542d389e613e406e853683733a8c75f41a3837207740d141d388be003a0d9c06d179d02ce585833104d208c2002c005090e03940598617036614fc2ba84cf1cee0b4c2ac81d317820fa43a087450dee3b7a1f4c0e50166185c00284870a7e15d42678e77036615640e98bc107d2004c0a6817d1d7e0b4c1f68a2b048608fc7fa43ed8c323b4a0e9c0e501660014243853f099e185c35740b383a606cc16987410e960b4c07281b303a634043a290570bf61a847988c7f000a0fb405984db001e15640c28f3907c2161431643ed863a2e7c26785590292423a18ec4db001e05242ac41d381ca00140e98573090e0fbc30d831d0166289c2ad83cd217628ac120909c863b00140e98573144e121c2ad83cd175a32ec85a90ba83a703940d98005090e0b4c0e980b30026136c1dd855902c60534037817d1fb228ac87a8243047e3f220e9c00503660b4c18e84cf1d7e1b142a48ea303a61b8c1f646c5863a133c07281b3000a3afc2ac814b0d8a0efc2e98e968d8b42d47ec46af9d7632ba1f6c225149103963578d6101ca001424383ed0d5e289c2ad83cd0d8a42ec51582431db51b160728bad000a121c1f684db03661abc2ac8579002632ec2ad83cd0d8a053404386d1191642ea368c0e5175a001424383ed0d5e1b145138cbb0ab61b4451582431fc91b461e68d768d8b03945d68005090e0fb426d81b30d5e1564513902f197639641698353216a052436286270b0612b4007827b04511b160728bad000a121c1f684db03661abc2ac8149144e0d4c1f7902f1cb20b4c31087290d8a297436846af81ca0c76002848707da136c0d98b2e81cb06cc16980e51d9606cc00286af0ae615d4267831d0166004c1dd83bf0ab205340438c8b1fb10c7600286af0ae60b4c7ec8ebf063a089451546af81ca06cc0028487217e004c30e8ebb1cee3afc2ba84cf0ab22844657814d010e02147e786af21252846072861d1cee133c0d98559000a121c75d90bf1d7e0b4c5088a2b223e1a243638243001e05f47fa40e5800a15cc75f84cf0366121c16983cd01ca18941f080b319f6074c0a590e1053e0884775832a99f715cc75f8cfb0dc6176c751814b21c133ee75f8225216a152443d40e585a603940d98f3081cb00142b982d301ca18941f080b3063a3f62660c1e522310c762b98ebf063a1b8c2ed8ea3029635f218ed0b5044a15242318ec91d460c741974a5d843a42ca3f6c03b006e14620e9c5591d923a8c150905a81cb00142b98ebf099e06cc16981d307760efc1f085590c563f641458a2b1ab2090c07241d3800a3afc2ba848705a602cc3f690b11dd6074c52e832d0656052c8534a5da1560a7c15083f50106431a0e9ceeb044a2d540e985f294933afc3238549198117ce1458eeb04a514fe30b83ee8863090c32341b3836600142a185410a7e))) (q (ReplayFast.packedGroup 6 0x1bac465801b20f6278c4fd8a0113da189c3128c9f12fe32944dc84cf10c621a44308b1f14c22d9c58480e50e1a06dc4ca8fd91eb633b44e48fd310de052c15080d118413f4e26785d908ca0f2c1f885010bd6162433a8f9f918e3c0a676c4cf19da2f3c4374f5b8bb608b47e94ced899e052c1508f5a994b19342b486eb1f82218c5638af309ca0aa438e4c9f93f6278c500907b06023f040db8b5b1aad2a7671f8ebe91972a7483d86eb0036189c4658ccd0e122184561886914c227ac7f789c70cee2cec676815982b21cca465c01b0eb641ec31286271f3e1bac64f8ccd11961354431886910c22c7c5308ac30e1227ac4a9897d13e619dc59d82e901ca1ccc0ec9025179e0d9c76f88730bb62d54116829f066a06d40db8ae09197044433b870912a625f41748c8510c621a45908a61167a0fc44658ca501920b3461a8bb30bbe16fc7504f9f8036189c31285250e1238ec07f85a70b56241c5564c9f9f3e044418086eb10d2298459d81d90522327c16c4f9f8e1227e2704c6a70a0a35f20acc36702b107960f28f9e9a2b08b40da4c0582ca059c16145f38e12271a00dca330be6006c4f189ff1402301431086eb10c62c7c0728d5713fe278c4f68a01134e1bac4318ac71a2a26e44348a610b1238244e48bdf19aa076407482f506da0b7a704c9ff0dd621a453085a70b563e0c1b789f520d61a2c76f8ba910dd34562b48a50980b006c5008d570c56108c00d896b140217cc2c489e313da27fc45f893d180a137c7fe897f13ea070c173892b1c121bb432586570cb23bac431886910c2001458f8a6116ce1794835900f1392349c4028d14a01f169c2d5909c9ffb278c4f68293068a34b437590a910c621a458f8a6101ca3e3c72685bd094612ac4fa906b150621ba602c5f30036278c4f689ff137215a43758863163e03944fa8c0512fe0b9c82d4c058dd621a45308293068a34b47fe854b0286052c56b8c05201e21ba7fec3451d9517ce519801b140217cc6ab46af8a563a7a330c06f039e315a2f9c01b0be627d42d290a708e23bac437865f189d17ce00d8ffd13723afc2b889f5068e198411286af152a17cc857886f039242ac1984ffd8ab6006c7fe897f1402278c4ff86eb20b6218c1738ac712d6188452889a6a0b7278c4ff86eb10c625fc82d89a70c4225ac49581c30e362b82854c9ed0aea3afc375886310d22c7c53080e513ea41ac56b8225215e0cc27fec345003642a400d89f5068a0db47fe8ecb16aa122c0a586af10dd42c60ec883c9bcb0a7c6f250af8a92052c87e886ea15327d4853c5a508e221bc116829f16aa0cc40c3814315ae403a84ed00f1f0621bc1158a94a1270a7c198507984d20cb2601c5511806155253ac21d065529962b98a7514ca1c9c52287a902c23ee478350718cd20d74397506f8602073c109408d984a023200dca33003541b628286a720452f6e513857717b540b62ca899697b7348468c489786ce126a00dcfd9003641e2282c29b0a09006e54e801b2049056607481d90935006e59b8159112e006c310870913d61bac431886910c22c7c5308b6701ca41ac8738bdb1dbe21cc5d48b490d8205248074bdb8e12225c375886116ce006c310815913d6218c58f80e510d2298483590e710d620b41b387330cea41b45ed88730b4a37dc1bf906e97b7176c1168a83053e2f6c321846300d2192c78185e30b5606dc3d7902ca0db156c75f85c70cc20a241128df3095e21cc36d8391152941ae2678465180a050c2ba8556a0a70254047891d07f610b25c6c90720a511de77581ba82b341e400d86210d621c2445d893913c226944db8b8d07b2083c375823b10c62b1c528815908ee213244bc89720f13d6e0688f5aa0b70f642855045844a2a548028870a07b133c2794d19839e026a5c6cb8d1a31225e44b8fd8a05f1c344f0500f8bb60fbc807800c9eef00542ec8f76a01f1a2c8804897912e4092602c5d908ca0f2c6028b70a00b07241118252808301042174fcb8bb2119446348978b12006c31088970c96198478186eb10c62c7c38489e11a3326945dc89b6912f225c54e4c4f88ba243a44bc01b189e16247818225200a162478182250d5e225c1a38a94989f006c31085891f96313c8178b6c989f16243578d19045a08ac8178c4f0b0e1174807502f89aa1c247f74c4f82da050c2ac8463112e29761508a5d189e002a68cc5890d5e34642c3845d121e191c370900f8ab2052c44b4d19828605bc68c46af8bb211941f786af0639402e0a1855898f30a4c63c806e9f9706cc1448471044a01b47e550058bb607247e9c29f1fa53f2e7758fcb10253fce370854521693f2e1298a95036e072410788509f93289c1458fba803728cc00d4f4182923a8c7644edf89aa052c1508a5d15fe0ccc2d5822b00152ea62ed829f175123161508a5c8037006c83c47758cfe0ffc2f544759a4e0f7200dcff308ea006c32e8ad713c21c3476f8988803711d43158ff3003638247a08573046e1dd44624f4188ea2a72781cebf1e812f3e2ec8465179d11d600d8a3908e93b7e0a183491d95384675f84cf1976037c80744759fe6006c3158e09204a1c4438488bb127225a47fe897d1aca0b9c49586ed10c62c7c59085e51d8e0abc155847502ae3c0a56eceeb06da2b72704c65f08ba130c1f2857109192ede04a80910ba1) (q (ReplayFast.packedGroup 6 0x1782069c007000a006c4658627026a0172062c4d5053a040c77685430171001e00389e51196001c21a889b0e22262c36781431d95001e00d86270c4a108c0698007086a192c0fd81a112ee27bc21f84df0dd6218c434886b0a2e2c7c5308b1700ae25342f08b3d05d2065c06283b5022e0f74022877b0fcd10fe37581fb0a2e204c2b589b08343006c31388cb01a610d432581fb113605440d0843f0dd6145e33b886310d22c7c64e8a611686178c2f08e690d7639cc59d81bd038a095c3c287b8887f006c312862703f6232c0698007086a192c44d81510342145c4a78c8510c62c7c07285e1087e133c7838e4d1c8605ac5d58d6f0aae16f431b8ed7225910fe325894f17ee0714642886316420ba447a88b51262226c0a88717136644b41ed801f062a1e1474987d5068506864bc8975121a22543758bf710c621a458f8c9d14c21aec6f48b3b046a068421f45178ab615cc5138665102510d646584350a2e10d400380d31196156c2b9881392ee25345d989b0886b0014465801b0c4a204c21a882f00d601b422e8c3f097a322c3708c65170520be4658813200d10d640980051196006c31284d5179e401c22e8c3f18d210d422086e321f1204e00380d31196006c313855b0ae615dc51386eb10c62b1c51b888110261c444b68bbd1289204e1128a2b1025208e5ce84c7093e1902409c287200a204c40f8823176620ba419c96d05d2251240fc225152913a62bb8ee50e51001e00384e913e1200e513871f050e0eaa274c007119613a4340c66311361c4476d899089d3006c31388cb000a1c444c88c65026b0d2c51382871fe641142ec8cfa80bf319402ec7111321001e00d86270c4a232c02e89e513ce0c340848007088210f429286eb1fd626fc431886110d62b1c5b3882d0a0604d4074805f0cc6226c0ce8d0702be1c44769898a80bf30fc8034007861a011c02f8feb137e1bac431886110d62c7c5b3882d01ca140c074850102660fc40c88006826b22b42ad8573144e26bc119815280bf0c3402384d500be198c44d8579033a04d409980db02be2bfc401405f89aa0c340238005179e017c396834b146e0d7c22e855721ee2f04098405f861a15dc5138a37050e401440f80f9026204cc054819b15fe241c3f2405d8036189c1868625008e13a402e864b1065017602e84e90cee006c31386251196017c375886910c229845618b67167607644e0859519de1ccc074889680bf011c292805f0a2f1cb41a5903e80bf19dc0fd855b0aee289c11986eb10c621a44358b1f193a29844168e6919f22cec02f84af098e1af42e3848f04ae34d202ec4e90036189c31288cb061a011c069805d088214ac21e85250dd621a464e8a6116760764340864b0a2e28dc2bb8c3e8a2f1bac430886914c22cec0ec8863163e2d0c435882d16ce145c39646818cee338c5fb4517861a04242ad8a270466199414390050426221451585170d022206409871113051a0656381528a2f220454a8f0a82a7165467784e50b96054c066405d803618944658681069628dc1ae835f00ba15dc22e8005091a10d425e8c8b0dc22e0c2ab8bc10a2d1a06274801b0c4e189402386810c963f4a401c4c70aae154c5d68f148d031a0439688ca8d0313a400d86270c4a232c186804701a615dc5138665050e1bac4318869163e298459d805f03b22e742638213093e2214322467f9c76066c5c645998296020a274c01b0c4e189446580d313de0c34274834b146e01742bb845d000a123422084bd19161b8439390f7074234ca274c4e90b3214943758fe9138621a43ec871114c203a44c785ed07db07641f6459989d20c3402385990cc6226c0ce81350266057c07486eb10c621a44308b1f14c22d9c07285eb19de0fc44e1844515fe131a2ccc0050e5a15dc51382870dd621a453085ed0bd607641f88213088a22145ce84c7093e1912274c97911ea22d449884230cfe1a04274852b0a4a1bac4d98fe91386218c4308599163e2b1c5b38d9719de1cb4325889b17ee17840a881c5003e1dfc0778a1489d31a0433f8675061a011c274872d1136067409980e90dd621845b38cef1536270a274c8f51262108c2ad8573144e26cc3328df30dd60014431886110d62b1c5b3882d09d203a467789c309aa2f3c07c801689d304c409980bb032213a42e585d107b6166c401500f8a5613ca7fec4cf02593f4e375867710c621a458f8c9d14c21ae4257805f8cee039402f4e5b91361cb2653cabf1675327e25286ac81a7232c00d8627194e327c65689f106020d6c72d83010396034c26d84dd1141034e069904c993f329c00d88cb0c4e327c4f84ca79196006c313835b17b6329a76fc8cb06b6006c3138301193e32b4396864b17ee06dc72dc2c10dca31e61ad82c105920a54069c35b0e5a198c44d866518f2034c87b8465114131e60a18d3118f132b6180835b0ae6289c2bc81cf20fd327e1ad8bdb0522327a653c72d0c96318c04d4c9f8e5a40a406c889a9843131c2224bf3995a329a465c01b0c4a189c83d88cb13da278c4fd8a010c9a327c4bf8ca51372133c610895505d232145f9870d10c621a443081b7132a2c7c5308b6701ca3f647ad8ced13923f4c437814b1cb63bac22e8d9e9cb70a840a58a95065a09a411283711d7e396a676cbcf10de052c76f8aff06e20dbc7c14c21a0f6) (ReplayFast.packedGroup 6 0xe243a24bfb810e004c22f814d0ab12fb60728bcf000d2fa67f2903c979f1d2c6684bad88e6400a59bc2f1020d2ae604380850d51231e34e8d3a918b12a470748b592220d0239bc463118d039639b80e5000e22d455c87b98e8209c43dc48b581ca001c1bc87428f97118c473473781ca001c3a0873d04e240e434e838b20e9072689780fb05221f2a072d03900b622d43138007118a19d434f87370dd6218c4348b1f14c207244f589e1155a17b42f580e503b20fc409a8a9a8393016c0e488c50dd621a464e886315e62b1c58f870d130644ac88b8ef3166d2e36005800d1d9a20725c1c30103960b2259bc675131222644c7891113062c246f48ca5129f08e41a048c5916a001c462894e961b0c0484c48c580b622d44624afd8e1a262a526c1570681232e22e8a4c918b189c00388c50e89072681c88b500b6189c00381c913d61bac4348a6111c6232c23887450cea1a7c2f68aad03b22a6a465c8e313d61bac4348a61099e3afc143894f0cea1a7c2f68aad03b2232c54d8251048628aa54dc2f51f620b624a7c74511c70dec3dc41c9800e016c31388b5118a0722129c2870751072626787450d3e41d4471847117563ad40a3813d08ba18c431e807f00de0724143825307361412471c7450d3e41d475f82870ab6133c375886315e6445c19a88cb85ea0ea40bf817d05b615642328fb0918b0dec1be8397072a003c0058769001a207401a8017206a3f0245ac05b0c4e001c1bc808705ea1d1428284a5208e15648248163196e436244bc06b0916300a448c9b7177a25f2427c69506f61d0a409cafd161a3c1a402c38700fe1f9e26e88c48da711f42ac433b9c6a0cec65e46c797563c1c0c390148d070d1478f8f8c8c570a840dc462588c63e7a25dc7490c49016e02d800703ff1d441bc81ff11060e8634a8f2287272b5c1f741ff8e861a1c4f8405b83fe016c4ed40c58ea22e4a02dca33000e016c3a8881303fe1bac435882d10c22d9c4348a6116fe218c5638b1f0ea21ac44f2892d116226c44e089f3110240ec1c9884b09ca0f643108aa312c638e45c985890b9612ec2e3405b83fe001c3a88a6513e6204c4e089db09be1ac439886eb10c62c7c07288970c56108c45a837300b60d1478f8a1d19ee0ebc36686c70da60a2c3a180c507421534246405b93ca1bac4318b1f12c638e44308b6710d229843df88b1125a25dc7ff82e7038624ac40288910cae1dfc02d884f0fce0f741da8aa30d0617aa45ac96316421d4453289f313b6263445a897717262cfc1768f230b5e236c7b548b585ce238a44bc0070ea229940ff881313821bac4348a6113ca18844cf8b610cea31dc81c48959252414c48a482f801a003c40e439393b627944d8899f13820e4c1fd83d918f616fc85d48138b5220bc40941b98a8606e2440d06513e520be26a81dd1dda31c4798869521492086866800f17d9207e39e86c117d1204e26a85a903ba31c479886950a7e00223dcc38b155914fe2d4818b030e1564776853e8f6f0c341d8477b870a2ea40404715899e154c80a84f88d9f0e0c5e346258d0e1cf2031c5d908ca018a220c06919750e86708806e83ff43ac00341dd8b521cf209cc37d0b5e1d0a09ac4db03b903161b987430a86287200dc0f9006d001e00389f5000e278c4f6801b13f627fc48088bf127a232c38b86250846189c0fd853b03fe25fc062864b113605442bc81351372133c09c895505d232145fb886310d2071458f8c9d0342039472684f91c862eac6b785bd02e2361c75086bf0cf2339209cc0db1ff904d6375886310d221b45fb8b1f193a29840de81c50bc204d41ed83d50efe016c3db87c70fd61c540d082770d761afc33c8d8702723c64077840103c506865308c9d0cf617b412b86ba818b232c00281a1000e07fc4bf89ff119626e4062895501920ba4367897f12aa26e42ad8bb2818b07fc00389ff1196006c312862719a203141868047000a401c396806b187e0e8422088208d9f2fec83e40c593f627b42bb8a27146e08cc143900513721bac4318ac712fe156c521810910d620b44308b6710d2298458f800513c6240445f893d09c613941ea80bb019603144e48aa30d02365c09a877f0efa165c33f875d142a07860f085ec8d030334281467f8cf61acc73a8a14818b13545e780c510dd145e112881f145621ba0ffc00713c63b7c4ff40c38186007a0a9c573099e1cac39383511a42122423f805fa1ee3c1a003c00713b6001c465805f0cc6226c76d843e826708d4155405f8036189c465800713ba277c4ec867700be1bac4318ac710c22b0c0a981ff026510fe388898883ff25244b9855b0ae62ef44d6415386b632b4396866302a61ccc388836703fe26220a9c35b0e5a226c18085891fda11c426a8c790aa6072c0a088a080bf001c00d86270c4a232c4ef89d913ba19dc023805f02a62cdc44d819d0cc610fc399871106ce262424a81430dca34c443d443f9fda149461641538036189c31288cb000e27744ef805f02671c44632898880bf0c3402381091152156c2b98577144e26b451b82330cca0a1c80286eb000a218c430886b158e2d9c4168153137a13542928bcf103a03e433f8132800f001c4f8800711961a0402f4435913615e4367872a8343133c2b98f0718ca401c069c45d21ed017e00388cb01a6017a09ac5e3003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca738ce7119c90e961d291348beb10dc2fa47258e4a3d5a73ac06d1d5124ce2d889329c6f01a471b4d238526348a013c2a3004d2e360078b8c95370ddc54d4bc986de2f2250dd047143539962788fc49c73063c7324e1f8bb2428a709c4db1c3d2fd62ae8bf498cf07dc633477b8d3e1dea706c28720dd38267f184709c0b063c85c4e0385ea3efa6cfc4cf1b3d37861488e8a9a771d5c838484f8ea2213a672c5732079283e3708a0e99130bb4826450d894e143218fc089191105f618f910a82bb05f40ae4a77877629da3aec2511bc107863bf877d142a07843ae4ce38e2231f44ff493f861a24fa33dc77d1c061d742cb90de83c319ec0f04beb834238124a6c94d19222faa668c31306164022624c3f11da130fe23f866e97d72fac3aa894c97d72fac0108aeb0dfe0bf48044beb98fa25325d0c52f18912c4632586b895b7447c40386469513177c158494d99ae1bea412ca8b16d632aa40fc305061e406a37dcd5722391bd6126806e84bb0a4426e84db162234d4567409b8152057c07140218042097404d84cf10ca15cc37a84f5175613cc0af800511363f1229fc3fb0972209204dc0210136187c61f862304ba1d1c3a08ccb1ac233443258adb094a2a242ad89db13622e8c4cf44bb8192253204dc09b0c5230fc12e80210e8e1d046658d61174237ec668837d15b6129424f8a89144e1c9412584bb0df60c440248445173e136c5fd44bb8e020ecc297819e8137026c12e8021187e332c3a3874104e2187425d86c114d2207c5f585770af20cd429f481b8e0204ac29947cd8026137415b85588a7f317c1c58fa71e02208421b800b10f21b94713881d10a2206c17187cc813730fc12e80210e8e1d04665853f17e62b6c2528a890aee32b4690809b04ba008461f87470a7e2fcc665874115b612945448cad113e0bcc04e4a898e8e1d043938cdb151132b62bb8a271a42093c3944c8f8206389a401ca270af215dc17e8d61146e0a1c40183b306ee067a61fc02104ba2f6e3aa8cd1207d2ec63aa8bdb0f852bf661f82369513404460143238a7e35843aa83051bf60d6c3e18a27113e093c71f83230581231e67789c08a7f1d4c1b08a271e1d0c8e05580e284bb0974141cafd13d5097619188c70a7e00841418ce30042097469d88c780420a0c463862319ae406a463ccad0646355c4fc89a51402271c3fac3fb191e2cf212eccad04b914fe01084d51762135429f802084bb1fd47ec825d08e2008431183231512231c23884d50aa21b9c44785db0a363dfc01b425d84ba3f62671c623203530864fc867714012df604390d684bb00843fa862306460bf412e4a8985360a746be425d8366231c46d84d51eee382454485db1afa3dfc447825d095232e2544c6e720423ec4844800891b7122c33948c79aae278405889b68feb0a0c80d478d80fe020c04088208bbb00ec0418c2085070a4401082f30fea133c19182831c261b9c3c6866b184a001422088c70bba06bc0d48a931d3a2dec1c580dd020d231e14886e717f60f247d38bed16011e3614884cf0b7232ec6a9862321b61e3437a84f701ae420401c8a928f1b231c3a0428385220bcc2678b7d0cd6001414185291e763d2c27984f711b615c480b8e271512041c3c68f3e95130a44042837703f23a72141cb7d0cd6001431482831bda15c475f81cf15112df614882f3099e16e465d8d530c46436c6be8f8f01ae2df475f4cad99ae00823fac7f519ca32b470689f2995b33944f0832313f21fd47098a010cee1354010862919c6148c66e851307e217ac41f8b1f0bc606dc1798cac99cb1fd47098ce49c1b3834709c4d500420c8c70986230a7f322c37a874118b21cf429f8af504e20022709c4d500420c8c3148bb18a463bb4289874f1761384684088d699cb3f5c6728e0d0fe9383e1ec89a69c1b008426a85b90c460a4437385d91afa3dfc081888f08362a4c2ac8087041640548154ce58fea338c7eb48c78e7a1a7c34e838b126e10dc54947f58646008467289e1136e02c431188c713e502c64e389f9127223f445d89a507b20fec25c87ab226620942c985970fea1fcc58f8a8d151617845b0823b0161231e67283230042447465d86e109ba136c4398e0d010e1a7423188c7112e1f2a706c29105e63c045808e9d21ca069407d809c905f002c4174ce58e120084386899519af1d3c5c94b6b836e02ec5bd46cb8e624092191d03900422dac30f8ce50646133c65d90588647008481c8b6b19ca278c30e89a713720f64500861f12d615a4365832312fd1b2e01090390c3e1d6466b86ca9a77147c6454b4587b20b0c16080bb036e2d1269ac1a500711b2e182861f0c3a2aa41488cbb0a661b8426e84db1502107469884630d120fbc36584ac9a630a447be90e499171354645851499cb008481c8b6b2049338e0108cd789aa32ee18285b9052244fc3738e270bb24202656ce130139322e289888f17d931e6267857319ad316639e8c590e8104e655c813898b3231456d4bed8aa238342ac4021804227c40038bcf004244422a2ca270a8a199487e40cb88e2444c2a940c38196030a15bc4a508d103962b987148043016c3138bed01ca001c3a58dfb0e7a1d0455c802115b6129460140218e96310c2ad8a2721760d745ed8c590dd6218c5638b1f12ee00844ed892d11e226c415b85e2985b) (ReplayFast.packedGroup 6 0x226c6364d7d8c1624dc3034cfb894a12843034c3f8c1212a43054b47883200e4305425f84be0caa595c29f01012c561508b468d8b28943628552944b1694113821d14d602020b2c1650765253645481490fce2d2403f48a9810a021c6564139827212b42d48ed51299197e1c18740895b12b432f903e903f1cac1ae8c3f1449197e09c84ad129a16ac2d38c910cbe2c5440f88a88cbf324409c84ad129a16ac2d384d505f222a43ac858316de32ec417828506ea197a417c8511d3a21246b68e35004a20ba454d11506ea1a9c7228d7d0eca17642328cfb18be44e403580690ce51e2e45888f1125a1e2a43bc8a911d224943c546df807600dc28d45dd9612278a2c1c30f0eb221da256c36d095a143c14c82f902723aa435384d5195e06bc43e87651fb1143e3aa87250bf912b609c82f9160604141b686a71d520a6419b84d50a1e2cac28287692046117c20885590aa2050c2ee85870906121c24584ad026a160c3ac828d0c3e1b7a471c0ff05fe238c19b4dc783d608626a5d07906612cce14f8e4e8a1f0bf45958b3305fa2cac2874c6b8192045a603c44b089212042634bfd85fa28325e4c559180e154a5c3c2fd19fd143e2d385ab0a1e1da45fe43bf88920efc5474b338b4e16ac0068b3296570a641bf8b2a95a71cb42468ee494c720b46e344e981fe2e1a126c24d1bf110d621a84e891c71ebc16e487d806e00e416e43239dbe42d209cc6e900ca04e4191874f06e61d0474585ad11c5197e1d883ab0be7059c0cf4323827227242f98c91138104e609c87590dd2019478583231fae04e41918a3313e50c8e09c86e900ca0a641b684770cbe313c17c82db1d521d6459a8ab115521d940fc861d010203dc29941398dd2019409c8d4b068a0c14191874f06e63cf45e483ab04223d82191c1390dd20194191887d1fb1044608889ec90fb0c14149834505860db4580876516aa420209cc6e900ca21f4531874f06e61d0409c873f0b5a24dc7804aaf9eaa1c92531c87d1fb21ba403287550bfa3584513824b1f75284e4b58a6312a921f63748065192221f43a78c6b0ef63c1243ecc9119c22abc37480650ad20db414c82f916063aa43b2847701d20764235870912fe27b44f188bf120224f44fd864d1d5a0ff41ff8a1312d62104418883914a62a345b38ad310fa140c72b8a430e3a165c19e81e094272c0c1b68505204603dc4218955066a2ef4509871c955f1ba403289eb13f228041b682f916063aa407481d90bfe2abc59d4f1588c6411c2ab4f0b9d6a31c4782ce8b18353c0617c83bc9de71694535885e997b033c07a80b8900b32f44028c1a997b1dec006902719793bb6465806e94e719cc46d8a7299f7136c2328c6919f6447c8508b2e8167381c0378143016521be51a886e9dbf15241974c1b8ed210dc60d4ed19d4608c2754c29905b1358e1fd8d629d1716bc1c387409c6f13746574df1832e172a6cecb1f158e39c25fec29917f930966128d989a1f00cc01780311d5913a6274872699c70e1c65e477b8ef60a840a585a2997b05245a48805810a16bc6568804812f14bc3118096995b119418e477b8d3e08ac3bd85d908ca1922635c5ad1e66118c34e8a83208e41242ac81b311b60c9c3224c5f8366236a607c7531f9236b23b2c5d90ec91eae231900b07250196032905f00ca1eac4bd899105220bb4887874b059e0d6c65682c080cb1eac607832300ca31ac19180651c312ec62f989c880cb25342d685af00c90c8e5d8832280cb1d3c1828379179601948974c0f92da37c44a685ad0b5e1d3c62f8e35181e1cfa617c3091a1d1eae3d5899120ba38dc8874bdb85f63e9237ec6230df92ad636e8c2f0dad1eae67187ab13162ad438889ec956b16bc2d6898b0e1a27ac3a387e515d227923d5cce30f562ad45ed8c6b9aaa264a5edcc9113192ad63d58bdb1c311eae2d785ad0f5632f43a7837b0e7e1a7c4c647ab9d1616b42d78ed10e9e162455a87ab11c73dbc1bd8ea88f570c443a788e3187214bc6ce87ab062230e42978c910e9e0dec39f867518d51eae005800f001a21443d5881c91c70c443a7870d11c630e439f852f0cea32841fd89a4956b1d3c2d785ad05462ad46488dfb1b023b7c3548efe9dbf3584648874f06f61cfc13283b1075e0c3c51b835d0eba075c23f8a0f144b155c05a8a249da71c344e34ab58e9e1c3455688e3156a1cfa768c74f1d3a0dec39f869f13613a2e5198e8b1326355c2d685af1d6a32f270cc70d1c313a2e1518ed10eb23a2a768c5ad0b5e3ad4766c2f906f244ba75ac37b0e993a76005800f1d391d363a686950e7d2146005800f001a21426cec9dd13420f645da8a411b3a2052754cf050e7d3a7600688789d27188c57c4d9d963e3672745cb351c45121624284c699c725344c8870d19c627f2738cd971bc21dfc6ee8e549c6f2f3c4f84de18ca207142f14a5d899e29720e4cf670391221644281d484bb135412e4c8f8022323a5e6c2a1179933b62b98e70966716ac83b47258e4a35321acc3591c6d0d3e1a78de083bb1a5c0ee85d3057e2ccc39e85b30f5e183c3f082690c92408423f8c8c988b3dec6764a5da19613ca401c14b14b917763aa8802860f00d42ee41c9860e0722442c8851889323e14e8c8e97d315cc5f44d3185da34c245ac89911692f363718bcc957b0dbc55e40b38526)) (q (ReplayFast.packedGroup 6 0x66c60a411d88be133c2d685af02fa1a345df8ec30e72098478384f30a6e0a640fb811c84c33afc2b88543043a09fc2628605065d05f65a3817d0e9617f20becb4706e616b42d781f319ba117c26785af0b5a3c1c27985370252048c068817d110631744288ec3002e12e433a91051d4105f604085d5168a1b9c130855702fa0ea25a3c3730b5a16bc0f98ebf0ae2150c0dc887b0dc60a8410e8c5d168d32b662e904297db27c461e899e96672fb42348bc900d62f02475c4cf148e1a5c2e98b330ef60a842cc88eb18ba32b25cfc5ad0b5e2e7a6fcc5710ae63aec33580051af937be0f6860c977f2efc7614dcd852613841a68241066129ee3468a7a9b43133c67284f301c206e43f34d5b85363f52689cea5180d33ee26784f309ee15c446f80d10bb20c1a63fc10f05c12f4e2678bd298bb16b42d7800e8b33133c2d6869d08c618942ac85d90b312a76005800f006909ee10f827b04e5281629684cf1d3e03741858a9d0a5a0c2c50280050e052c3e2948b0e98a314b47734c2b9d6e0012607cd5b065d1bf629486fc97f7133c8748f0688bf1d3c22f85ad1725117e5fd845f0dc62ebc3a7800b06f61cfc49b8c2a97f72ebc3a784cf17f616b476a873d094a2f4222fc45f099e314222fcd99175e133c5fd85ad0106117c76a8bd097f701f45d7874f19ae0de417c85a90e7e354487d4bcd86f20be43b54baf8e9e16bc5d74bbb8d3636823e5c6990f952e7e20c8d7c973707bc17e8f88968b33ec1e08d7c952b3d8c46b46ab8d36192221dc03b0072020421d860d0ba61aaa50cc5590aa2058c5fd48038366200c2d78ed4919f07dc2ea8608900706cc09c874f06e63b547788fab057e16b4846476f802a003420c86a312251bd63b4803b0dbf242c42f46d38616233a0f9c5d7053e003481386a303e51a4635180810812342a347c38518fd104e35084130c0d18163ae86d88bef07dc30641b3827206cc2e985d70baa1b8c1b682f920c221f40a583248a97099c58a41b38272283c0d94547810a01fc150832489771a440064433847e08c218dc54d08b221ea0d9c31b036604e465786e509b613542a58433097602140c78333169206ac3558ed8897700341138333086a09c430b8419122510ce65784d509ba136c5cd81b2864b3b44199426184ca0984304431b836604e48848caf03ea411a165c2d10ffd06d6475846511cd06ce09c81b5181e0b2c37085d70ba61ffc0a585a505a215640d9808908aa0c6a168c14b0da61692165c139036a18441688f3105950b4609c81b50c222864165868f19f6181c2ac84130b310b2e0da82cb027218441c08434836b04e41928089036a1b842ea85d70ba6020c0a585a50ab211f416881b30637161c118816f15290b4619281b50dc204e42eb85d50106052c2ac84a1094a2e742d28b9f08fa156c2e986e30596289c7728a9504820b4430c86170bee373418d43eb897625da168c60d05a207bc1608e31063726c44cf89db07b21dba0ebc46303ad06d60da8605064a04e42198fd903af1a6454141b58596181409c829f0dce0fac19281f5187e186430b84330dbe0c9c18d8547036a1cac39686f7049e075c4d889db168a267a36fc555053e15dc5138ee504420cc2302c2cb064a411c71b86e71bde020a192c139064a1b842e986051c8a052c369c6d318b90c961658d77059604e41b8836f086a418c19286df09b6137426a807f0de91b7e09c8617064a0b2c401814902960c9c36f847118be28aa401c1390c2e0c9416585590aa611f42328c5f0b0e40840b6880300fe1b7e36f8e8a9433136c26e843a886b35f43d78a7d0c110c9609c8e4f059604e46bb832487d70a7c70a8545045a1cb4198814311350c9671b8325195e1b9426d8037215a00e421a86f705b90c9621d84db0dce0fac19285790ab237e41e08d1285970b2c09c8a0f8c221d64558443b807200ec30543eb8aa2154c0a48d7d078200ea165c13908760b2c3f3860517750b2e09c843b0fce18141f582cb1eae3f62362c413143118163ff8138859704e421d8fd907d604e421d87e7129a317c78282cb0c2e3c0221dc50f0eaa2bea1f5c1391c8a0fac7858f771fb110ce25284a117e10fae7bb85a5027210ec37284db179a42b433583eb0c2e344c0f986050d560994507826b0d8a0cac2a783451dd60d1c21981d7061e08621f5cf77179a19ac21d84db0b4a132420c83ea979b10ec7bb85a50272253476f86f589b604e481b803b11d63dec74e443b8b4a04e42a8855302923dfc831843b179a3f54856443b944a3ddc53583c1068e1bd419590ab0cd610ea7bfc55302923ddc2d2813908e22db41a38b55007200ec47580810c163dee8438e8a9eef1d542fe4f6b801e003436f4f618baa175c36f4f579a720c8c62f4f3183ea30fa78cc9b9134e25fc4b58955004a278a785c5a50d3211c45d480829e0b1f9c4a682cb001e003401d8e9c9e03003c7454d138c16181c13786aa8deb18640f6860a87d704e45e690ad07d61b9c68986ab0d8a289450781430a9e0cac24686f49dbf2ea434d800c9d3b3e5c8094e8b8832404c34d91149c9f174c722857718ba1ffa722c1390b4a1ffa0f9c60903e606ac8a58ec29a27183c80981ab22950c8e2bb8ee5144e15e444d8225064529be53786e5092a198c22e872d1a261552537c6e71fea29bc332872c9bf3) (q (ReplayFast.packedGroup 6 0xd34036829303760e1c60d80e58d3a118c541859881971b1408681b500be133c1a380cb0996322c29080e50cea1a7400482830dd6218c4348b21193a298419c876f0d8d106e238855308360614156476f8cea1c343b747cd899e373a3b7c98f09722f0c35c433982e225f445d893911fa26944fc899312a60ba419c89e107f312e486e8e5f107a37a42f582570efa0fe43c444cb868e032c072867509961bac43487390d8e1bac4348a610e1a19d45b089848e7329844d28b61138d132e02f834701960a0a20ec10d036a017c2678a1f08c628642b8841d099634da072c10d0ff1032e08681b5099e15cc0728e5101950d1e362810d036a3c0c3648373068e25345aa859918351b262b9866522811b1608681b50c4b1a7c3fc40e5899e15cc072847121b5043622f810d036a220c3bd89910a1a443a086c1b521d60432286c74b19d104362d785ad036a143413f909b036a09542d486250a1a09fc2c4810d0d8a1b1e38689808d8b16242d48625036a143413f8255021a1c34375886116ce2ed44c2410d8dd621ac416886914c22dfc47e89a5138e27e45b083fb19aa394c25c8679085a173c0b9810d124d189602f85af0b5a06d43f2877b04fe0a0a286c5af0b5a0b463bd8c1a836b117c0da89f08513133c2b985510aa6050c1688a4b070632a482b8e431e1109ce14481cf043506d61398573207206d413986250ae61fe433a850c8c4b0dcc3a887408c0b052460d450d99ba3712139c273036a0312139c27300be133c0da8551111e154c286851b030a10dc25287f88a1b017c302805f036a133c2a8855304e61434298c715157214c2286c3730b4a050c0a481d310be0a7c006845516b10c8682b87f885a30c84510872c84e7133c0da855101120214408837b04e633f43a0893704d61c54158c299199e230a139c1b5099e15440448811010a1c540da884f099e1544044881108be0b4c02f850d0dd621a44bb89f316fe225464e886316422bcc66e855302860b441bd8255010a3c1c27980bb1c8604a4091827314d601bc42f846b044e0cd438e8fb7056215bc458899f13de276c17381c51a2e2f820dac1b500be117c02d85af0b5a107c34a8751050a2ad2113c29f001a089c813832a8c0b0f347f345f5956e10ba13ec00d04f906d60da9039036a09fe3a58c42836b117c2c481b50ab627c43758a6310d506d622f827f079a17d40da827f1d6e2aaa13fc1b50dc6117c13f85a9099e3c1c27985371f4604a416d41b5836a09fe2d785ad1c0a0e148139042836b117c0da83cd04fe17d666e85f484ff06d47dc814319b228d41e6845f099e1b9c13f883b0c9617d64f884598fb61baa0dac5af0b5a06d420fcc5d211906d622f85a9099e017c2d6841f036a1b9c0468b2a836b133c1e5854d08b221ec10e881300dd017e0da805f0b5234042fa8e09099e18122fac6970ba616a4347862514be17d2316c9e112fa24ac4b441b580be16a4267862d036a1a8435186c50aea15c441086c7030e062c3e68bc915c600547cc46c78c5a1b1402f84cf036a1a8c2d486a10aea15c441086c71eba146a363c4cf082a2f245998147150a00ea362c1b50c5a017c2d484cf0aa2154c73b87151bee06147b08ae30a2a105401d8521056e01b426786e7052a2f4a316c05f0b5209820dac05f01c316a43fc405f80be038426781b51a023824302d0db0c0918ae1c587ae8c0b340436385f78d2e34042e98ebf0e6e3c84197c37d0fc106d602f86970ba616b42d78329036a0cbc4678b9e865f1a5c2e9832f08ca106448587af04ce0afc3648642865f174c3558d5904d20afa0dac5ad0b5e1dbc02f85d30d2e237c19480e108be133c2fb8419065e004c2328a2f036917de3e88d7c865f10641dc832f19c9017e070805f207114c6363874480bf017c286c74b18f1017e02f85ad0b5e1dbc65684bb8ea235ea02fc0e1212e017c2d685af0ede12ec2ea84190a1a16bc2d690428a1b1a8c2fb44bb80be16bc2d680e1099e2e7c6be8b45077243dc784903880bf038484b85ad0b5e1dbc02f8cac882711fc396405f8b5a16bc3b780e108be017c2ea8c2b14ba02042988f0680bf0384209845f0b5a133c316866b21fe001420c83c100bd104e35180e119da3924197c4cf0a1a0ee41e090f71e11038647580e0865316b42d787e081c30384130431d81ae3732114c5d50d8a003a08ec3850c560202070c5af0b5a1dbc0708c0d099e175465740e18452047426780e1000a39dc600866a81c3047422f862d0452133c0708a4b0d420b445e481490ede217a13fc29f00550386114868f08be133c00980150baa1b1418e800f08b20e1c0a483251d920a4c775828701c109f662e885e84e70d1c13e83a8845316b408e845f0c5a08a48288005185633c487f8c5c845316bc2d6876f195a117c2d785ad0ede133c1c281f3045202040a58bfb0a6213ca114c45f099e0e140f9811d0c5a07b43518d6b0baa43fc1e08557028608a43738ad30652192c1398275226108a6335848d1dd60a04114806e83e73afc2b88543043a21ea08ec4cf023a39dc13f85ad0b5e07cc25d904b0d1a35f47618d0b1d7602040a58d9e84ff1a3c86d8e7704fe0c720f9c11d0b5a16bc66c81f3209635f42ea8df9146a3a5a08ec11d04c109fe2ea841284c31a3c525838305321a847a08c1a81c305f429b80e082fb) (ReplayFast.packedGroup 6 0x87605a87f8835b017c05a8125029a15cc072880482a7021c2318bd0829b189402f4125816a017c2678a1f08e2154c09284411f1e053430287150b7201fa0a6c0850ef60532092c0b50352002205ac0b502a6117c04685ad016a15c426381250b52017c00481ad0d3e237c37185d3076e07cc05941ad8b5e40620a9c57100be0024267852b09ee03440a9869f11be176c67d40b5824a16a402f8009099e06b405a86af08823e3c78390f708ca11745ce82d300de16bc2d6805f0012117c059821d0ed2003454e8e0c843b020410f85db052a33020f9c1eb14b106d6035806911ce19cc2329122816b049404685af0b5a002422f84cf09e614ac0da8883155a38d46b6833b016906d602f869f0b5206b409284cf1e0e43dc1698b9d08ca0024279852b08be02342d785ad016606d405580a707123ea20dac4cf09e614ac7838e43036a07cc04041ad80be174c34b8329024a06b20f9c06914e644020d6c05f0d2e174c004845f099e13cc7838a4721ee02ac2328081043a06b447b41258b5e16b4168805e811b143402fc45f13e20024130805f024a08841f2808d079a07ca046ce65099e15cc2a9855121920232130c221024a017c26784410ff20a44373827d04c2309455c857117a20f2415b427d8ff2133c79086a10baa18045e48b3305c2061c8664261824a017c29842218442049402f84cf04c21fe46128ab920ae2f42130c2610aea002411083e507c2049402f84cf1e421fe4350882117922ccc7368147150a1e32130c4cf00be15441908220844f12841e08bc88443049484b800900be06a20ffcab90839074e1868d468353133c80787cc824b117c4f8812500be00240d483e107ca074c66e81ff1d7e13c46e684e1029606dc0e68bf7103907fe00483e507c2133c13e855083a70494004805f099e15cc3578288835304940e98ebf0ae207fc0d4814b063907fe149834d044228c20d4c1250526074c75f834d044e06a422f805f03fe00247a58f651436020c1e28a4b093e34640594227870a29d20e9c05f024a0a4c26785510aa60524113806d069a09840e9827d856e292a130ca251e35089e26785530292154478386a508aa3bcc1a2822683ff0a4c26786e714961a84165412588be04944f841a9870e05247514125835215cc66e8125079a1162092c1a90ae23afc02f8009099e04940ff87f905320e0c6128ab90dce368428e8eeb020e375446182e10ce208840fc41ff80be0982092c1a900be002422f84cf0a5613dc092827d0ff21aa4254849f03fd09f60d485750ae215cc33589f313de276c7e081b707e90496004852b0ae23afc2678a4b0d42131c13e8387029215645e483c11a9e21ec775819b024a08fc1d4427d8d1e29fc0068a9d088906a602f81a883e7337422c41a9899e154400485a50aa6050c0da90571495054e2d785ad18ba003418340b585d23eda046c23719b619bc65b831a80bf16bc2d6841f0012023439a805f0e7616bc2d684cf0d46054c0f983e107ca336405a827d0aad02d605a8081052a1b9c0d48a171c0e089a0f9c153011a002439a805f0e7607cc13ed039052606e20f9c1530b52117c004808d0e6a1a8c2d784411e96067c132873b099e3c1c34190f7173a0b4c05983010761054e04680090e6a1cec0a9805f1f0a40e20a9c08d04d6002439a805f0e76054c58a903882a70234004873500be16bc2d6815307c20f9404090391dd6089a0a9c08d00121cd402f9039011a09ac004873b099e13cc783852b1c86303a02fc57302a61c9c395805f04a219ba08ec3891ece3a12046c08d0ae616b42d781f30022004c005811d207107ce2d785ad04fa02342b99039070a07ca18dc2371a423a62169c3c11ad109fe239846f0b8d087630d81ed0d22175c30441ff888611140238626811b023413f90388167189c0248446811b16bc2d6841f0b5e16b41c2808d052607fc70382270656087405941ff8b52133c00486af07ca3e3c6a88b3e821b17542eb8080811b043426781ff011a00242d685af1dd6089c04083e11db606d20ffc10d00120f94036806b099e023452441b5899e13cc3ef8f06821b0e142d785ad00121cfc0da81ff08d23bac08641ff80da221488380810542052c58a8d4b04ce333a0dac4cf07c210242ea860f0796099c18d410d946a089c040405f899e0f9423f8be90aad002622f800903fe117c00483471322132c02f845f001227a44ef84c5010e268c4fb84b9021a06d426784710aa2106c86d89c505a60fec4bd85990cea18c45118b610c9a20fc42289fd16421fec784872d085202ec19a8a888b330434267841d0aa51316004845f068e26440da84cf098a287c265c573221d131622f8009021a06d431286d08673338c36840cb9be6133c04484631432020c3228d7501ae201c8194009836a0024343810d0e8a0e2c00483390012032c02f845f00b606d40868687099615d42b88ad7098a1d4436a44cb899e11c486d8714883b061c3a243398ea231c2065c1b5021a1b3a004c6c501960ce420e8599036a043402f84cf1916002457a8a1f15fe3ccc2ba84ed196e0e441ca82c2883b0ce406586c5083a132c83a8599821a06d426787f9052239446a9907300fe18e40a385588997117c0da810d0196017c26589eb0dd621a439c86750ff1132e267857308e2436c169433981961b140da810d1e06)))) (q (q (ReplayFast.packedGroup 6 0x51c4f8406582922f22010c0b3006a008403288c501c102ce004815300ca008426a805b006a07c41c18a4b1d361a4c25284a9093e15442ac82ad0a26050c07f85870a72121c5258675053202cc7ef81d914b1039634e8a4a80cb008426a805b006a02c4032810119c6039408282ad07e20e2c67e8675044104065e7806481cb00d402d81b500cb008401a805b09aa02c4072874119fa0194641802081cb13540c5818701ca0ab2058c00b1ed501963a886a8804300d400481a3037e008466180648043068c01083791e6500860a981bf0346002402d8035036a0de45e387450cea1bac4318283023a2b1c01081670e1a1bac4348a61155a278409280b10bda0fc40ec81ad15363ec4540810082cf264c89584e513121bac4318af3163e445c4c7815702cd06d668086970ba60cba0d6c471192e04d20a3c1ad0da222a41c381b5028d06fe0d1805b006a06fc0f8c3831e66253460d41bf8346016c01a81be835b1a740d6873c836b05245a481b500fe18ec58a41bf87060a647998d25092a306c513845d029215520dac32314dd06b62318a83208e41247fa871f044a19120d1c9f102a640e40d1803517261d441bc87451572054c3f381ad03b219d47ef41ad85320de479583bc8347016c01a8b930ff21a840d18d730359068e60d8379053205240d1832503ea333a0d6c15313e5068e0a483870659042e1ff810a828f0e1c3a2410b8b26140205ac033005e3c34470405b801202d401a8625034640e401a81470c4a00d40d1810b00b61d2c62c410b821627020d1c3850ef6042c0428089006a270467e8741126e09ac158410b801213f402d810b00ca1dec4f8410b806a18940a9810b2071059e4258b09194a08e438688b4821700d41c2810b0d2a1d12085c00902a61dec085831519ba1bac4318ac715e62bb4496903b110227cc4f789db07b61c745fb8ca51dea253a0a9c03518f9051e34a8a66821b0a4416c8b3705c1042e004877b1361016e7908035801216b42d7805b18ba1da4005800d007600d436f8138806b16bc2d6805b006a03365568c1b20e900d602d85ad0b5e003462e800b006a28cc00b403580b616b42d78883019a1f940068c5d001600ec01a84370ed216a47b780090b121ac4375886116ce2ed442883790b0a44bc31382f70a6a301a066c05b18ba16bc2d6808d8016003437a405b80b602340048139019a0afc3a3874d0ba61a7c3bd85af0b5a16a40fb8e490c12185c37b84191b323d7c2328fcb036a447c46d9138819b002409c85d30d3e16bc2d685a904da09a421a890b0c92185c605408d80b61dec2d48bcf02ce016c0a3877b0b5200240a9806504aa162404686eb0ad2218c430886b158e2d9c416870d09ca14042818e791b62172c4c58e2d07fe05cc085878e811b162402d80090b522f3c0a9877b00ca051c34f8f2304aa27e449c89eb117623f44c986eb10c621844358ac716422d9c41685010a060fc41ff83fd01d2023459f8907021a25f44b48e5705ce376c0668567037e19ec18b81a2819b22ec44880cc82a7016c5e7877b2222016c5e785a90ef6054c0b3ced31309054e02d85d30d3e1624724814d87e221fc280414780b600245e7877b023b26dc3868982821b1bac4308b67013e38b404082cd079a04d2080c53500922a3a02dc00900b602d609c874f1af5016e4f885a913820404004837b0b1202d451986950ea20a1402d885b0dae1b74257810d05c61bbc435882d1102171a086c3ab07623bac7a2825102ce0d9205ac101001209542c4811d016a23c44f288810dd6218c430886b158e2d9c41684e50a0614042e5810b07fe05cc7b840b582021624375886116ce140c07480b50e960dec2d785ad1826384c49b826505be2e5c6fd83a5103e1d741d740b58e960dec1a580b50e5504062d489c10202362481c410193e21bac08e80091b121a8c25d837b0b1221845b3850107e2244c0a381010d22152c30641018b1221845b3850107e204042818863158e2bb4435882d0cd6001408689ef13e625dc2b489db12c6395c173820d17660332086c913052628740a5810c828f27bc4408bec821b40dc08680810c1e0f2c133854d0665047600489b08203186c6f740b5944e150c5364009801243ac05a40c5822a241205ac0b5018a0022072c2270ab1032e309805a816b16bc2d6908f07420022046c38903e20a6c170405f921a39ec484400980be002426780b507ca023408e827d043a0a5c06b850d01ca00840a681530196021c0a382610aa632f405c84eb0202344c0d680488197002c6a2869d01963afa0a9c05f023a18920a6c14d0ce5047604685ad0b5e087400880d7023a002a0a6c251049e314a046c08d043a017c267814d02a61fe20a6c08d029903963bd80e484fb00241f2805f099e17dc68085d30d2e287c81887af086a3964307408d80be16b410e85af00161dec05a83cd08be0234888827d053a07cc817842708a60a246b281c30c9a25e2144c9690c9a259213ec98f132618bc4c44261a1163b2210ec08d08be002405a83e1079a017c2678e5121c106b606b911a824b17ac4f540b5843a017c05a84cf024a05340a9c69d0016051c2ac86391b3103960728ce30015049609284cf00be02d40d6815308be17dc0a685732136087433a822107e204d4728807e844308843759110844321a453085eb0505) (q (ReplayFast.packedGroup 6 0x14bc29281ed07e2089c0da8ce120f61bac088886310d221845638a6115862d9c27290830ad217045008c210bfe056459d41b5842e0c341468621127606d449f80151a69089e01b8b3e83db07940c38037167e1494295852f19c241ec5d886eb10c621845638b6709ca170428041e5830e1494295852f03da0fc40f2422198b61baa0f2c1e50012338483d8bb10dd6218c4308ac716ce139428085691fdd07c6104817c83db061c1108123019e085c292852b0a5e00dc186804703da07c410c893f034a2cfc15e81b50eb62f62110c037061a341c5738291071e0b0a10bc037061a03640ce8d0682fb0ddc0be41f183da09d414681e50012338483d86eb0222218c43482cd158e32741e684e5088e420c2b484af18421af20f6c00703c906d6186804704e606d403741e584c21bac4318269158e085c6ca41b5861a011c14684c31276111c1ef8038830f00dc1868047026206d40e980bb01ba033c0c8819b03da088413381e504d607c40c38227001212b4003826c830f07c4133803703a6066c023830d0262037430d8187001e2a3a113c22704db3a3c2248c07090209cc03742278c46089a0f8c03703a6011c1868131019e099c0cd81e503e200ea135c519080e1fb2133c221006e2ddc13681ed008e0c3401b813101ba02ec0da826b001212b4003827d050e01bc25e844d079a099a13ec26d006e011c186813101ba00242568007019e06d410c893f034a00e40e79047080a0efc7da806e84db06d4023861b081a112c25e806f039e0a1c49f426b97fa07b401b81d30322011c186813101ba02ec113c22704c21bac431886104d22b1c5b38217135226ac27f801884c326d44e989c51cfa085c2c58b8a844307b401b81d30322011c186813101ba02ec2c48221093a186c311800704c209a6431886b158e20b410b85cb1a3626da133d07b059a3382110c047061a00dc0e9819b03ca08440f8822083cb072c0f2800c8443011c18680370262033c01c81da842316dc00485bc83db011c18680370262033c06e81b503d222840e9819b03da10140f8c907001d07b6023830d006e04c406780dd036a07a4450835b0cc20f7c22484450c4212f424284830e5900de07f80368393122c2c041b5861a036407ac19d1a6500de0da8037061a011c07b829104ce09a406c811901ea0d6c0f48ff12102073c108806f07520f7c7be84051a8103d6134811901b202ec148826701ee03d40da8623000e00dc074830d008e08840f88379095e141481181c903da0f7c202844484d30a4413380f5036a188c003803701d20c340238d33191206441134267806e0c3406e8eb909ee2c3424386ae844f089c4d489b5078626aa113c22713a6271473e858b17ae3312113c2271dba271a113c6eb10d620b44308b6710c62b1c7868cc507e2275468d8eb319ea1742110d07b1762363c3ec40078012001a10ec6eb13fd07c60f886eb10c621845638b67042e26a466289aa842f087427241f1936a274c4e28cc518ea2fd20f4c1cb052a0d6c7e841b581f600dc186804703d207c410b8437080a03dc0da4217861a011c11041e9806e0c3402380cf01b2046410b908103d21124202843704430a046e34217802a06d20f4d08107be3d140378287042d03d601b830d008e186c0c380f5086e10340f8844b01ba127c1df8b3881eb186c186804703d200dc07a818b033601fc699840901b2112c224848103db3d14129806e830f07b41408218821b12f422340f98dd627f201bc1210a4a047c186803701f20b240c3837316160ea44218185041204320c3c037061a14bc08f852b0a4a048402380f904421d2c164800906f20ea4108890313fa26dc4e389d50dd615742c5818684430de41d640f9806e002418681210a4a14ac29780e9066a0d6c1a280f9056a089c110828d0ea2130449d862b1609088611082618dd609564e9870b13f9089e1058a588443218c4308af316ce08844e38cc513a9088668d911681f3047c8154037861a047c292852f01d200dc164835b068a41ec375886116ce355c2ff403781d214bc08f8525006e06dc6448220806f04841868047051a188449f82171e8a072c0db8525023e14bc07480f7006e089c1ef80f90441089e08f8c8881f3011c31084c301f2111a110cbb120f61bac4318861163e2d9c28185ff19de17747f4421d9a3615744ea421784320b5c1d4420d8112021414082190f5e0ea20f8c30d008e34cc2258449033a12040dfcf451f6601ba07cc30d008e06fc07c840b080e03f401b8b89086d06fe1868047037e08641488a8101ee07ac21b8405036906fe1f880e903e20e9c5d081be83e303a45fc81bf85220c345c8907b1e1a2ec20dac0370396079c10b41ad801216dc3a141a399be07bc53c40bd85d202f20c3c86310c221ac5638b67105a138c00c85c7079a31220b3c3051b09054e1ad87550e51051e1898f12824b0bf47898138823b1b8c84a411b89de057c721889b15f904062b9858f130d02ce08d851880b726e470789e2806b092c12883ae8043066c3db4009804200d40048139016629ec0a9880300b6174c68081b50716118c69c88970f95039630c8bf8816700845d780b281c3419c89d40b381660084004813900b600d4598908e81671d3c010c02102a627f4848802100b600d405980e101ca0ce2070c02113e102ce010805b006a) (ReplayFast.packedGroup 6 0x2d5c05b80a90ab615744ad812d12b9097e5b48dbb198908fe14c83a904be08fc195425f8532097c147424987620eb422982491df23d6422a873f12d5115622987111d522562229c37906da25ac3888958889b0a147de41c98e56072439444378eaa0d6c60481531a22199421b444b95ea2ba4514800a857b162c61140e3857a038a224c18f042105961ad8a450cd21b340b28d08887b1c9c6e087288877104c6574297852a0a5c03f40d981b20bc416144398956084221bc16d060a30bc68442a1854201fa21ac2fb1f350b3600a85d71b79007608a811701420072159c6890d16002a0adcc8510c62c840648651059a0324174859f0bbe02f4159815b1d8910c633c865b0d710f4e3b083d30efd107e1bb800a883b190c252864688371a6469f44198c86192423f84668827136426b807e881b0bd4581440986fe3c5a202c52d1cc10ffe1888ad087eb15744eb43df94123d1a1e4c9a114a227721e2c6331dad0efe2d9800a8777200c2bf834b1a9a1d54245836d1ea90ede7758755155d035606a807e874f13cc27a83e51c86340a1d2c4710b4a01fa1d0c0f705b50e76602819e871f136c56f4389845a424a1bdc37d06f6002a1c2c6e51a910cbe2e9847f191a0cba1b2c699069b1a6c005434786e2002a19dc0d919110c067cc860f06021eba19cc4dd09b601fa180c18f10cd020630c875515d501fe03f808081070c046c28f45044d0206041808100150cbe3188606865313ec27c84cd0a6d0c8e02d8fe0827b04f42ab432183de1854185431d8622149c383431b8c223692185c5d31d190c1e2e98b7085af0bc419b42af8716002a11ec30515a1055e399870f0cee2742070c75506a21cac0ab80e10012069e2b981b282af0d44394872b09160a4c00881571a2201bc69180a91ce9055e034816d114503861a887290e56122c14988ab048a2bdc03780e102da069c45140cf85260d441858daf05820b0c40180d9019e0334120806f0eaa1ca4245872a819b0a4c1a88eef1951023624e8c06807715746198b5114a100ae3a3830502a60d6c167802b0e8e227a015c02b075a1d040b48d8080570df41bd88af0766092c14740278e9e2ba457a8a29002d003657085e308a60abc0ab823d1839002e007800b001a00ac424803b1f0610dc3b48d311c6a02340138800811b0db4527403b802e1b44006800f001600ec43c86eb10c62b1c0048da9086e003c0068769001622840588e3505ee36fc6b6403b819a1434847402b80563e0c007800d00163d34811402b886e1da42c240179d9a002c006800f060e005c428803b00561f9201dc617087500ae01d8f83042217a4007800d00161c24387871110e61fbc84788010272133c2b986c916d9005e01d8f6f001a002c0078307002e00ac3f2808d0fea3e0a046c00d0016003c183801700561f9425c803b04223dbc0048da90b16008c40c8b69193a20a42e3855b11f621cc3a38ccb0e4e19d4588402b811a00ac7c1408d801e0232015c00d001e002c16b88790e121ffc439870f00562d7c3f742d7801a002c0078307002e207425c803b1ede137c6e187ef001206cc7c18711100102c61bc82de807710dc3b48a930076149c291800d001e002c16b830705f221f416f86e501620de42dd813908761864417403ba28e003c005800d1682135401d84370b76146218bc6111bbd0c1e2c184370ed20be416f837916062a4c84f42d78a3e13345a042d38eae34f2168c9b90ad22802165c2cf02a6336c0e4426b81ca09ac38789e284d7157462582cb07b209ac2718955158e163c70042cb9b661c3c4d3426b8aba0f6425c84e3101e2b1c5bf88271bd609ac4b542b78c320a445968f8b17350ad663986ea856302ec06e84e513710ab63ae816f0bb2121c1dd843100dd0a26031886e850700244e890eb139d09f64908009127908361068d62814f235c0538a9481c7038c0b6872e84e71844550426d8c3e2b12135c58f186509a64c78b3d1315099e3aa904e84c3387479f42558e1e273a113d0ed00dd086628f84cd169e2a1a10bc02313ad08363f98b670045082e0f78a9e8413158c6f841f186b61cb20f6cd1b13aa15744db41e98c321bfa0f2c70b13f106fe2e981878c322e6a0acc70f13f504365b584e6807306341084037806e2cb410b81870a5600dc01c835b021a10f421c81591a3201ba0acc35b061a05645c88b83052e22840da847d08250566067835b02b106d637186e5079505667f8820b15a9043601c835b042e061c2958037061a011c0ac8287050201bc0da80cf03d222840868291225208241bb82de836b0d6c01b830d008e2e446838b83052e066c08688a082b300e46448217127e073c037830d008e086401c835b030e033c0918d35041a07c40864111819e228201cc30d022202ec01c8297036a0b0a01cc037061a044405d8d070322061c295852f0a4a00e400382550dd621ac4168159136e271c4ea855d16e5056668d85cb167e363a01cc037061a044405d8d070336085c0df8047030e14bc0ac81b7039600e410c828d050204344398871103a020c5c68bf6821b0f7c086800e807300dc18681110176341c0cd8217037e011c01c83df03ca1ebc086c4050219079601b8ae6836b044405d8037061a341c1c78ae682b300dc1868d0705920e7449f4111806e011c18681e5032204ac06781870a56))) (q (ReplayFast.packedGroup 6 0xf4074812b0a12192c80645098e5a0e6c39344ff8ae6133c06d90f709f7226c4774497892e09643c44455846e2bf4035845d08a913be2918617169513ae146875106f22cfc2748b0502fe3db2274c379226d139e674898c842b166c10a44e1801240fa1e9c5e30bc206f41e944dd8baa175c84044d98b12324a212c42509c5135e3a3873e83c333e40f044d38012311208dc57302350a2600482888997002428b44c981ae43e2263c00918d11316026802a898315a415a41ff831207fa25dc2971c2112b614d84e8889b05142a34311899e0c4214ac2950899036614880d8860f1a1418343b7876e3dda114c4db04510976267825c895331b415044098532102216bc29105ad128634b8c26893f151419c449d9f42035a14ecc910245053e268829c81af0a6c0a7407f81ae01fa09fc13f00fd05160a2807e8207040c03f40d181a201fa0a5c14b00fd02ae055807e815b02b403f429d89a601fa054c0a900fd053e14e807e813f027c03f40138026053a008c011029d041e008810680870adc02181b2892b022404282110c490df61be89d6890b1c244eb44818e22261a1bec9d1139a398c4cc40178e9e2ba439e87410d3a0df400b447f976a266222fc55b09f511666cc8e5100fd05060a0807e882f2d247c08a8287ff118c6bb42a1853e0a82066c16d15ee15cc06b824101990f2624583ad075605a4125806e87870b3c2458728835f1b8c16e81af1c4d079606e82cf06063c9c71f8af681ef037464440cf9342033c4fb89e709fa1bac4308b67004627440048fe91769033e06789e701ee26840f289b3027227441e18527138615742c58a4113b90f0e1ff82fe8623036c2ba84f485ff27e43858ccd001227420f2cdb90eaa14b417f8c39199903de067852f062207944e880090272133c5028f3b15a2406c14c8caf01ee334c4f741e58a5e0c4456881e481ef004407b8e268007000c7e740cf819e1d541e18ccc819f0f0c66682ff0e0a07a44b283c31b7226cc4fd912d13ba26841ec8d4d0bfa033c325855b12f20f245668de287871d3c1bc82bf13dd0c0617f80ff06021b945ba841286030bfc2938dd11416105c1e1818f06021b8c47143c38d4e0f0a180c5271416105c6e8818f11c629f414d829d06010f0e7cc8511150905660ac89d084db147c13642cd974e0e5c7ba41d588be14a4025851f0c3207520a3c52d028d06ce30c82fd186e356c0258e9503662e9a0eac2fd03de3a545d382cd0367091c0ea4123824611642bb8a27078604e400481b31ac21d5451b824b15f60604182900883030ecc1d58181115d048e22c8577144e0f0c09c8009036611fc6b0875515a228dc12581e90766048c71f900888ff00241e181b319a1117e17e8f1288b30f0c09c800903661d5457d87c3201111562648d6b010e300a226c309140d0f0e1e1875510c90f0e2b98f7684ab09540d3c0091fb240fc0d38f7684ab0d441fa83c304a907a618981e887eb359c4f943c38e8e17f46a6837309160eda12ac25513e9010e187804287631d5460489ce874719f486e40438826010c2848f12850b1c3c4bf403b8b1e00ea0c3c6e50dc2061a0cec69d0d3e002a0b2c3f5137104867448c6e81c7174c15f86971966063c10890d5122d013651c80e3009a0e8c4d587131305038e1e1861f0ea60db43928dac809b0f0c30e8753009a2dbc22a861f09be0be43088c8f01c63c641d181211a9a364a090c6670d9a28dc58e83b2809b0e8c26f816505f21d4c55483c30c3a14cc22c804d0242067422f86670d9a28dc1d9419d8ea60be422683c30746187c28783ad076228dc3668a711ea60d42026c45905f2137c1d183c30c22187c3a9804d0e4e10f422f84830ed60a14820404d8ea62aa41e1861d09be14cc522819d07861b3417c84df0c3a187c026875310361ea41d9445f89be0e8c3a987290e4e10f41c68a3c88b31d4c55483c30c3a137c29983a30c220be430f86c11a9a116407d868906a11166138826f089a048416f40fb801603ec1bb876a88ab0f0c308861f14763ad466b8f23179a1a4c01c4453831a3d3a0b2c06d00d2160469d40e399120a440b280e3159d0e8e1e186110ea6299409c40b9817201fa0b1c16307460cb40d8823087871d4c55843a1942625fa1a8c98d0e26273a157c74f18ed057e14983511e3a0cc4054815f019908fe157874081830a440ed80ff1502319a05bc0b712c20304389895881830db4171895705d2250414c833712be02dc4b08f5101d20f0a05bc95705d2250417180091c46256414c836d07420024711895906da02dc11f80c11d96050c229845512c5114e56b8962818300244b58e2312b20d2c06042498db20e7c36a423f8012388c4ac80b7049208fc4b442498eae3f2205bc95705d225041718453016e00247118959053209244b4834b1112050c0a589631a4a289c44d845596aa018c882425f8dd62ca45ab424985c6255c1748941016e002411fc70912d502de229896512c202dc07f83370d4e3ebc7a886e5053623cc4ac8e2319061dac1378c2d0e7e16243a589690ac230f44ad84070a4a282a05bc961016e0a644ac8e23047e1c2c4b4423f88a61d2c63e873f095608440cd8248816f25844af845304be20a4385896902ba388c4ac834b016d05763a58c7d150204b621c873e816f25842c58965111208fc0c8815d0b96) (q (ReplayFast.packedGroup 6 0x2f941c88b228053161418d802912fe0c1413c803f0fe62a345ef81d915262f2c28b8377021b041c25d403f805225fc4b589a70b0a0c6c4aa827913da0a44182810d02ce27241fd803f1ac610b421589fb095e0f343ac90550a8e095420f837715ae1a241c682b7070a01bc2768457091904364f189a7139226e402d8217021a205213cc273064627d42e98f111a3e133c64c86fa815b174c056402986360a8c78c802913e9081e7888a00805325ac18d895505ca269c01f8585139224f445f89e303863c44500859b0d620c5c41c87c10f9e081c10180291082095c32b865904f10c5e4d38585139225ac18d895513c63c442cd831714020b94151803f162e1fec3c1842d08560f341f9864b096616247358d8f0b861c3408b811517a613fc05d80e9044a12a45158e510a6112ce50789a70b0a27245da89ec87e71e0c4d38585139225ac18d895513c63c442cd831707e6363c28043f3934e25ac18d8955007e16144e489e30ff60fcc259882d162e3c442cd831705ca0a8c49e88bf099e139c4f6884120b220c42c98e51195e2a342ad85d90bde3f0c04f892e89cf0a8c273431787e20fec18b89ec8b37280401f89fb09721c3468f80430b421fec6b1842f085a27b41e683f10ba604d42cd45a18c9a070c41c85e2880b0a2485a8ebe8637161420283230eb20c6a191c9b91392269c4fd84b906462804296c5a11aad0c8e14e89e31b86275a18dc9c9134e0134500832310122d9c18d821793da04e410b44e78ba632bc27344058a5a311c4fa84050ba6347c2678a05195e4162202c4051b7116162c285af137236e41808405880a1d6431445af89be16bc2d981391a5516ce18085848b5f42142c2c9a712d625542d789b90b0a013414e89fb02ca12e44f1805b14a22b246f545858b5e016c2d782d1140226e44b589a712aa00fc28587a10b6616144bf45b385f20b94064811301d22c0c38680428b0b16bc5008585027215fc4fa45af899a147c55482f920aa1d5457889f50c52174c65786fa88b332ec4fa40ad85e60a4422c80ac8b5b22cc1c445ab8c86191c25284668b5335fc35645a7865616961c0837f001516864018d2a8b3f01fc161459b854212c2262cc13077d0b2e1828f3c821b2c7c563810d0bc9048e3a38123098a0c2416582cf02a63144125caf70eba092c0c045998b2615c456e459385321d942678caf1ca20e940a584090aae35bc0058e39197d161638b8d2a8367147c832851f0a4e06cc68d8803008604e42bf8e228367346c26a81b3027115fe2e98c868aa715fc6a585530aae128c005457f8292296a11ac6b90d7e08d412c8d1689632d7c401434d96922ea40eb814906990e1614890c084c7162c3b18cc483d716342af84b10b8d073e0f58f6704c6084c0e781cb00de0f8c081401380260a82056c6e711ae0e140568b191c41153630c8b388a9717540814547939227b45e58b0103b203a475645458b4203b4281453984aa27c21dfc5b1077d14c60a580b885af0de416b84ea8a5f16ac2d3800a89cf388c02144bf85f603fc1ef8f47082a035a1c6cf45071a12fa220c3cd1ae10fd67ec800907e9107e1ba841e86af0a447d642b78eb20a441ab828b073a2f62057c7510d1a31da03ec07d030a004203ec0af030a004a021c12b0eaa010c6ff807c81c7185c5a6404380fa1104180804301c506ce15b81b281c726044c480e3132a14bc4ac444181c626544c084ff131e139c4c18441130a16546198829196a138c1ec898881c704ac03e8747131a0774071452f89fe263c2738983088201f41ec84b909c6203c5638b7f104e37ac449894506022612224c4a30891139e273812a8a2f0bcc14882d91526062c640445985e60a440fa82d91526062c08344418882264c3aa855b18122632220c4590882260c614807c88b311044c18561130e133c2ad8459172a36346f644598882260c2b08987099e156c03e898d0ba61164728847108ca245c72582108883137c2ae8441225506fe24e81be8a2311c414b86e6857b157415e450998ea008a03ec98b0a12144403e874f1e76260417e8009130e1c0428f89850b16328c289c6751dfd01f6288850900fa2604106c529228d01f64c585090a22144c4c7807d128a1d3c4ac8009130e108c10686291bae2612289ccc91302144c4c280271319144e00489870b16328c33a8f228a2335544c9850909cf1d54273450982721424287cd931329142609c89870a121c2c4c94509931a14243a3850f12da009c57489850a2213844a24511930604e44c3855d0e8e2ef44048b6705f20de47498cc501d21daa287c4370a1304e44c389891316260427f898f130626342848027130914262ae853e89ff013409544e18eaa369a220c29d130d0d464c080231309086e27083508257264c37d80091205046e5d68c16807b035c37340059b261b2c2b984cf0e2222644888731207e1c2401e80051e12339405d90f708ba2e7408d8bab0b1207c4325889b025626240a8844117ee25b441986eb152e0714435882d068609fc77e41f18ae6401a002c573079a04ac0f8872d0e4e0014284896d10660cd45708a37073e06dc1f2804b04362f72095c64b084e262201ecd930d9615cc267898f0e6240fc27f84f91ffa13d41e689810a421bac25c898510c621a4430886b0b2a2c7c5bf8b67105a2d5c21785030322) (ReplayFast.packedGroup 6 0x2ec04780910de221ac58b8117060624120cac8c11cd1059e2e9860f1ef20b72065c5d30bf607d40fb81110016118432040c3836e3f0202dc2b30219015e0ca89b90e2e38646958fd71aae00a44ff810d05a2030c0df86eb192a218c43483cd00b62b1c53080cb09ca02ec14c8029021a34ac02b890f060e069c6c189ed0b0e130c0b38675056617ac1b88149129a06341f881350171059e46586d90daa09242ec839702960cb202bc45d035a3bac037816700ae350c26541bf8e2e3f5c6ab8d2b00d62b72061c02913fe22fc480893d0c962b5c4f1815117ee325426083db04720d040de80c2832b1c5c6958fd71aae00a426781a9021a2b5c2ba8143069206520d4c1a90bb2176c0a581ad034e367c75f8eeb099506b62ec85db02961b8c31f845d1dd60cc20d4c1a902ce06b422e84631dd6015c00541ad921e10120d4c2a1053e119420241a7921e0a2201ec4cf08e2154414b845d010500a601489f51e22280468f803d0b26085a014c029007e0a743aa89f518120eec6d18994832b155c2a9819388ca0a820c3c73f179a1a7401c4175875e0a3c77c8089010a06b209ec64d12490496326816482272adc44a40ef90d22dfc71240eb8522076c794833681871bac4318ac71486325472b8ec4813f0f8463084f6807b002401481a7007a186409c8573140215c456e8216807b069c04f8009005204e440181250ba62eec0f78187037e00f43058d5f082a08a470f84350a65027e00481a70ae615c456e86fa80af052452b40558c2a001a022c4b50b1a171a00fc20901d60782001c9ff13f61bac4318b1f021a178c2f081b7003e015425784b9096a000c11e81b713fe1bac4318ac7127a24040e1804501861392022c96b0546269c0a883cd0dd621ac4168b1710d2298449e89011372027c29d8057099a147472684f715ee15ec05d828701de2554743819704120ba45538591022e27b402281a10cd903be15b804707e222e202bc53b00ae1bac435882d10c22d9c434893d120227246c780191a4e172c09e83dd032606846e5409f93ae15cc67281a90a5616246f88954800727ec25c89a702a2015c1e681b713fe1bac4308b67117e24042ad85bf0ac615ac4eb89b91e12339410e8e4d0a5625fc63089c901ce06f4693809f0005015602a89ff13f61bac4318b1f0bc20f342f181b710d620b44348c9d127a24040b286b904b203bc2ad81550ac615ac2e789d713721624672821d12fe1f340e1852104ee27243e28597092d03be3758869193a1ae40b2825900aa218c58f85e3036e21ac4168ac7127a24042e885c7032e064c249895500ee1f2413b892b12fe0d6c18182b10591007e4fd89ff0dd6218c58f85e3036e1784435882d10d2327449e8901003e0164235847308de37a413f85d102ca124c0ba825900ee1f2413b892b18ae25fa00fc9ff13f61bac4318b1f0bc20f342f181b710d62c5c4308b6710d23274563810d127a22fc4808279038606f40e2896b046a1df43c084af097212d43f48779134e011408989b907aa030c00f84e50b7e171407789c9080206544f6861b081e111c023895505d2045a0cac7a714c206840f140ef8a02140c0778beb0805044e25c89a7117e24f43c087e3079a1bac4308b6710d2298426f83dd076a065405d811312aa0adc295828719ca2bdc4eb84f30032379a15bc30d008e24fc109861b03b217bc4f641138dd621ac58b886116ce21a41748112832b3c244eb80191392379c28e84f6822712e44d388bf1202044c08b80e9032a170c6c38d270342272455389ec84f327fc3758863163e178c0db810d047b25fc10ec35b02d70a44800410d93fe27ec49e88bf1402278c326821d10c62c7c563810d13720b442608bf70e1a046c11c84e5194a2932086c9fb13c608744348c9d10c62bcc58f8a010c9a27fc49e88bf021a269c25c816b12fe081c7e0892b17aa08d210bc70d132905ae50089fb13c605ac4ff410d940227ec4f189ff021a05ae7e081b71aae0bb45ad410d93c60874435882d162e21845b3886910c628044fd864d15e625fc1038b1f13fe2fdc0e1896b13ea05ac08689c8840f0cfc2b7871c821b22fc49e864d09be108c5fb81c503f61c344ca870b13ae327448085e1040e1c7415482a5021a11bc6f4827f02ca165c24b82591ee504360db81fb0846137c64e893d117e24043c082350ef21f8c02283dd1a4e16242cb85c31e06361c08b828703422554086893e840f15b43c082350fc616fc23a416b940227ec3268b1f13fe27d45fb8a010c9a1c344ca870b13ae06dc2f083cd1eb6134a0b3c36f223e117423b41658dd62aec35f413d880637241ee410d8c3627b2071c33902de05ac09e8465017102b606884f6814f00542ed85aa807f34ac40186fa805300a44fa8207005227d438589d70e1a1664021402992d600fc4bf8029015a280405382e509c22552053c9e3007e029c4dc8139005202b4500816509c20e82056c7170a59029e0148617156600a4500870d0086029c29480e30051029e4018d0c807f00a401f84ef005200fc36982f311a602b44fa403f805200fc291823d14020434686403f805200fc4fa84371402355c78f852c807f0c140148291007e2f2c580810d02ce0f4405341678a5208f4695410d8272133c22c403f860a0ddc01f8c81021900fe148830505ba389c1e881a50a52))))) (q (q (q (ReplayFast.packedGroup 6 0x23c04880cb165a03a43d2811481270374415403d807a24c4070893901261d2c49e80eb81ba2de2070c03d126206b4375827d10d2037664e8b7f01b9024e049835b121a0ba40708904812700f44988093012a1ca4325816481bb0374734403d807a24341748905024a24e4070c35300bf01d4039807100a6013c04a80510b1231f449e85950b1e017c48e8921123203fc26a8e3b0a36149443b83f1122a1db463d405f8b121654720403d807a1cc413e802b12120b5c14884eb06f205740d68938807b00ac48482e300be038449c8091012a06642ad85610ad2248448c86eb10d620b449685cf0b1200f2070c28d19120d6c3ab8b8f07660ddc7c3405f927a069c0158909006e245403a807300e2014c02780511e3e21dc02f891881bb19d40158909011e025433b892d125207bc2e9860f16720fc430d8bc480f301e406b40cb82261baa02fc6eb07b203ba015c05f123a00ac49a80e1012202542ca8c3b0b9d017e015893500be0bac48282e7121a04f417180cb03f6076c07f80eb035e069406e893902ce24b20d9c2991d9d017e070818b005624d4552805f121a0d6c047802b126a0a4470581b701220b0416382f101762c6c482405f83f60a8c0d988690f7e017a0d9c02b1c51038649e80e1126206cc49c8749005624d40fb82e3027a0b9c175890d120a1f0c1ad8f490e5107de0d9893901c224c449e8a39123209f42ae802b126a024404a86f110d620b477d85c8837f070c57241b3805624d437580e1126224f4015893510c22d9c0d9890d037e0bac4828b3f0ea203fc5c980e919e624720dfc1b3121a21a43df893d0126023c10281d900f5031607480c4836721a43df80e1126224f401589350126023c173870d040a24440ec838305320b843a884530cbd0386015893501c224e413e81ad8ac2066661d8bb681c324f40158935012602543a580e1121a0b9c3768869193a144c35e40e18e96024c04a82cf06b6156c3948bb70c962162015c12512720134498807100e6014403a804f00a6032c48f802b127a19dc070402b824a24e40df8919019604e449081ad122a01340fd802b121a1574501892481c3049449c81ad009a24c4049809503660384486819910ae1af2070c0cb037e04e4092893901c2364a0d9c125188e24e20d6c125127206b449e8747001209f402689310126024404a81b30cea095426b8ccb0b1206fc48c855d117a192c394843d00da29c43228319197106fe0928939035a24f428682548367049449c81ad127a09f402689311cd2217441681b3041a24620d9c091012a15742e841ad924a01c4039805100ea013c02980cb123e049449c804d126219dc7348857106a06b44868711108224443258d4c835b03840d3c711122106663fb87a30196023c04888950a4e147c482891905ca31aa065c07500e601c4029804f00a2032c3c5419587c213ca09ec2e70522243208fc9210b1e24f206ec2e306b60b02065c0dd1272032c08f813d126a174c0b3c6eb10d620b46d88bb70b12156c2b08569124224642678510827b024c04a8305059609cc381893102ce20ac64e813d0d7d059e49e8db1176e16540d9891c823f037449c809300ea01cc0388053009e0254028811f126221dc32686bf01ba24e4486805100a601c40398075009e21dc0e180cb0ba6024c04788570f7a1c3473d820112220b8c0ec8c3f083e3aa208fc92502ce243406e893901960c2c0ec811f0e1a244414c87bf10d2174c1b68ecb114e24d425882f90eb22c0c697807c82cf059c12180cb061622dc0ca81fd1279065606e818b8e1224e20b3c68501ba24e42e9818b02ce1c3448883491165062e06580dd1272377c0cc83c105421c34488416781961a1406e89390ba61c3448883310332190c56b8143065d047e0e18093011e080206ec0cb01ba2acc49a40dd8ba607ec08f82e305d60b9c482890d06760a44644835b1136396c37380dd0582127c030858108fa191a08fc11f126207ec04980950dda21a44358c9d0f7e20b435f805f0c960d6c396855b176d047e06587570ba61a1432e86410daa11e451b82d28197032c0ca89348197062c08f82e30ba607ec17582e7120a24341ad8c8906b20a44160889b1502018406581670bf2385a0cac18b023e0b8c2e986110c2e065448680e105221b9c0d3876504ba133c24f8bf3203e115444d872101b1069e1ad8f1102a61d5464481c902da36aa0cac617122a062c08f805100a601c40398075009e21dc04a82e5120a0c04788829d123a24646e18920831724e4092c70b0e1209f208fc125126a185c48a861112620144029807100e601d4027887703f6047c02f87c10f7a1fec42b8e2507b224640c58f111271047e09289350c2e2454308893100a2014c038807300ea013c43b8093011e025408f81d9040a1f043de87fb10ae38941ec89191e223a0449c411f824a24d430b89150c2224c42e9808f012a047c3e087bd0ff6215c21683f10329047e09289350c2e245470581b7023d062e04980951d01047e0478091012a0a445f28bcb05e62a4c0c582c501d2059c1f8842d0ffa1e1c08a8905023e333c554412580a2014c038807300ea013c43b81fb0126023c37688690f7e2dfc02f82051c1607640db8291035a24c409281a7058d06b62e9808f012a1a143098e3d0c1d0496049809506b6049449c41a78582) (ReplayFast.packedGroup 6 0x456000802507f1044e0008d9c820f000473840f780020782079c0011a2d03be000884c81d70094000867e81c300046ee40dd804a249a062c02500022852060c001004a1e2203bc025000201da05ac0010ecd02860008784813b00043c0409380021dfa048c0010ef9023e012800106d501d61598b7080e32a4c5e5838b020d014e31084428067192425184188007000c4f1403180a604aa017c19b01fa04ba016c1b702d5009601288fd005a024c480402d81220096019802511f200b401788cd05d60b9c46480f711a100be01288f900ea23b4050802f119212fc05a402f804a23e403a88ed05d223441ad8070805b23a401788d1004a23e4018802d011e06fc466408f804a23e4019807511da28e447a86ed018a218446c8b6701820272017c02511f200b4017808f1192322405d86f2811f03dc019c8e911ba009447c808f119a01d447686eb016a21a45bf803311b20306207861b05ea082c1ef8bef0a9500ce01680331c35023e01288f9016a023c480802511f201d447680dd05d60b9c46488d101821c3c47240dd804a23e437688dd10d62c5c06e88d101c2232479788d5011e1c4448040e1805a00bc74140dd811e240406e871111a90376016803110d21efc10181b700ea23b41a2829105da3cb40d9834f06da0b2416d81f51c42040a047c08f11c201d464188ec818b009406288f88143009447c807511da185430d80a111e9023e27e8025016a23e2012c08f16ce009404ece7911c1023e404807511da023c46c8617013a0024165874f11ca23446da88dd1b7e37d4464409d80ea23b404788d90c2e0274559803e813b01d4476808f18522362047c02511c20274480808f084600bc01985950a0d02760478423004a23840178033001223942c58506811f01d447688f5009a23f40478901015e1c3446a408f91ea0134048402580ea23b40478afb013a232403a88ed011e36cc46c88e9119a037428f88dd004a234413988f511e207742bf826b11c9037603a88ed011e36cc46c88e9013a232459188d105ca391c3dd8b1f05f22bbc3af88dc813b01d418088ec8127002438588e481231c2447e40758122024c68788e119f220fc4238b1f0ee2027406e88cd00ea391c172831d1191037667c88e9108a1fec04880931a1e238417e8cff11b2343c4708091012600b401980dc813b33e447488450ff6343c4708091012600b401988d1013a2e1c18488d901bb2bbc70d88dc813b02444688cf911d220fc58f80931a1e23842f482f3164602745778523036e237454588d8813b312c1798aef0139032e60c83be818b108c050c6eb156e36da04ac2fb0959024e047809191f200c40198220806f313401b840701ad023e04889010e12023a048c0090e8e239438588fc811f1d5447e407580ea23d447485e9119a18a4723884105ca193446484e111f901d6474861d0c3e23644668e4705ca070c54587591c5501ce19c8141017101c614881ef1eea0bbc5968a7909ba0b0a029c9030e262752028c22d044a051409d845b00dd013e32e87570e520134358834b132228cc389802a8077188473f402b93a201344e9401d8ba61a5c2a64001800224d4047801d124204e401d891d005624240898db110521fdc79d8894803b00743858938803b00ec48e8001126a0074089827d009a24c40498db0803b024401d891d00e201cc0288075009e014c047891f000224d401589090e1e24f43a386fd122a142400e4091800224d43aa808f0272248401d8919009a24c448e807100e6014403a804f00a6247c0158909057a3a4c48a403b80e201cc0288075009e014c000893500562424187803b127a09f43a7887719fe2454577891907b2157440b8e248077062c0158909000224d4187807500e601c4029804f00a20134133829d186e24c443b8919124200ec48a408f811e062c0158909000224d430c8ee30056242400082fd1269023e49e8001126a00ac6bc890880bf0d2c169403d827e01ba00ec58b1b610006000891d02260d4a000c02b12120bd401e808f0122000449c870d0dde24444358b031e5a2c5c0624001807a1bbc435882d00020074498403781fe3aac54c8dd3094e107a00ec091012a03ac2e78efb127900064168091012a1d5c000890500be173a000c82d162e0004486803d011e024404a81170b9e03242c4891918fa31e408f40018056242403a807300e2014c027805105de0a440008037122a21dc06e89191d5e3c7c1ad89110e1a24e2000c925120a0a8c01e808f00e202440278001122a032c06e84fd0de221ac58b8117022a0074050879701e50006482829100562424177803d011e01d4039807100a60244027805108460384092891f0de20004431886910d6247458f8a61162e045c08a80a101dd0496148802b12120bbc03a807300e2014c027805103de3dd430d8a790ba61e2a000c2a3007a00ac047807300a6024402786f110c621a44358b1f14c22c5c08b801d01761e543cc82c50f4e1ed40db85e507ba00041fe81e281c3241401e808f01220384431886910d62c7c5308b17105a045c08a80bf01de24746d881138b16165413e40ef80e201cc0288075009e014c015890901d22cb448f82a309fa03cc56a879b0f3a07643d687dd0bde100400083b5038e1792070c03d0ddd037601e808f012a0f642fa86f08197241401e802b1212)) (q (ReplayFast.packedGroup 6 0x19dc56089bc80573c4404588ad13d226747f589bf09721bac61e825f10c205545b383f7005619f406e81730a0500ae3758869193a1f6486e8de90055022e78886770116268c81689970dd61f6443488610e2229845618b6715462cec399809784b605dc08f408b8cee33a47888a390fea27146f386eb0e1e21a44dd8c9d0ae62f8c325872d03e231941af8391073611746cf84c71782248a040c50d005f368c287401b899a33a42868f110a42051400d8097014e2bdc2bd85730e4602040179059225a156c711905f1302040461e4081844a42d42d58c8d08c205ac649401b99d2133429081450a1a0204632834b15ee15ec2b9804d044a022c15080d100360cac1cc8395025d022e29084cd07c2101c2ec80991c66208c0b580b308890206290808b0a1a265429080811b21029e67484cd028a1cb41c8839b123500be2668097005e1cb427984f5146e0f8c23d80d10c8e06c4373402f861a133404b80810a1a33a457b857b009a1c8c143802f09e2034404c817d001616ec810911f04a6323408c851881331044516402f861a1334719802f01320ee45054099803616ac10f800b122e145204bc5d90bb603440b380ac81170c54040808b061a011c00f889b0132013404b85d901a2006c09840999cb63a4451b40978af6013441180971c6604c41f0801a812f034420388b881171434711401f81b6007a040c573062213ec8794071893a068a026c57b15ee15cc11180a6804f0b9c045401f861a03d200ec0170dd6274a00bc01f00e227543a3801d139e302400b80270eba28dc53884a1030d009e00f89cf004e01c44ea8747181214340268729039219940b4817480e3273c00f80170e9e00743868043055e1a5c0c3404d803e1ac4141402b82e604aa00fc029003e1c244ea401f8dd206fa00ec01f003a156c1d8401f803e07b400e401f803e251c04c861f13a2051c4e68313017e00ac01487f50e1226ec13389d48057007c4a3874f18a1007e01589cd003e1bf44cc801d0ab60bf459a8aef13a226ec026802906f2315451189cb0c96193439389d48057007c08480e503a9007e084801f12e20c24587804b00561864166402b803e25c418480bf02122c3c025801d0ab6272c4e6808113760fec01582952056053c0db84f9079a17944188839151a2d9c3fd85ef085207642df8773152500ae4e6801f12e20424587804b010226ec01589d50522121412a8d5300fe079c038408193960c2405f8b0f003a156c133826d1bda2e5410c89d513a20f3406f84b90c9a1c242f081cf005220e41df87fb04c100ae374802b0e8e0134014401f82120a8c00f81d51399007e00f89bb0eb22744040804d8fea031a00fc267012e275200ec1530c32273400e89ab009a1bf44cc80ed061e2bbc4dd801f08d9054e0268af882470afc4e740ed966a013604b804c818f3cec4cc40bf8dd226644058a0c812f1c24040c74f005101363aa89d4803f272c4e887f500520fec3268c1f17fe288a00ec0bf0052272c0268947012e31044cc83d90102275400f89bb09c620245b3870d0086273c00e865e803f02fc014802704a9007600e8589003d02fe0408ce6812f025c3ac89d0812f02044ea804d128e272c3268ebd012e2662040c755009a251c04b89990dd200ac4e581e91dd2273429f89ba809b06e44b881db13aa02040dc897103b62754374802b0612272c4e680c7137630dc4cc804d005219dc42a864b02a501360dc8971017e16240ed89d5009a005c09140c7817e273437481db13aa00ac0dc8971139613f429f8d8f13321d1c61740bf939a06e44b881db13aa1ba401589cb017e26ec29f89990eaa30ba05fc9cd017e20a40ed89d50dd200ac0dc8971061230dc73340bf8dd2076c4ea802b139606e44b88309106a32d405f89bb186e20944cc40bf98622da465a8835114a138c27285031b2e2a8c1ea80bb017e031c0768b7b01ee06dc40641db837225c418481db1332188c79e87090051076e0ed858313a1076e4e5864d174506e64e580c903b62664655880f14a6160c4e881b9196227520dcc1db139e0c3c08484df0dd22b4429981b9004e010c388802883b7188c0ed89d5061e3b8a0edc6230e1200a41878f3c838f1cfc2248640830f009c5748379030d06fe24081b993a606d67bb8d4d09160db41db41af92061c5c6958a55066a0ad20d6c1b50541069e0448085042105d61bc83c905ea05d20ccc19913e1004e004887b065607fc00941998e961cac3948d110cca05a41bc83ad075e2ba417a828e831705b41b182c2830328dc7ed416b9dae16ea0b3cebb0af613d20aec64b010e33720adc38318fe29520a2c71f224e226a0a0ca450e5e2bdc145818082532aac394857b146d021e2ed864680cb021c03284cf115211942ec8e4b1d7e089485a82511dad021e03280150292021414c8381064901ae112887a80cb05240328ec905420e04751406580ca0a84267818f031a06e409e8e4a80cb133c150808700ca063c0dc8e4b08d201ac0a48333089a06ac69684cf02923ee427c818d031e04a415c82de8253133c0a48fb909e613e40c6818f01ce04a416f413d82920cb4751845d1692038c037413b8672052c2ab4139899e154a00fc47f13990006000801e825700046cd4125800208d2012c001004a0f4a08fc02500022d8a08bc0250002056a006c0010019) (q (ReplayFast.packedGroup 6 0x76424d896080fb364c14189d6805f273c01289d5018e00ba01bc9cf004a02044ea4033802e274c00e8971190a1bb44a382e7006d009647f87171a560094141402b8a56020a012c01713a600744b88025135632944e5402580561c6c4e58091002e274c3768863163e0092015c01d12e2005c4e980910dda218c579886b105a00ac0fd803300fa137c4308b6710d232745908b1f114a2a5c155808b0e3a15b409284b90b7e26644e58de10bc202cc04e851d0fc611d44dd408b8cf2005c4e980910dda21ac41688a50ca6195438c808a80fb005c04889d3040e15bc19f86b301a100ce01581fb002e274c00e897101221bb4435882d10d2298464e886316422bcc01980af019a01f4103856f067e1adc068cd1d152d033619e8132815f12dc737407d914a03cc12b85ec80671aec32689ca8057273c01581d905320db42f4803300fa0b846a9810280fb0a641b6870913ae02bc17080cd172500ae00b89d30122273c019883d05320db42f486750cee275c525873f00fa02bc49985b1045600aa057c299092a07e41de8ccf05ee056a03ec36d0e7e292c14c8b0305c20e6c0fc80af034d009601285e080f700cc0a74077868a0a4c163889d0585007600e89d500ee275c1bc807d11fd01de673801d939e005c4e980c313a203444eb821d003a01ec0ec81a5082601dc65389cc803b0bb406889bb1b1e00744308b670a0603a4581802e81a30d6c4e7850d059e1d2c0e480cf82da3222061c35b05a501ee17681b300f6030a01bc03712c1031e3a5844a815f230c525822b077d00ce0578379006502be017836d0067005c4e989cb015e273406389d501221bb44348a6110c62c7c01985db019e1d1433a86870bda27440ec8b09036e026448140cf9a56031e28680af018e28e44e840c793ae1ac46c98ba916aa2d245be8355002100ce0198b55169206240b08010806700cc0578987018e033c386850d13a9033e2558b7d0b75031e34380c39b26275a019c5db002a00cc0d88ba90186143401840c387ce16d2057c0671a5602bc1b3801713a6275c2ed80c30dde21845618b67002a362c6f38e6b0a021ccc1f8867517e1030e00b89d3002a0b8c14d81f51b160b746f38e6b0b3902be2ed801505362a140fa80e905b20b8c05789d50e1a261c5d4822d018d02be00b89d31b16379c7358b2480cf005c4e980c3130e0a641c1863512c202bc4e8806712e2033c4ea89cb03863f02061c0cf0e1a2752033c017019e275404880c300ce26ec2c489d306f22b9c0748b24819f0de43a5812281630de43a580b1019b063402e40c386f2030a063cfc71ef1030e68089ce818305dc0bd85028107053c0ca808280570a642d3802b066502fe1388051831e12ac005403d84560894028800b08ae0c7c01e40bd86da01f6573834f00fa2872052c2ed0522107c1d4839d02fe0d5a048c7171a560a0c481809105c6005c4e98b5b0186272a048c971002e274c174894705c6024479688fe8123273c00b89d313760ba44a382e712c20b8c38b89031a560db414c81f316062a0437580e9001621847588f68805b2e142724025802e274c19a802512e200b47e04025802e274c5fb801713a63294495833d067e229415281bd05521bb4431886910d621b464e8a61034220b421880bd004a1afc5f0846f012202743d387e30841009658f892b04ee03cc35a87c50f8e2eb40608025035e04dc052817302f2173205ec6bb1ce603ca059c64d01760aa415386ed10c62c7c57985e10e3a0f3422f40ad9bfa29a41bd40a7939600244f14099853e3452041c14f09e613d41f280d500dd01de1488a4680bb04b45c940598d3e0efa026c05903d637a432784b70abe05942e382590b2209dc03b87c880970abc3a782f90cbe06cc58184ab164d01161c18ba88057058403e4007800e00ac44d80df191100ae003835b0e5a2bdc0158241043900ae0038291000e0d6c3968af70afa14340268a391fee00ac644807f0bb2190c3238b7d094a067c005912504ca0aec1d4402b86b61cb4026850d19d228e41ca8b9100fe176432186472042327a011c35b19d20a4c02e802318ca2bdc1128d2502be0e540668b9080470a4c674889b0cc6361406f8083072a3c740308ca8800f1434788804b069601746638a390a1a33a4011800700960d2c02e86eb10d620b404c855b02b21c7c4348c9d005629843878999139a251c45280450cee0ba410a81151395026651c800700960d2c3758869193a01742868c650c961c3c1be405d899e15cc72d81431d4e064c09c402b92f21c3c4b88b5d0c9600aa025c0071e2228e4002805c808b0d2c6328b5d0ab626644a384b910a500ae4b7897517c5001e011804b0a1a3c4451c897f12aa001c4eb80810056192c001402b9e2214344ff89ed134e3214435882d10d229845bf8c9d05d228e44fd84b9117e31942ad8af70af630f402285d1046608942c88197005625ac6f589e300060f5c08a808b812603aa015c23313fe27b4642886914c2218c5908b1f13f622fc0c081b7017a278c001888d0c9e03da003cf110a1a33a451c80070006192c5ae81a906ba0e7c1cd8b6520b1008e2868f111472006c045802b13fe269c4f689c90dd621a44308b7f16ce326c01183cd13ae3c24267857301b6226c0d480d303e1022e06789c2805728e400d8109005627644cd8f1113be) (ReplayFast.packedGroup 6 0xe94031864b15ae0bfc028886310d22c7c53085e1079a0f2c6b883f1001e2cf411586ab13d5014601480f88087278438480a6805b002437d829900520144004802d00861c2426d84650aae0e3c2c485d90df60ccc196822b055a1d7429783cb0c8204344e483f10cea1a1465089ec80a3002401680430e12023c26d84650aae156c1c785d90df602fc0c7864911be08ac4dc800f08823252016c0090df60a84028802d07120ce42a9805500a500b601687090012015a016c05100121bec775845d150600b2028c0090df60a8402884630c7218f4318833320420d1a028c0090df601442ac8555067208b4043875d0711014600486fb054201442558417067204ec2ad8ebf017e0ccc115852f007202e403d80558e12015a028c2251d460cc413882510c8e1b8402885588087119426d80430aad00fe00486fb0286152402a814b0bb200fa02ac0290a92002437d8149028628044fe829f045a176c54180870566122c3ae89f900de06ec1278de503b21ebc0eb8ca713d5014e02180090df6014c0a585491505014e00486fb00860a8402a816f02da15d41c4805300e5015600486fb005a08b42ed85ac8087002437d85d908ca010c0a1803f829201d40218543007e156c014800913fa1bac4308b6713f2271c26d8fef187a14044d283f1026a0f845974043805200fc4e384db08ca176400486fb13fa0e3c2c48043031e0a6419682ad029a0f2a021c38f0bb2005421c88df0086084201fc0090df600fc1c784090a5d00fe23285d900121bec0a1814900ea00a44fc800908ca176437d8a0113fa2784375886310d22c7c530803f026a0f3424385e100de192c85a403f87e2105459e89ea805b002437d802d00aa00fc029405586723c542ab85a508ba1194150847680a726dc00486fb00a60db401480090df60a844fe8a1d065a25f419a8ef71e72254a029c0090df61764232838f008606342d2807f001d00b600486fb00ca00fc0168052807f3afc01f857100d500b601480bb0ab627f401689b680a70ce400486fb00aa002437d829900a501fe115911f091621ea029c0090df6019402185a5071e014c199822b0a5d014e01480650672271c00486fb13fa02e41c780430b4a0cb4156887f00a5010e1c785d90012010c62f8f3480f700a44db89fd017600b2032c33900121bec2ab845d08ca0a84775855280ab0a8405c4053867216242a0850107e204d40d680b8808700a469583390df628047fc86b113fa22ec044848f0d12118c02a8f15008627842ac89c70ab625a42c486eb10c621844358b1f158e2d9c41685030b8e03a4029839307de237c0a8864b136e2fdc5dc811b0382022a029c02913fa1b8c2ec80b90176139401389b700fe25f2021ca011ff200a437d8d2b00a60acc021800b08c62a0c02a89c713fa3fbc375886116ce140c074840d0df5015619c852f15fe1eac2ec814a80a700a419089eb053227f4042838100ca05244a6832d16923a8c2c4818d0a5e0ce409e80e3138e392c56b806f090e120c0298a3f0a020b8c40c82df124629840ec86410cea17c2029c029067201541f88e2f026a014c22380b9024e14d2021c22b06fe4312017c07b005d00a601480430dd21c4c3888098813b131439e40998026002404740978012004a025c46714ee11f427c403f899e169478a84630ae23afc2ac8eeb044a02fc19886e30e6d00a601f80290b320952014c04b0051024e2ed80988053004c3878028807f012c0da803e8123010c4c8408f805227fa041caf70105010672b8d9717720f641078a510476179c0e180e101de1ddc25c80408117024c37c4081949634aa03ec2911a42036411340678816002a00ec72d002f0cd47db4013802e34ac00980671399005e00989cd002e00744dd807b13ae12044e785d300fa16ec25584a3150610ea03ec013139a005c00e89bb00f6275c2408189111101ee6c483be803b005c00989cd09fa019c2da40178026273400b89d3003a25c401789d700f60b9c4b08013139a180c6c9407b802e274c00e897100262734377886316422c7c01789d70e2e22946c983150c0625844e5803383860032017c74b1b122cc411f40258ba607bc20d841f0c6a126c06b81051ef23e4a009c9cf002626ac00b89d300f627443758869193a218c5638b1f004a2754019802f062a00744b888a5018e275c33b8e57139637846f480a10faa0d0c77b8f2f128d01ee01289d500f600ba019c02513aa00bc019807b86960b4c4e74033939e005c4e989d10dd62184561802f004a2754019805d13ae363c0ab405d86961d2c1b9865f0e7e0f1421c4033802e274c00989ab13761bac4308b67021621a45308863005e0c5400e8971114a030404789cb0bda044c12d80c48027005c4e98abf004a27540178a3913a217a400989d70cee005c4e983150bda17ac1f880331376363c3ba86eb0fb22184561809702ad00ce4e7807b004a27542f48007005e004c4eb8a39003a006c28e803310c22b0c26c815706ce0a646928af7074d004e51c834b0a1a1d2c1b985fd0e522bdc2bd857d048a004a01bc3d90dd612e4107842710c621a40e181c516fe142c217811701c23e72017c9cb002e274c00e8971004a27544528037135600bc4dd8d9313ae1d2c03e86eb10c621a4430811314c22d9c551837918fa017439f8171031a19d406285ed03be)))) (q (q (ReplayFast.packedGroup 6 0x30412d836880df025429284131415015e4c1810900ae01c44c280dd1301016e51b8e5a80a318d40f7809d0dca035c21a8f7900f2047413d83b915ee3e8a013c083004e25244b989ad01920ba47a187111312276c01ec34b06da222414c8b551a4a1b0c115803d00b5009e041805100de26c44bb83eb004e258a037c6eb00a202244348c9d20d21c3c10d82f506960db44448cf7016e0ea4129806f04ea02a472e40898c06086a028c0830dd6218c59080511c46022404cc34b06da222414c8b551a4a1b0c115803d0e1e016e05980b7017e0264005889b00de176432084ab00b502260318bdd05aa251461a896c80a3020c3758863158e2c7c38b8b5301121c44028894512da260c5de8de10169022638780a68107020c00289da8027222472180b8800b1c3c0098004810702f40024069899a03c428e8e51083e020c205806901121322078c2f50a3a41b428280f5011101e637285d300f102f64448e4319ee02e40788063170202f2078c8891c8602e467b86ed10d2327405e896312ee03c449540bd86da0d2c17a860304a60ea48348af704ea34a463240b9853222241b6834b16aa34940a78af7227a396c27c800707c204fa04dcb430e2e25dc7fd800c80ef0a4c50e8d25013601da009c0af0025029e05380138696004c72d80fb0131029e1a580bd0152226c0378225050e401405c401386961cb472d80130142029c31b82a10b4a1b0a069c09309e6034c27a40639286018a051c55d09c613942c58019198a2fd41318d27084a028a082c0e10e59040e787836101c1016e054805a8203159472a40fd97662552038c5d30c3601c207dc0b7071103e61a8898a80f3047472880790dcd034e73b80d281eb01a404140f38b16163c4e440f18c964074632870f015d02ae0558be6805728dc2bd80cb0dca0d7401582f705b60b741c8841f03ea33a453884bd1fb903be37185db0bb2167a076c09f0c8d03ae0cd80ea817303b420e80b881db1b8c2ec80bf066102e611290b50b4a02e443d40b58ad6159c1a180b50fa503ae07e852503a5016e04f805a802702dc00940dd9aba165437584b91ca6097c4348861106e32745b383f70a0605cc09583a301b900062c5800081cb0a8c1738062813b07bc24d40738e9631f41bc809d00e63eba070c0bd01c1038e1b6832b03662af41d58d0508650386054806e81b71ca439380a9146d035620f8f2481a7016c8718012819714ac58940a38922100c3f587f10f621e7c07880a308a214f2056c749019602b202cc09700b21c2c4be405981a625b41b9874b0e821cfc4bb805900b9034e389809681a31bac4318ac709ca156c11b408180d20202066c74b025101ee3a5807a818f14ec2c040118a760042062c53b0b69004e2ab8012817f052c00940bd8af2004a05cc549002502de0a180128167052400940af8ae6004a054c5770025029e231801281431194009409f88ba004a04cc3390025024e267801281171c7c125408989a2027a042c2f701f502060b7816280ff0dd45d2407d85e201f200fc52b003d01ee1ad83c280eb1d741e4407384de0482035c74b03c9015e17d8056807b08b401e40658af63a42031c0b70095015e07f80950826015a02dc5510025015e0f78f4705be1b8c06b84151f2602fc28d405581fe2f6a014c0290331014e0148328800700a4001405180521eca025c02912cd01160148534808700a429b403f805226d2018c02912f500b60148950802b00a44ef400f8052189a004c3f5002a00fc021800900261c2c695800f0d2e27ac018819d070e00b401480091a56004c385800f0d2e27ac4fe819d0d3a19d40c687b910ea20f2021c0290012004c3858d2b001e1a5c4f589fd006219d41718ceb077900fe00480130e1634ac007869713d600c40ce8387065a0614016c0290cea27f416d82e105c642c200ac009053200c2007c02d002a00246958031007e1764321822b077e071c32084a30072003c583403f8052003c01685890012004c38589fd006234ac15085a3077e271c375886116ce140c0748b0718ed003e014802d0b120024009870b002a003c4fe80311a5604dc02186e10bb202a401f85b1077e08ac322844f009607b437587910a7900fe014800900261c2c4fe8031001e005402185d9005a271c01f85890fb1010e321803d0c8100fe01681890422003c0048031054203a401680151a56022425184a10c8a0c9c170840d03f100b60048081006100563258009006234ac5258029001234ac018829900261c2c4fe80bd0c5a07cc20683bf01d221fc66289c6801f002401880451a55002600486fb005a003c150814b045a176c00a864907fe2b6200ac02900121bec016814905660054384810c802b00b401f80090df605241598051001e052c2ed82a1028614ec021801500a6192c31885511f0212ac1a68c630b51014e2ed8c4f1e6e01bc005824d1afd005600486fb005a05241598051001e052c116854f02ba0052028c02920f5005629d804300121bec016814905660bfc007814b0bb60a8400a87090dd621a45fb8a61036e024c6bf81d90ed22cec0eb89ea802b002402b8a00801f00a400486fb005a05240a1846509b6003c00a855100b617647e58eec802b00a4004800f0df600b40a1854300c62b5c086400f8a76002437d802d0086136c23285d9002a05240a18709007e) (q (ReplayFast.packedGroup 5 0x4001cc7d0e960de439f84ab0006001455c86a9087201541408e030be613a2002c74b05ea0de463e873f0956112c574819d181200e40c1807505b619c41d6888b0c8e11f451b400385ea31f401781ef01610006000835b000a322405d800713721bac4318ac70006192c396855b09c9001e10e82ed19120d6c60880df13ea03bc44d8e5b15ee0904123841d0149000600289f5000a278c375886316422c7c4bf88bf0e2e00044b58e2301ca00ca000c00513f6278c00389b90dd621ac416886116ce218c5638b1f00020bdc084897f117e004c00c89a7008e003403889c913da000c325801b0ab600f417b80db0e5a0e4401285d90bb63ce4338401b8dd621845b3810b10c62c7c6f08ac71b2e395c435882d10d229845218c950d020f542cb80f680331bac4348b7f10c62b1c58f88bf0e2e0102009c109117e3764080855d134e00344e480f31bc21a02003c00513ea00040028013015e024c01e90590032015c003401980a2291c1bb837506ca01e2009c0050002006c375886b105a21845b389c9018a006466283f101d2004c7a890588027016c003801f0a5600ac72d81d30ab606445b94001800a25fc4aa8c8510c62b1c00089b916420ba44fd89e3117e009c0014001800a27d4002897f12aa0ba44f189fb002641640118001015e024c02180030c961cb400e83e5146d010e057804301a500064bf8955190a21ac416886116ce21a45308c9d10c62c8458f82e9117e07ec011804d1392151400c8cc507e203a402d89ed1d8e2a8c1fe800080b73e4408e809d06ee0d9202bc01f0196016a013c0c9022e221a012ca3706ba0e7c076809f116e2b6c1094005800a27bc00287110132263a011c02500d2001a002c005004e276a002c005043a0a44013802300c200dc21f4023800a015c013821d0396008c21f4057843a3224148835b01b2304444d8e5b00ae018403381cd010e11f4508406780c204440e885d900da191c06380a080af0d6c06c8e5b00fa1c3c05440278e22001410e81b7191202ec148835b004e018401b8bf70c961c3c39680af015203444c1403786da1b0a013c21d036e0d6c68c870f17ee192c082402386da008c03b4005800a276c3888005004e1bac4318b1f164225dc072809a804f001401b898d000a009c79786eb10d221845308b6713ca231c59d80e907d900de301898c800b001404c843e800b1c44002400d81fe01bc075890700cd0016002802701320bdc38b889912da1bac4318b1f164200dc0728bdd001900de4c186eb10d620b44308b67158621a45308863158e2c7c44c805704d2262c1f88677006e2cec4c081070fae01bc88689850e66) (ReplayFast.packedGroup 4 0x70c29c8c7d0e960de439f84ab012e000c0258ae90a1a0afc042803f005a15741728aca8007006c001801d002e086c1468757009e28e406190eb003226e44bf82b30aba0ddc01080fc803b002c001401b80061c3c00540198cba005c14687570db600ec24c8ee11d821b8c2ed82d300fe0d74117401785ea0d2c1b68b8e800b013c29c400380020014001808e800b000429c80010e1e029c002401380020d6c014400f8e262652006c34b01c5002e3ab80db0cd229140708b98800f000429c8001011e1c3c01e80058e220242000c001000a01ec1678097000e033c0634007800200141768a91059e01ac0454005800a00043a5800706f21cfc55c8c7d00b2025c21c8073001626c42ae90bc80171d2c1bc873f157231f421c807309561aa413280cd099a336c06a8a370eba0194244805301ce31840554005800a001c0008c7d0e960de439f84ab0cea0164072809708961434574805d010a1bc4434886114c22d9c00580450092003c2f583f1011a1c4c07c400b935e252c2ae8bb2800f000402c800501ca00bc378886b105a21845b388630f262b1c63e874b06f21cfc2558d89001605c415f85e9012e270405189b1000231f43a583790e7e12ac6c4800b005e001415f805901ca00e45428183019a053c01a8af70cde1cac2448016800b))) (q (ReplayFast.packedGroup 2 0x3cbc0058cf700c60fa41d7828b046234147ca801101023f3432586f110c62c7c142870f13c621044b5400d80021d5c003800f06960db44448299006e003417b810f19ee0b841f483af03560a2c118400f8436001e00090eb000e017c387800e800f002c0004005800a000600080030096005400380130062) (q (ReplayFast.packedGroup 1 0x4001829105da00143ab8103078e0f3c0c5848b018d00161ad87571fee36140a0400380021d5c0018005001a02b4003800f06960db44448299006e) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h44 h48 h52 h53 h58 h59 h61 h64 h91 h96 h112 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z974 u52 52),Z4167,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1768,Z2633⟩,⟨⟨(R u71 Z309 71),Z3881,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1194 96),(R u70 Z1944 70),Z2824⟩,⟨⟨Z513,Z3977,Z513,Z513⟩,(R u96 Z1412 96),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4078,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1572 91),(R Z2377 u112 112),Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3752,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,Z1798,Z2692⟩,⟨⟨(R u1 Z370 1),Z3918,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1261 121),(R u71 Z1997 71),Z2849⟩,⟨⟨Z560,Z3997,Z560,Z560⟩,Z1462,Z2253,Z3199⟩,⟨⟨(R u1 Z795 1),Z4109,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1629 96),Z2395,Z3433⟩⟩,⟨⟨⟨Z162,Z3787,Z162,Z162⟩,(R u70 Z1089 70),Z1842,(R Z2747 u125 125)⟩,⟨⟨Z428,Z3938,Z428,Z428⟩,(R Z1317 u122 122),Z2043,Z2886⟩,⟨⟨Z613,Z4015,Z613,Z613⟩,(R Z1502 u32 32),Z2304,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z858,(R Z4127 u53 53),Z858,Z858⟩,(R u65 Z1679 65),(R u48 Z2439 48),Z3514⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),Z1890,Z2783⟩,⟨⟨Z468,Z3959,Z468,Z468⟩,(R (R u91 Z1374 91) u123 123),Z2135,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z667 70),Z4039,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,(R u48 Z2332 48),Z3319⟩,⟨⟨Z911,(R Z4151 u114 114),Z911,Z911⟩,Z1721,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,Z978,Z1775,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z313 71),Z3898,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R u70 Z1950 70),Z2835⟩,⟨⟨Z527,Z3981,Z527,Z527⟩,Z1416,Z2198,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u71 Z727 71),(R Z4083 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1578 91),Z2382,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3760,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R (R Z1820 u44 44) u52 52),(R Z2696 u114 114)⟩,⟨⟨(R u65 Z399 65),(R Z3925 u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1286,(R u71 Z2003 71),Z2855⟩,⟨⟨Z569,Z4003,Z569,Z569⟩,Z1471,Z2263,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4113,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1634 96),Z2420,Z3471⟩⟩,⟨⟨⟨Z188,Z3810,Z188,Z188⟩,(R u70 Z1097 70),Z1849,(R Z2752 u125 125)⟩,⟨⟨Z437,Z3943,Z437,Z437⟩,(R Z1321 u122 122),(R Z2062 u112 112),Z2896⟩,⟨⟨Z622,(R Z4025 u114 114),Z622,Z622⟩,(R u96 Z1510 96),Z2311,Z3292⟩,⟨⟨Z872,Z4131,Z872,Z872⟩,(R u65 Z1685 65),(R u48 (R Z2457 u44 44) 48),Z3550⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R Z1901 u69 69),Z2794⟩,⟨⟨Z474,(R Z3965 u114 114),Z474,Z474⟩,Z1391,(R (R Z2143 u44 44) u58 58),Z3052⟩,⟨⟨(R u70 Z674 70),Z4046,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1555 u27 27) u32 32),(R u48 Z2341 48),Z3331⟩,⟨⟨Z928,Z4155,Z928,Z928⟩,(R Z1742 u114 114),Z2594,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,Z1783,Z2678⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1965 7),Z2839⟩,⟨⟨(R Z550 u44 44),Z3987,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1420 96),Z2214,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z739,Z4087,Z739,Z739⟩,(R u96 Z1617 96),(R u48 Z2386 48),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),Z1828,Z2729⟩,⟨⟨(R u65 Z408 65),(R Z3929 u53 53),(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1294 u25 25) u58 58),(R u48 Z2013 48),Z2859⟩,⟨⟨Z577,Z4007,Z577,Z577⟩,(R Z1479 u125 125),(R Z2270 u112 112),Z3211⟩,⟨⟨(R u65 Z835 65),(R Z4118 u53 53),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1638 96),Z2425,Z3489⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3823,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),(R (R Z1875 u5 5) u53 53),Z2766⟩,⟨⟨Z451,Z3947,Z451,Z451⟩,(R u91 Z1353 91),(R u121 Z2098 121),Z2903⟩,⟨⟨Z633,Z4029,Z633,Z633⟩,Z1514,(R Z2323 u125 125),(R u96 Z3299 96)⟩,⟨⟨(R Z894 u114 114),Z4136,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1698,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3570⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3868,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R u6 Z1920 6),(R Z2804 u114 114)⟩,⟨⟨(R Z495 u27 27),(R Z3969 u53 53),(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1404 91),Z2161,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z686,Z4054,Z686,Z686⟩,(R u96 Z1563 96),Z2360,Z3339⟩,⟨⟨(R u91 Z935 91),(R Z4159 u53 53),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1746,(R (R Z2620 u49 49) u59 59),Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,Z1002,Z1794,Z2682⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1988 71),Z2844⟩,⟨⟨Z554,Z3993,Z554,Z554⟩,Z1456,(R Z2221 u123 123),(R u61 Z3166 61)⟩,⟨⟨(R Z760 u32 32),Z4104,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1623 96),(R u48 Z2390 48),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),Z1833,Z2738⟩,⟨⟨Z417,Z3934,Z417,Z417⟩,Z1307,(R u48 Z2028 48),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z592,Z4011,Z592,Z592⟩,Z1487,(R Z2275 u112 112),Z3247⟩,⟨⟨Z847,Z4122,Z847,Z847⟩,(R u65 Z1670 65),(R Z2431 u112 112),Z3505⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3829,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),Z1883,Z2771⟩,⟨⟨Z459,Z3955,Z459,Z459⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2106 121),Z2908⟩,⟨⟨(R u6 Z651 6),Z4034,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1519 96),(R Z2328 u125 125),(R u96 Z3308 96)⟩,⟨⟨Z898,(R Z4147 u114 114),Z898,Z898⟩,Z1707,(R u121 Z2531 121),Z3610⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3875,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1187 u32 32),(R u70 Z1935 70),Z2812⟩,⟨⟨Z504,Z3973,Z504,Z504⟩,(R u96 (R u91 Z1408 91) 96),(R Z2168 u122 122),Z3097⟩,⟨⟨(R u7 Z704 7),Z4059,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 (R u91 Z1567 91) 96),Z2365,Z3353⟩,⟨⟨Z947,Z4163,Z947,Z947⟩,Z1752,Z2626,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z975 u52 52),Z1769,Z2636⟩,⟨⟨(R u71 Z310 71),Z3883,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1196,(R u70 Z1946 70),(R Z2830 u53 53)⟩,⟨⟨(R u91 Z516 91),Z3978,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u96 Z1413 96),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1573 91),(R Z2378 u112 112),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3756,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,Z1799,Z2693⟩,⟨⟨(R u1 Z379 1),Z3920,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R u71 Z1999 71),Z2850⟩,⟨⟨Z566,Z3998,Z566,Z566⟩,Z1465,Z2257,Z3200⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4110,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u96 Z1631 96),Z2399,Z3434⟩⟩,⟨⟨⟨Z163,Z3789,Z163,Z163⟩,(R u70 Z1091 70),Z1846,(R Z2748 u125 125)⟩,⟨⟨Z431,Z3940,Z431,Z431⟩,(R Z1318 u122 122),Z2049,Z2889⟩,⟨⟨Z616,Z4016,Z616,Z616⟩,(R Z1505 u32 32),Z2306,(R Z3261 u125 125)⟩,⟨⟨Z860,Z4128,Z860,Z860⟩,(R u65 Z1681 65),(R u48 Z2444 48),Z3515⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),Z1892,Z2787⟩,⟨⟨Z469,Z3960,Z469,Z469⟩,Z1375,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z668 70),(R Z4043 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,(R u48 Z2333 48),Z3320⟩,⟨⟨(R Z919 u27 27),(R Z4152 u114 114),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1724,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,Z1777,(R Z2644 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3900,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1204 96),(R u70 Z1951 70),Z2836⟩,⟨⟨Z528,Z3982,Z528,Z528⟩,Z1417,Z2200,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u71 Z729 71),Z4084,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1579 91),(R u48 Z2383 48),Z3384⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,Z1045,(R (R Z1823 u44 44) u52 52),(R Z2697 u114 114)⟩,⟨⟨(R u65 Z402 65),(R Z3926 u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z2004 71),Z2856⟩,⟨⟨Z574,Z4004,Z574,Z574⟩,(R Z1476 u125 125),Z2264,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4114,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1635 96),Z2421,Z3472⟩⟩,⟨⟨⟨Z189,Z3816,Z189,Z189⟩,(R u70 Z1099 70),Z1850,Z2753⟩,⟨⟨Z440,Z3944,Z440,Z440⟩,(R u91 Z1349 91),(R Z2063 u112 112),Z2897⟩,⟨⟨Z625,Z4026,Z625,Z625⟩,(R u96 Z1511 96),Z2315,(R u96 Z3294 96)⟩,⟨⟨Z873,(R Z4133 u114 114),Z873,Z873⟩,Z1687,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z1905,(R Z2800 u114 114)⟩,⟨⟨Z478,(R Z3966 u114 114),Z478,Z478⟩,Z1395,Z2154,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4047,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1558 u32 32),(R u48 Z2342 48),Z3333⟩,⟨⟨(R u91 Z929 91),Z4156,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1743 u114 114),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1784,Z2679⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3906,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1249 121),(R u7 Z1967 7),Z2840⟩,⟨⟨(R Z551 u44 44),Z3988,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1421,(R Z2217 u123 123),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u48 Z743 48),Z4088,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1618 96),(R u48 Z2387 48),Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,Z1829,Z2730⟩,⟨⟨(R u65 Z409 65),(R Z3930 u53 53),(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1295 u58 58),(R u48 Z2016 48),Z2862⟩,⟨⟨Z578,Z4008,Z578,Z578⟩,(R Z1480 u125 125),(R Z2271 u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4119,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1639 96),Z2427,Z3491⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3826,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,(R (R Z1876 u5 5) u53 53),Z2767⟩,⟨⟨Z453,Z3948,Z453,Z453⟩,(R u91 Z1354 91),(R u121 Z2100 121),Z2904⟩,⟨⟨(R u6 Z644 6),Z4030,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1516,(R Z2325 u125 125),Z3301⟩,⟨⟨(R Z895 u114 114),Z4137,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1699,(R u121 Z2525 121),Z3602⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3872,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,(R u6 Z1923 6),(R Z2805 u114 114)⟩,⟨⟨(R Z500 u27 27),(R Z3970 u53 53),(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 Z1405 91),(R Z2164 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z4056 u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1564 96),Z2361,Z3341⟩,⟨⟨Z937,(R Z4160 u53 53),Z937,Z937⟩,Z1748,Z2621,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3722,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1003,Z1795,Z2683⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3912,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1991 71),Z2845⟩,⟨⟨Z555,Z3994,Z555,Z555⟩,Z1457,(R Z2222 u123 123),(R u61 Z3167 61)⟩,⟨⟨(R u96 Z771 96),(R Z4106 u114 114),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1626 96),(R u48 Z2392 48),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),Z1837,Z2739⟩,⟨⟨Z421,Z3935,Z421,Z421⟩,Z1309,Z2034,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z609,Z4012,Z609,Z609⟩,Z1488,Z2276,Z3257⟩,⟨⟨Z849,Z4123,Z849,Z849⟩,(R u65 Z1673 65),(R Z2432 u112 112),Z3509⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3830,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1127 7),Z1884,(R Z2777 u53 53)⟩,⟨⟨Z460,Z3956,Z460,Z460⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2107 121),Z2909⟩,⟨⟨(R u6 Z653 6),Z4036,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1520 96),Z2329,(R Z3311 u112 112)⟩,⟨⟨Z899,(R (R Z4148 u53 53) u114 114),Z899,Z899⟩,Z1710,(R u121 Z2532 121),Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3876,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1190,(R u70 Z1938 70),Z2813⟩,⟨⟨(R u91 Z506 91),Z3974,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1409 91),(R Z2169 u122 122),Z3098⟩,⟨⟨(R u7 Z706 7),Z4060,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1569 96),Z2372,Z3359⟩,⟨⟨Z951,Z4164,Z951,Z951⟩,Z1754,Z2627,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z976 u52 52),Z1773,Z2639⟩,⟨⟨(R u71 Z311 71),Z3896,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1198 96),(R u70 Z1947 70),Z2833⟩,⟨⟨(R u91 Z519 91),Z3979,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u96 Z1414 96),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z723 71),Z4080,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1575,(R Z2379 u112 112),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3758,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,Z1800,(R Z2694 u114 114)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3921,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1280,(R u71 Z2000 71),Z2853⟩,⟨⟨Z567,(R Z4001 u114 114),Z567,Z567⟩,Z1466,Z2258,Z3204⟩,⟨⟨(R u65 Z821 65),Z4111,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1632 96),Z2408,Z3437⟩⟩,⟨⟨⟨Z164,Z3791,Z164,Z164⟩,(R u70 Z1093 70),Z1847,(R Z2750 u125 125)⟩,⟨⟨Z433,Z3941,Z433,Z433⟩,(R Z1319 u122 122),(R Z2059 u112 112),Z2890⟩,⟨⟨Z618,Z4018,Z618,Z618⟩,(R u96 Z1508 96),Z2307,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z863,Z4129,Z863,Z863⟩,(R u65 Z1682 65),(R u48 Z2450 48),Z3545⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3860,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),Z1895,Z2788⟩,⟨⟨Z472,Z3961,Z472,Z472⟩,Z1389,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z670 70),Z4044,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1532,Z2336,Z3321⟩,⟨⟨Z925,(R Z4153 u53 53),Z925,Z925⟩,Z1730,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,Z1778,(R Z2645 u123 123)⟩,⟨⟨Z315,Z3901,Z315,Z315⟩,(R u96 Z1207 96),Z1952,Z2837⟩,⟨⟨Z532,Z3983,Z532,Z532⟩,(R u96 Z1418 96),Z2201,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u71 Z730 71),(R Z4085 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1615 96),(R u48 Z2384 48),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R (R Z1824 u44 44) u52 52),(R Z2699 u114 114)⟩,⟨⟨(R u65 Z403 65),Z3927,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1292 u25 25) u58 58),Z2005,Z2857⟩,⟨⟨Z575,(R Z4005 u53 53),Z575,Z575⟩,(R Z1477 u125 125),Z2265,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z832 65),(R Z4116 u114 114),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1636 96),Z2422,Z3477⟩⟩,⟨⟨⟨Z190,Z3817,Z190,Z190⟩,(R u70 Z1100 70),Z1851,Z2764⟩,⟨⟨Z446,Z3945,Z446,Z446⟩,(R u91 Z1350 91),(R u121 Z2093 121),Z2898⟩,⟨⟨(R Z627 u69 69),(R Z4027 u53 53),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1512,Z2317,Z3295⟩,⟨⟨Z876,Z4134,Z876,Z876⟩,Z1693,(R (R u48 Z2459 48) u64 64),Z3568⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u6 Z1909 6),(R Z2801 u114 114)⟩,⟨⟨Z481,Z3967,Z481,Z481⟩,(R u96 (R u91 Z1402 91) 96),Z2156,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4049,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u91 Z1561 91) 96),(R u48 Z2343 48),Z3335⟩,⟨⟨Z931,Z4157,Z931,Z931⟩,(R Z1744 u114 114),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z1786,Z2680⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3907,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1251 121),(R u7 Z1976 7),Z2841⟩,⟨⟨(R Z552 u44 44),Z3991,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1428,(R Z2219 u123 123),(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R u48 Z746 48),Z4089,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1620 96),(R u48 Z2388 48),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),Z1831,Z2732⟩,⟨⟨(R u65 Z411 65),Z3931,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1300,(R u48 Z2019 48),Z2869⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,Z1481,(R Z2272 u112 112),Z3245⟩,⟨⟨Z840,Z4120,Z840,Z840⟩,(R u1 Z1644 1),(R Z2429 u112 112),Z3498⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3827,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,Z1880,Z2768⟩,⟨⟨Z454,Z3951,Z454,Z454⟩,(R u91 Z1360 91),(R u121 Z2102 121),Z2906⟩,⟨⟨(R u6 Z648 6),Z4031,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1517,(R Z2326 u125 125),(R u96 Z3303 96)⟩,⟨⟨(R Z896 u114 114),Z4138,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1701,(R u121 Z2528 121),Z3603⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3873,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,(R u6 Z1924 6),Z2806⟩,⟨⟨Z501,Z3971,Z501,Z501⟩,(R u96 (R u91 Z1406 91) 96),(R Z2166 u122 122),Z3095⟩,⟨⟨(R u7 Z695 7),Z4057,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 (R u91 Z1565 91) 96),Z2362,Z3351⟩,⟨⟨(R u91 Z939 91),(R Z4161 u53 53),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1749,Z2623,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3733,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,Z1796,Z2690⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3916,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1993 71),Z2846⟩,⟨⟨Z556,Z3995,Z556,Z556⟩,Z1459,Z2251,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u96 Z777 96),Z4107,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1627 96),Z2393,Z3427⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,(R u6 Z1077 6),Z1839,Z2742⟩,⟨⟨Z424,Z3936,Z424,Z424⟩,Z1312,Z2038,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z610,Z4013,Z610,Z610⟩,Z1499,(R Z2298 u41 41),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z854,(R Z4125 u114 114),Z854,Z854⟩,(R u65 Z1675 65),(R Z2433 u112 112),Z3510⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3831,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1129 7),Z1886,Z2781⟩,⟨⟨Z463,Z3957,Z463,Z463⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2109 121),Z2910⟩,⟨⟨(R u70 Z661 70),Z4037,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1522 96),(R u48 Z2330 48),Z3317⟩,⟨⟨Z902,(R Z4149 u114 114),Z902,Z902⟩,Z1715,(R Z2537 u114 114),Z3620⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3877,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 Z1191 96),(R u70 Z1940 70),Z2815⟩,⟨⟨Z507,Z3975,Z507,Z507⟩,(R u91 Z1410 91),Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4061,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1570 96),Z2374,Z3372⟩,⟨⟨Z952,Z4165,Z952,Z952⟩,Z1760,Z2630,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z977 u52 52),Z1774,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z312 71),Z3897,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1200 96),(R u70 Z1949 70),Z2834⟩,⟨⟨Z522,Z3980,Z522,Z522⟩,Z1415,(R (R Z2195 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1576,(R Z2381 u112 112),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3759,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,Z1803,(R Z2695 u114 114)⟩,⟨⟨(R u65 Z396 65),Z3922,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1283,(R u71 Z2002 71),Z2854⟩,⟨⟨Z568,(R Z4002 u114 114),Z568,Z568⟩,Z1468,Z2259,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4112,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1633 96),Z2419,Z3439⟩⟩,⟨⟨⟨Z187,Z3792,Z187,Z187⟩,(R u70 Z1095 70),Z1848,(R Z2751 u125 125)⟩,⟨⟨Z434,Z3942,Z434,Z434⟩,(R Z1320 u122 122),(R Z2061 u112 112),Z2892⟩,⟨⟨Z619,Z4023,Z619,Z619⟩,(R u96 Z1509 96),Z2309,Z3291⟩,⟨⟨Z866,Z4130,Z866,Z866⟩,(R u65 Z1684 65),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3546⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3861,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2793⟩,⟨⟨Z473,Z3962,Z473,Z473⟩,Z1390,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4045,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,(R u48 Z2340 48),Z3327⟩,⟨⟨(R u91 Z926 91),Z4154,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1741,(R (R Z2567 u52 52) u58 58),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,Z1780,(R Z2646 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3902,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1212,Z1958,Z2838⟩,⟨⟨Z544,Z3984,Z544,Z544⟩,(R u96 Z1419 96),Z2203,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u71 Z732 71),Z4086,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1616 96),(R u48 Z2385 48),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R (R Z1825 u44 44) u52 52),Z2727⟩,⟨⟨(R u65 Z405 65),Z3928,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1293 u25 25) u58 58),Z2011,Z2858⟩,⟨⟨Z576,(R Z4006 u53 53),Z576,Z576⟩,(R Z1478 u125 125),Z2269,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z834 65),Z4117,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1637 96),Z2424,Z3488⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3820,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),Z1852,Z2765⟩,⟨⟨Z450,Z3946,Z450,Z450⟩,(R u91 Z1351 91),(R u121 Z2096 121),Z2899⟩,⟨⟨(R Z628 u69 69),Z4028,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1513,Z2320,(R u96 Z3297 96)⟩,⟨⟨Z882,(R Z4135 u53 53),Z882,Z882⟩,Z1696,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3569⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R u6 Z1918 6),(R Z2802 u114 114)⟩,⟨⟨Z487,Z3968,Z487,Z487⟩,(R u91 Z1403 91),Z2158,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4051,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1562 96),(R u48 Z2345 48),Z3337⟩,⟨⟨(R u91 Z933 91),(R Z4158 u53 53),(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1745 u114 114),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,Z1789,Z2681⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3908,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1252 121),(R u7 Z1978 7),Z2843⟩,⟨⟨(R Z553 u44 44),Z3992,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u61 Z1437 61),(R Z2220 u123 123),Z3158⟩,⟨⟨(R u48 Z752 48),Z4103,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1622 96),(R u48 Z2389 48),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),Z1832,Z2736⟩,⟨⟨(R u65 Z412 65),Z3932,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1301,(R u48 Z2025 48),Z2875⟩,⟨⟨Z580,Z4010,Z580,Z580⟩,Z1486,(R Z2274 u112 112),Z3246⟩,⟨⟨Z845,Z4121,Z845,Z845⟩,(R (R Z1661 u41 41) u49 49),(R Z2430 u112 112),Z3500⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3828,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),Z1881,Z2770⟩,⟨⟨Z457,Z3952,Z457,Z457⟩,(R u91 Z1365 91),(R u121 Z2104 121),Z2907⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1518 96),(R Z2327 u125 125),(R u96 Z3305 96)⟩,⟨⟨(R Z897 u114 114),Z4139,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1705,(R u121 Z2529 121),Z3608⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3874,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1184 u32 32),(R u6 Z1925 6),Z2811⟩,⟨⟨(R u91 Z503 91),Z3972,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u96 (R u91 Z1407 91) 96),(R Z2167 u122 122),Z3096⟩,⟨⟨(R u7 Z703 7),(R Z4058 u53 53),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 (R u91 Z1566 91) 96),Z2363,Z3352⟩,⟨⟨(R u91 Z942 91),Z4162,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1751,Z2624,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3735,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,Z1797,Z2691⟩,⟨⟨Z368,Z3917,Z368,Z368⟩,(R u121 Z1260 121),(R u71 Z1994 71),Z2847⟩,⟨⟨Z557,Z3996,Z557,Z557⟩,Z1460,Z2252,Z3198⟩,⟨⟨(R Z787 u112 112),(R Z4108 u53 53),(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1628 96),Z2394,Z3430⟩⟩,⟨⟨⟨Z161,Z3786,Z161,Z161⟩,(R u70 Z1086 70),Z1841,Z2745⟩,⟨⟨Z425,Z3937,Z425,Z425⟩,Z1316,Z2040,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z612,Z4014,Z612,Z612⟩,Z1500,Z2303,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z856,Z4126,Z856,Z856⟩,(R u65 Z1676 65),(R u48 Z2437 48),Z3512⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),Z1889,Z2782⟩,⟨⟨Z466,Z3958,Z466,Z466⟩,(R (R u91 Z1373 91) u123 123),Z2117,Z2911⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1523 96),(R u48 Z2331 48),Z3318⟩,⟨⟨Z905,(R Z4150 u114 114),Z905,Z905⟩,Z1720,Z2560,Z3629⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3880,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1193,(R u70 Z1941 70),Z2823⟩,⟨⟨(R u91 Z510 91),Z3976,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1411 91),Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z4062,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1571 91),(R Z2376 u112 112),Z3373⟩,⟨⟨(R Z973 u52 52),Z4166,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1763,Z2632,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
