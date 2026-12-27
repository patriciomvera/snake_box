import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408169) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 16107618358) (lf 57727112241189) (lf 57727112241189)) (lf 140200686117051) (lf 13134550210374361710628)) (node (node (lf 1319057) (lf 3424613) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 16644964472) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 109412288176132714901618730)) (node (node (lf 10404368998033204142098) (lf 12885426181) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107859607) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 12953329823) (lf 589841) (lf 12953329823) (lf 12953329823)) (lf 103916399583387) (lf 68725718605901) (lf 14093889002893577404510))) (node (node (node (lf 1122437) (lf 3424565) (lf 1122437) (lf 1122437)) (node (lf 128104984289417) (lf 117660629778496) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588751483038) (lf 13208337187768711561254)) (node (node (lf 3556941843) (lf 3342701) (lf 3556941843) (lf 3556941843)) (lf 12819226791) (lf 58829979607107) (lf 68726792429613)) (node (node (lf 4093878299) (lf 16643981317) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 5570600981) (lf 1085497268139327664)) (node (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 69825364451359) (lf 1729453183732744256))) (node (node (node (lf 237585) (lf 3277117) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 16912449608) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 66527500754985)) (node (node (lf 47832446984211) (lf 3539321) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 5167996997) (lf 9298240007368016167116)) (node (node (lf 14832345237) (lf 12482723847) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 991319) (lf 8658034745)) (node (node (lf 8412490009117514285188) (lf 105564391079976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 140202699612367) (lf 3195149))) (node (node (node (lf 385041) (lf 3375445) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 139652607492186) (lf 4094009381) (lf 4094009381)) (lf 111063963566275) (lf 1117024664621465828)) (node (node (lf 2214797335) (lf 3211649) (lf 2214797335) (lf 2214797335)) (lf 29140480991253) (lf 1695823) (lf 132507192090799)) (node (node (lf 12819112095) (lf 1966087) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 104576584825608357357961242) (lf 70926889492541)) (node (node (lf 96218610196643) (lf 119858847760436) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 7181475939) (lf 3195163)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 89464347790445215167578120) (lf 105565599039546) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117039) (lf 15638241477)) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 130857723322570)) (node (node (lf 102814874558611) (lf 14362001413) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 1080978823360118928) (lf 132507192074449)) (node (node (lf 12953329817) (lf 14630469649) (lf 12953329817) (lf 12953329817)) (lf 855787295844155546) (lf 14832853197) (lf 14093884496544365527102))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260913) (lf 128108608413863)) (node (node (lf 3557007381) (lf 3359091) (lf 3557007381) (lf 3557007381)) (lf 1450033) (lf 120410416455883) (lf 139104396091627)) (node (node (lf 4093878293) (lf 17046683653) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 6241689621) (lf 811091)) (node (node (lf 29140078370853) (lf 117657945423896) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 14967070935) (lf 3219847))) (node (node (node (lf 630813) (lf 3408193) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 126458199326806) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305118384) (lf 57731139051561)) (node (node (lf 118207768879251) (lf 3391869) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 7315628109) (lf 1957999)) (node (node (lf 2214846487) (lf 589831) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 8120885273) (lf 8523849851)) (node (node (lf 1368103) (lf 125355600674856) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 9371950412022486253726) (lf 3326221))) (node (node (node (lf 9961593105864873607174) (lf 3490133) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 136354743648356) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 1925227)) (node (node (lf 6789122479188201341064) (lf 139269) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363446580124630417428) (lf 6375989319) (lf 140203907735759)) (node (node (lf 14966579355) (lf 16912449543) (lf 14966579355) (lf 14966579355)) (lf 9150418326558640242840) (lf 122610379350171) (lf 14020102025499227422780)) (node (node (lf 127005338443943) (lf 16107601972) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956087) (lf 6913024067) (lf 3522847)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 125356808634426) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866551) (lf 1062977070777794724)) (node (node (lf 3422773267) (lf 3539303) (lf 3422773267) (lf 3422773267)) (lf 7449600047) (lf 963883583311200390) (lf 130857655943338)) (node (node (lf 120407194820755) (lf 15301640197) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 679955) (lf 132507057856689)) (node (node (lf 6644080675) (lf 1966097) (lf 6644080675) (lf 6644080675)) (lf 35738222026805) (lf 139103053766813) (lf 17114579134))) (node (node (node (lf 581639) (lf 3522871) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 139650862661696) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228421268288241696) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681342992) (lf 129207314784459) (lf 130307900350637)) (node (node (lf 10805813403) (lf 10200743943) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 12617996332616565440534) (lf 2072825)) (node (node (lf 88253503491431971867082756) (lf 128653061865496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95507501207548606221221916) (lf 14967038159) (lf 3350935))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (lf 869298094524989600) (lf 128108608659625)) (node (node (lf 100615985488019) (lf 3539325) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 15906480331) (lf 69826438324303)) (node (node (lf 4228112411) (lf 14630469639) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 8120770585) (lf 8523833451)) (node (node (lf 56628003282983) (lf 136350717116456) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 14832771233) (lf 3260687))) (node (node (node (lf 1433759) (lf 3440987) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 16108011622) (lf 12685025453) (lf 12685025453)) (lf 112163408068740) (lf 59930565173323)) (node (node (lf 828750302635278472) (lf 10201636888) (lf 828750302635278472) (lf 828750302635278472)) (lf 1499191) (lf 14027448519) (lf 131407411994799)) (node (node (lf 8191210140627843104918) (lf 10201735192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115739) (lf 999920078253801626) (lf 16980484317)) (node (node (lf 127005875298467) (lf 102266795671606) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705583) (lf 1876069) (lf 3178789)))) (node (node (node (node (lf 1089541) (lf 3309873) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 136351925076026) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833759) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1663051) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 15704342533) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 761939) (lf 1085498367919587504)) (node (node (lf 11208532131) (lf 16912621692) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 1826911) (lf 70927023841401))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 15435874376) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 66527500755045)) (node (node (lf 30238247673875) (lf 3408249) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 129207314768067) (lf 132507057823949)) (node (node (lf 10805813397) (lf 12080021511) (lf 10805813397) (lf 10805813397)) (lf 94300641436780481776779288) (lf 14430027926) (lf 2072757)) (node (node (lf 125905424130211) (lf 139648178307096) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 17114587295) (lf 3514795))) (node (node (node (lf 1679517) (lf 3162443) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 128657491050586) (lf 7315234859) (lf 7315234859)) (lf 97322144410151951708749891) (lf 136905372803301)) (node (node (lf 6715326495144419672198) (lf 3441023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 6375858207) (lf 15435874311) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 51133398278171) (lf 8255266875)) (node (node (lf 56628540203047) (lf 102266661453876) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401632412) (lf 122060556337312) (lf 3162391))) (node (node (node (lf 139273) (lf 3342687) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 16108044394) (lf 15906349229) (lf 15906349229)) (lf 125358017388676) (lf 61030076801067)) (node (node (lf 50031738724379) (lf 12214255621) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 14966972619) (lf 140203773452463)) (node (node (lf 10625473221738958618640) (lf 12214255633) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 94905178115550791936065562) (lf 1810525) (lf 2089087)) (node (node (lf 8486322024707362447494) (lf 119858981978166) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96111964126363120197550110) (lf 59930430971941) (lf 3162407))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727649128487) (lf 136351656640566) (lf 57727649128487) (lf 57727649128487)) (lf 106115691372719) (lf 13134568224772871192612)) (node (node (lf 1450129) (lf 3457381) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 16913399932) (lf 4228259887) (lf 4228259887)) (lf 56630151012419) (lf 131407546245323)) (node (node (lf 87421711769747) (lf 12885991488) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 8781650092566125297862) (lf 132507192107241)) (node (node (lf 106113677893785) (lf 1187912) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 68725718605853) (lf 14093889002893577404478))) (node (node (node (lf 1220741) (lf 3473717) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 119859653066816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588483047582) (lf 13208364209916567142438)) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 12175256455500821782594) (lf 13429720636300764741676)) (node (node (lf 6241361947) (lf 16644087928) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 761925) (lf 1007715)) (node (node (lf 29139809902627) (lf 102264782405656) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 69825364418639) (lf 3162371))) (node (node (node (lf 368657) (lf 3277119) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 17046683720) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 57731273269289)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 7315497035) (lf 9298240007368016167084)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 712729) (lf 1693423836756508728)) (node (node (lf 8412526037914533249156) (lf 11274879016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021021) (lf 140202699612319) (lf 3244301))) (node (node (node (lf 647185) (lf 3391829) (lf 647185) (lf 647185)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 1080992019110461608)) (node (node (lf 2214797333) (lf 1105925) (lf 2214797333) (lf 2214797333)) (lf 31339638464533) (lf 5302214727) (lf 140203907735783)) (node (node (lf 14966595743) (lf 1966215) (lf 14966595743) (lf 14966595743)) (lf 7084382990303170461848) (lf 104576584816600607743361050) (lf 68726792364093)) (node (node (lf 100616656707747) (lf 125356405981236) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244511) (lf 6778806339) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 12482838586) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117023) (lf 15638241445)) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (lf 127007486173379) (lf 130857723322538)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 712787) (lf 132507192074417)) (node (node (lf 7084274890716363292816) (lf 15301640209) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103366643761306) (lf 16980353243) (lf 140203773386943))) (node (node (node (lf 73735) (lf 3408183) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 16107700288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738221944865) (lf 131407143297191)) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622121) (lf 129206509478091) (lf 132507057873101)) (node (node (lf 6241361941) (lf 17046741118) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 1531274456344330260) (lf 811059)) (node (node (lf 55528357437477) (lf 119856968712216) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 14967070927) (lf 3227907))) (node (node (node (lf 630829) (lf 3440961) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 128657222615126) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305118368) (lf 66527500509225)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 14027432139) (lf 69826438324327)) (node (node (lf 4228128799) (lf 1105992) (lf 4228128799) (lf 4228128799)) (lf 136901614297257) (lf 991305) (lf 8389615723)) (node (node (lf 30239321546787) (lf 126455112319016) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 14967087313) (lf 3162383))) (node (node (node (lf 1302663) (lf 3424599) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 138553766936676) (lf 12684992683) (lf 12684992683)) (lf 6778593349) (lf 61030211084387)) (node (node (lf 720660063086346376) (lf 1089553) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 7449731143) (lf 140203907735727)) (node (node (lf 12819095703) (lf 16912539772) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 121510733373595) (lf 114852675792889672121417788)) (node (node (lf 127005875314855) (lf 136351522422836) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956079) (lf 6913024035) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 126456320278586) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 1892455)) (node (node (lf 5570256915) (lf 3359083) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 1035941177349128326) (lf 1941613)) (node (node (lf 120409073901723) (lf 15301910628) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 6107619411) (lf 132507057660081)) (node (node (lf 2886000675) (lf 16643981329) (lf 2886000675) (lf 2886000675)) (lf 35738222026797) (lf 16980353229) (lf 140203706269886))) (node (node (node (lf 1122439) (lf 3178809) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 14362001480) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268019740704) (lf 127558852591782)) (node (node (lf 99516339658901) (lf 3539315) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 120410416439491) (lf 139104127639757)) (node (node (lf 10537361557) (lf 10201653272) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 122609976533143) (lf 2040037)) (node (node (lf 88255274378863047984037892) (lf 16107372568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714830349899919622172) (lf 17114587351) (lf 3416479))) (node (node (node (lf 1286277) (lf 3391811) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 139652339056726) (lf 3288703019) (lf 3288703019)) (lf 1597507) (lf 136905372803303)) (node (node (lf 118208171532435) (lf 3359103) (lf 118208171532435) (lf 118208171532435)) (lf 3691405347) (lf 14027432133) (lf 69826438324271)) (node (node (lf 6375596059) (lf 14630838362) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 1794139) (lf 8523833435)) (node (node (lf 56628540153895) (lf 138549740404776) (lf 56628540153895) (lf 56628540153895)) (lf 7084401006900703232156) (lf 14899970256) (lf 3293455))) (node (node (node (lf 1695903) (lf 3490139) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 136354877866086) (lf 15906250925) (lf 15906250925)) (lf 1026932878448541828) (lf 59930565173291)) (node (node (lf 828750302635262088) (lf 11275378728) (lf 828750302635262088) (lf 828750302635262088)) (lf 30239992635415) (lf 14966989007) (lf 140203773485263)) (node (node (lf 1318945) (lf 11274616849) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665770) (lf 122060556427418) (lf 16980484285)) (node (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 57731139264549) (lf 3195173)))) (node (node (node (node (lf 172037) (lf 3277107) (lf 172037) (lf 172037)) (node (lf 101716168319113) (lf 138550948364346) (lf 101716168319113) (lf 101716168319113)) (lf 7084410014100092207262) (lf 61029808136231)) (node (node (lf 84672462880915) (lf 3178861) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 58829174317131) (lf 68726792478797)) (node (node (lf 1286173) (lf 15704563818) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 679957) (lf 8892402629997261095088)) (node (node (lf 11476967587) (lf 17046683665) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 69825364451415) (lf 70927023841345))) (node (node (node (lf 40134926082057) (lf 3506491) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 15704342600) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 57731273498697)) (node (node (lf 30238650343447) (lf 3424633) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 981897982156300482) (lf 132507057823917)) (node (node (lf 12684894365) (lf 12080701492) (lf 12684894365) (lf 12684894365)) (lf 106115288719541) (lf 122060220711062) (lf 1876149)) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472891) (lf 122610245099727) (lf 3547567))) (node (node (node (lf 1679533) (lf 3195211) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 16107913306) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 132506789388457)) (node (node (lf 7895918115861830975622) (lf 3473791) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 92484965266054652776169490) (lf 15906480325) (lf 132507192090855)) (node (node (lf 86441664369572614550798358) (lf 15436144742) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288604825) (lf 52232909905995) (lf 8255135803)) (node (node (lf 88858040197222780681601030) (lf 105565196386356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298010295745849426076) (lf 14899871904) (lf 3227927))) (node (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 136355146301546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 61030076604459)) (node (node (lf 50031738740763) (lf 12214902838) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835849238) (lf 16040714443) (lf 8855513644349823500462)) (node (node (lf 10805829789) (lf 12215001142) (lf 10805829789) (lf 10805829789)) (lf 94905178124557991190806554) (lf 6241869901) (lf 70927023726655)) (node (node (lf 8486322024707295297670) (lf 125356540198966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405495) (lf 59930162274341) (lf 3211559))))) (node (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 138550679928886) (lf 57727649128485) (lf 57727649128485)) (lf 106115691372703) (lf 13134568226422339960868)) (node (node (lf 1712273) (lf 3506533) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 17047617662) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 130307900137643)) (node (node (lf 102815008792731) (lf 589829) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168998) (lf 16174948559) (lf 132507192107217)) (node (node (lf 10805813401) (lf 14362001425) (lf 10805813401) (lf 10805813401)) (lf 104466222637226) (lf 8389369933) (lf 14093889002893577273406))) (node (node (node (lf 1351813) (lf 3506485) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371806279240076607646) (lf 13208364209366475784230)) (node (node (lf 1946361877) (lf 3309935) (lf 1946361877) (lf 1946361877)) (lf 16040583343) (lf 12175328519692063703115) (lf 13429788191944845393964)) (node (node (lf 2214830101) (lf 16912449541) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 761877) (lf 1007699)) (node (node (lf 55528088969251) (lf 105563317338136) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977629) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 66527500738633)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084346957107568115856) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 12885426183) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 8120885321) (lf 16712016057)) (node (node (lf 8412526040113556504708) (lf 117659019165736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557138605) (lf 140202699579599) (lf 3260685))) (node (node (node (lf 253959) (lf 3424597) (lf 253959) (lf 253959)) (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 1117020816129425576)) (node (node (lf 3825410069) (lf 1089543) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608782372) (lf 6375989323) (lf 132507192058063)) (node (node (lf 10671579287) (lf 16643981319) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433594024) (lf 104576584825607806998102042) (lf 14020102025499227553884)) (node (node (lf 127004935774371) (lf 126455917625396) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956091) (lf 6778806307) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 117660227125306) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309487) (lf 128108474179749)) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 127008023044291) (lf 1071986469458493610)) (node (node (lf 120409073885339) (lf 14630469637) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 745555) (lf 132507191877809)) (node (node (lf 2617548835) (lf 15435874321) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 14832853149) (lf 17114710238))) (node (node (node (lf 188423) (lf 3424567) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 136352327729216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96716463925156082222497824) (lf 130857454854342)) (node (node (lf 86321931657363) (lf 3424627) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 120410282221763) (lf 132507057873069)) (node (node (lf 6241624093) (lf 139271) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 1761367) (lf 679987)) (node (node (lf 55528894308389) (lf 125354526933016) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 17114587355) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3473729) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 16107880534) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305052832) (lf 132506789404901)) (node (node (lf 118208171548823) (lf 3441021) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 13758980293) (lf 61030076833871)) (node (node (lf 6375612447) (lf 14362001415) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 598041) (lf 8389615707)) (node (node (lf 56627600613411) (lf 128654135607336) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 14967087265) (lf 3211535))) (node (node (node (lf 1433735) (lf 3359067) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 139653278580836) (lf 15906218155) (lf 15906218155)) (lf 6778626117) (lf 61030211084363)) (node (node (lf 828750302635278484) (lf 1187973) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608667668) (lf 7449862223) (lf 140203773485287)) (node (node (lf 14966579351) (lf 17046757502) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 122610245001371) (lf 14020088513050138345532)) (node (node (lf 100617059360931) (lf 138550545711156) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956063) (lf 7181459523) (lf 3211553)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (node (lf 101716168335497) (lf 128655343566906) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866527) (lf 61029942616163)) (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 1035945575865442438) (lf 68726792478821)) (node (node (lf 120409073868947) (lf 15435874309) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 6107586627) (lf 132506789224625)) (node (node (lf 3422871587) (lf 16644186232) (lf 3422871587) (lf 3422871587)) (lf 35738222026781) (lf 16980353181) (lf 140203706269886))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 14630469704) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228420168508112928) (lf 130857387475110)) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (lf 132503030849709) (lf 129206509461699) (lf 139104127639725)) (node (node (lf 12684861595) (lf 11274616839) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 14899929286) (lf 2039989)) (node (node (lf 95119098552483) (lf 136349643374616) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 14967038111) (lf 3449251))) (node (node (node (lf 1417349) (lf 3457347) (lf 1417349) (lf 1417349)) (node (lf 3020251173) (lf 125358956118106) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 132506789404841)) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 14832771277) (lf 69826438291535)) (node (node (lf 4228112407) (lf 15301640199) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 52233044189259) (lf 8523833403)) (node (node (lf 30239724199971) (lf 139649252048936) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808194401697964) (lf 122060556337312) (lf 3326223))) (node (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 138553901154406) (lf 12684992677) (lf 12684992677)) (lf 125357547602052) (lf 59930564976683)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (lf 11437260579666835947558) (lf 16040730831) (lf 140203773485231)) (node (node (lf 35736342749209) (lf 12080021521) (lf 35736342749209) (lf 35736342749209)) (lf 94905178124558541550665754) (lf 120960977551514) (lf 16980353213)) (node (node (lf 6715398561535624495238) (lf 12214403126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672815) (lf 59930162520133) (lf 3227941)))) (node (node (node (node (lf 303109) (lf 3375413) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 139650460008506) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548590) (lf 13208364209916567371846)) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 58829979623499) (lf 68726792478765)) (node (node (lf 2214830107) (lf 1966085) (lf 2214830107) (lf 2214830107)) (lf 66524816023607) (lf 6241804357) (lf 1085498367919390896)) (node (node (lf 11476983971) (lf 92369177608216) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 52232909938719) (lf 70927023808577))) (node (node (node (lf 684626317392527492) (lf 3522875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204361732267) (lf 1966152) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 57731273498665)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 1053955576194228418) (lf 139104396091597)) (node (node (lf 14832378013) (lf 12214255623) (lf 14832378013) (lf 14832378013)) (lf 101717107974313) (lf 122060220711062) (lf 138555109966004)) (node (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665325) (lf 140202699612375) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 3244363) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 136354072559706) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 136904835899561)) (node (node (lf 7896026205551422750854) (lf 3539327) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 15906611405) (lf 140203907735787)) (node (node (lf 10805829787) (lf 15704342535) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 52232909905947) (lf 2072701)) (node (node (lf 88859811084653856798556166) (lf 12080185396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808193998979228) (lf 14765654176) (lf 3277079))) (node (node (node (lf 401425) (lf 3375461) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 138554169589866) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 109412288176133265261609034)) (node (node (lf 50031738707987) (lf 12482723845) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579116744491030) (lf 14966972615) (lf 9372026984762365821102)) (node (node (lf 106113677910169) (lf 12482723857) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559979) (lf 8389369947) (lf 70927023595583)) (node (node (lf 1384489) (lf 126456051843126) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 13134568226422340206660) (lf 3227943))))) (node (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 139650191573046) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117047) (lf 15906709733)) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 131407411765419)) (node (node (lf 120407194837147) (lf 1089608) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 16174948557) (lf 132507192107185)) (node (node (lf 12953329821) (lf 14362484822) (lf 12953329821) (lf 12953329821)) (lf 104466222637210) (lf 8389369885) (lf 14093889002892771967038))) (node (node (node (lf 1613957) (lf 3522869) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 131407277777063)) (node (node (lf 3556974613) (lf 3482023) (lf 3556974613) (lf 3556974613)) (lf 8781505959783715651750) (lf 113813212455107) (lf 132507057873125)) (node (node (lf 6241394717) (lf 16912523388) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 565269) (lf 1007667)) (node (node (lf 55528894275619) (lf 10201137176) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 12913148743045081579550) (lf 3195139))) (node (node (node (lf 368669) (lf 3375425) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 125358687682646) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 66527500738601)) (node (node (lf 100615582834835) (lf 3375485) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 7315497029) (lf 9298240007367613317292)) (node (node (lf 2214846491) (lf 12886007872) (lf 2214846491) (lf 2214846491)) (lf 136902151184567) (lf 5839069209) (lf 16712007864)) (node (node (lf 8412526040113757855876) (lf 119858042454056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138589) (lf 140202699579551) (lf 3293453))) (node (node (node (lf 385055) (lf 3473749) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 16107995236) (lf 11879686315) (lf 11879686315)) (lf 6778560579) (lf 1117024664621449384)) (node (node (lf 101715631349911) (lf 1106053) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608782356) (lf 7449731147) (lf 132507192058031)) (node (node (lf 12819095707) (lf 16644104312) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594008) (lf 122610379350219) (lf 14020102025499227553852)) (node (node (lf 100617059377319) (lf 128654940913716) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211759) (lf 7181492323) (lf 3522845)))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 101716705222823) (lf 119859250413626) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309471) (lf 15906676901)) (node (node (lf 5570224147) (lf 3457383) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 127008023109831) (lf 129758144315562)) (node (node (lf 102815008776339) (lf 14630821978) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 680003) (lf 132507057856721)) (node (node (lf 2885984291) (lf 15704342545) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 139103053766861) (lf 17114710206))) (node (node (node (lf 319495) (lf 3473719) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (lf 96718788228421268288241712) (lf 130857454854310)) (node (node (lf 99516071190675) (lf 3473779) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 129206375243971) (lf 130307900350669)) (node (node (lf 85837127663781805736280084) (lf 1105937) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 6376054807) (lf 1666398938913718322)) (node (node (lf 55528894341157) (lf 126454038577176) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 14967070879) (lf 3326211))) (node (node (node (lf 1286289) (lf 3522881) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 136353804124246) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194036617376) (lf 136904835916005)) (node (node (lf 118209782161559) (lf 3473789) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 14832738507) (lf 61030076833839)) (node (node (lf 2080595991) (lf 14362402902) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 991257) (lf 8389615675)) (node (node (lf 30239724216359) (lf 16107503656) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 14966988961) (lf 3244303))) (node (node (node (lf 1695879) (lf 3391835) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 128658296356966) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 61030211084331)) (node (node (lf 828746454143238280) (lf 10200743941) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163456660) (lf 14027448523) (lf 131407411994831)) (node (node (lf 14966841503) (lf 10200743953) (lf 14966841503) (lf 14966841503)) (lf 33539064487979) (lf 122060556427466) (lf 14020102025498287898684)) (node (node (lf 127005338427555) (lf 139650057355316) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705591) (lf 7181459491) (lf 3277089)))) (node (node (node (node (lf 873787397950718084) (lf 3260721) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160359) (lf 16107651130) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833775) (lf 61029942616103)) (node (node (lf 10403094675) (lf 3441003) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 7047028805) (lf 59930565189709)) (node (node (lf 837756402579759250) (lf 15436128358) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 6107586579) (lf 1085498367919587536)) (node (node (lf 6644129827) (lf 16912449553) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 1135028616763637916) (lf 140203706269886))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 15301640264) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 1908841)) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 129207314800843) (lf 139104396091621)) (node (node (lf 14832345243) (lf 11275395112) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 14899929238) (lf 2072805)) (node (node (lf 99517145063587) (lf 138548666662936) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 17114587343) (lf 3482023))) (node (node (node (lf 1417373) (lf 3490115) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 126458467762266) (lf 4094009387) (lf 4094009387)) (lf 6644392003) (lf 136904835915945)) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 15906513101) (lf 69826438291503)) (node (node (lf 6375596055) (lf 15301927012) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 52233044189211) (lf 8255266907)) (node (node (lf 56628540137507) (lf 100067638165556) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808194401697948) (lf 14899970208) (lf 3178773))) (node (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 139653412798566) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 61030076801099)) (node (node (lf 32437539397651) (lf 12080685108) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579666835947542) (lf 13893198023) (lf 140203773452495)) (node (node (lf 35736342732825) (lf 12080783412) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550600218) (lf 122060489179290) (lf 139104060407996)) (node (node (lf 8486285992611741450374) (lf 117659958689846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672799) (lf 59930162520101) (lf 3309861)))) (node (node (node (node (lf 565253) (lf 3391797) (lf 565253) (lf 565253)) (node (lf 128105521225897) (lf 12885491776) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751548574) (lf 13208364209916567371814)) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 58829979639883) (lf 68726792429645)) (node (node (lf 1946378261) (lf 1966213) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 6241804309) (lf 1085498367650955440)) (node (node (lf 93469629776035) (lf 98966247473176) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 69825364451407) (lf 70926889590849))) (node (node (node (lf 756683911430455428) (lf 3178813) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431523) (lf 16643981384) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 66527500755017)) (node (node (lf 47832447000599) (lf 3473785) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833321) (lf 1679437) (lf 139104396091565)) (node (node (lf 12684861589) (lf 12214919222) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 712777) (lf 2039929)) (node (node (lf 6641602578041397330052) (lf 102265856147496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 122610245099679) (lf 3178765))) (node (node (node (lf 253969) (lf 3342667) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 138553095848026) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 136905372803241)) (node (node (lf 1253401) (lf 3178881) (lf 1253401) (lf 1253401)) (lf 33538661834773) (lf 8707854109071898132676) (lf 132507192090831)) (node (node (lf 10805829783) (lf 15704580202) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 104576584825608357357961290) (lf 70926889492573)) (node (node (lf 88859811120685952352403462) (lf 117659824472116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 6913040483) (lf 3162395))) (node (node (node (lf 1187977) (lf 3391845) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 139653681234026) (lf 3288719403) (lf 3288719403)) (lf 56630151028807) (lf 109412288176133265261609002)) (node (node (lf 10404224882845128286226) (lf 12483338298) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091751) (lf 16040714439) (lf 9372026984762097385646)) (node (node (lf 10805829785) (lf 12885426193) (lf 10805829785) (lf 10805829785)) (lf 105016045559963) (lf 6241869853) (lf 69826438225983)) (node (node (lf 26940786663461) (lf 128655075131446) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 13134568226422340206628) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb244f84af788d62bdc2fe8883115d30960d68c2516f530a64b38076984f177c2f08a6e8f97230c3e54c25962e0b92611c45d0979308630e8b770bf9307e16582e4983b10441864c1b95b60bd260cc8cd0ed9305e3a586950ec930563a4876490cb22f44324c138dda1e32608ca9f0bfd220645e8880981b303446d4bdd8bbe18f45ee4c0f8bce1b2c028483190a220c2606c88f0c39213e0098099109d302e3a8878298131b243454c078e4e1e0a58acb150f0130165fd878498072f5c3c04c0183ca18ba5ffcb310e852ff61d3876897f72c543a14bf987ca1e0a5fbc5e10bfd1f3e3e7806897eb004c08a884e97e70d1c2274bf18e9e0e743b44b3f8e9e2cfa5f7c4110f1d2fb60ce824e977f177c5df4beb8ed206b44688b1b05c92fa65bf876897cf2dfc3c04be58bce18725f1c2c905c92f861ef878e97bf1b243c74b7b835a2be2414cb7b10512f760d6860097ab029c174405183a6187a027c04f00a22f525edc2c90f67074c397861f0f6622aa5ecc2f511b220b645e882c97af2364446c8bd1119261e0d682e5162e2bea3dec72f11521ef4293c81d10fa0ba429386009307033c1a280f080a3152c4c1404f930e014402785a90b2d2f563988994930f261c29f89828f7f013425184770f7d2b8657085fe97a707c431a4bd183e218ca427c4bd0aed1eee3dd884e979f12045e6c6cb0c392f2e16882f6953f2a7c4404bc9890218825e3c6cb0c3d2f063a58bc088d311a42fe4bc58d2a1db25e0c79f17812f0e3a58bc18d2a1d9a5dfc1d30c412ef6287851115692b162f0869708da17f23d3c8c50f4d1ea63d4846715892af655e806897770b2417b4bb98d0219fc26184a2976f1a545544b838ea21b2c5c14bb586520b2c1c882e497671efc0264bb1835a2bea55cc64508d617f23d2c7a515712ebe203844e975b0e9c3cf87689757029c1734ba980d21b643e9887711492e9e11882350ac2157c07c80fd0942127455a4859962e17fa23bc8c310b10f5e22e84cd08ed0f561eb805707a92e962ef85e114e61b6c53d48d38e921da446387bd11a62aaa5b0c50716c12e8e1a18ba183d608aa434c3cd10d12e7e37381ef0c5d2e761a18304970f123c5c34b9b89b211c25ccc48d173218b429e86e70dca035c03b4b99802a123431686330dce07d25cbc6e70e3d2e5604080850bb52e4e521864914d92e465338a3d0c92273a5c7cb8f147219244e54b8f8c7618f44e14ac382be05ac22645918b222b0a449c4fb09de1c7a2adc76d118e1ef444988a90cfa156c397479588121bac3ca4b8d880e1e42590c18901e121e60c48b20904f209c43c874297170b0c2244b8983c60c225c3c6e50c592e160f8830897070fa43c14b818eca2dfe58988c696fb1b743c64b2f965e1e025bdc8d510f92de61f4878490d722f44354b77911221f25bac915161624425b9c06907f21f44451884296e3120430e4b6f869e2c8243cc7bb11811f5643c87b180d21ec43ea4b6d873a0dd25b5c6d50f012da623d853c96cf04541c64b658d720172403c7bb100d200e45e880296c72c4c43e4b0b803e00745854b618d721c825a5c6bd16952d7e2038b2496bb2a7c4104b5b8bbe18825acc3fb060d2d5e0f5862e96ab17145a9c6f70f192d461508076907f167c3688788876720fc1d9481f9196207a5a7c5a90a6d2d36589878290ff232c43f4b4b8d7e01723ffcaaf0ffd18963658624917720a446a88468f6b1ed445d47df91861f7a5a4c16f08452d1e3c284ed0f052d162d987908f9b01a408087cd0fc323143f04b438586113a5a0c5050e392cfe1cb8768900b208c10587b78f6e201259ec72f103a23544544b3b8b7612dc2bb4b3987760e1a59bc6e30f1d2cd6246853c96671da4598c8b91193232c4644b2f96262072596c1eb06112cae2da853696532abc40e47b38f66222a593c5990a6d2c9619d8306964716cc29b4b218586114258fc34b06112c7625c857696371eec4134b198dc61e32434c3cb00b91ee63dc886890c7232c4314b179106208a58ac8b7162723544694b11911222da587c5bd0a792c3623f861c9617177c3004b098a0a17623fec8b50ff92c1e1b988358f7a20d2582c01d00360ba2581c5e70e5d2b7e56f881e96031f94407c8a3101d2bfe165839d05c92bf63cc8742911323544444afb88d6180257cc5df0bfd2bde3ab850d0e5d2ba627f8ae895eb092c3484af383ca195c3194af18db61a42577c7990f052bb62f086950cf92bae46a889295d30a9403b4ae7874e1e6c3b34ae589a215d2571c6e90f192b8643f8adf919622e256ec2f50c3e2b6e417888f914e223a56cc1d703b22a8e551800295af04141c34ad5870e05bc2b94ad3822a15ca568c3ff070d220e3db8882959f02fc17b4acd83a60bd2565c4dd0d112b263d9881f05cd2b1e36e878e958b1e9c0014ac38b1e0172560c68b0d2209e4268805c957f0a840cf4abd8f9a2aee02687c18f521f0255cc7a300052ade25c868e956b000c02687a311861efa559c2f5156322dc557c8d510511ad635a86b300b92ab62e0856e95570fbc3c14aa9874e1d9a553c4b308c12a961c18572954701a43d388c50f992a863e68068953f1ed44664a9d88ba1a2254dc0cf0a712a660f58632952f0ca44f94a9593e62a4e19989bc952327d42a289f6951f2a344f9832913ad2a3618b831d13b5) (ReplayFast.packedGroup 6 0x215a0e6c1d1039a2a8a58acb150e85333e5da8205085d33361a28ccb819e0c1a664c39903520b92663c5170a2a03ec5514cc588ee2eca661c83910e22e9c1b94cc1890228f265fc3ef159932f61f782f6997713fc2484cb987e60fc455e4cb781fa2ad265ac8a50db132ce40e88f2996320c417a4caf8596215a656c85115d62e9c33f4cab8fb61f3a654c85711ad329e3298a5a994b177c42b4ca399460ccc19489ba9947270419689da99433284190832d13ad32864dd8317137923ce1c888f2993f1d543a98a0e993b0b4417a4c9b8b8a171c0074c998496314264bcc97137a0cdc4d04c9786460c844ce4c6193fe1a544fd4c4782d2046261fca6d0c8e275261bc29f0546067a617c1ef0c6930961258c7f0d152f1e63f8688977f01d427c869111ce093259cc74f0e96285257cc039006a14e24b6c74d0e9629624b3c5e7178d255e4b3895692d70f941f789f292cf1e144a58c4692c729fc34a8a6c92bf05a408b495b984e1a542fe495794122de44f849538bc217f24a7ca790d2a299a4a5c3ef0f09251e53689d514ee2efc50349438e9e1d2450e493f82da037203fc07f006524ee4fd890b13ad24de06a830692671d343a78a0e925f099c345492780b2045a48dc039006e18d2487c68911ce1b1a471c19b11c5242e0d68afe91ff27ec1a689ac91e70b2c19281ad05c9239e344826d0d21238e13481be917722ec21748d583562be2465c63d1849005e48f8016918b242c46248c39206230a45ec8fb117922d649388b49167248c45948b1925622c2457c91b115d22b648388ac915323dc45448a791e2229a451c91711452276489889c90f723cc43d487791fe21da439c90f10e521be1fd8b3880ef23b403b484591d621ba014c8e50051125600c8844804b009424a4033804200ca01ec021007901de4738076801f003c03b400d801a01da005c00b00ed005e4b18016918b253c00b48c3928e005a45ec93f002d22d64b580169167259c00b48b192da005a457c95f002d22b64a58016915324ec00b48a79266005a451c95b002d22764ab801690f724dc00b48779286005a439c953002d21be497801680db01b400b406b80d6005a01cc039002d00de01b8016805300a400b484591c6005a037c06f002d00d601a8016809b21140264003908a000a034c87700d11f1645187c48f5f228c3d747ad91461eb240bc8a3102d1eae45a87aa8feb22d43fa47db916a1f6a436c8c51139216e462885a9017231440547f3918a1fca404c8c310111fe646187f88fb3230c3ec47e9917a1fa242bc8cb185d1f4646587d090ab232c4374837919620da3f3c8d50fcd214646a886c82b721440ad412f90a204ba41ec85110791f2643d87c890a721ec4394459914e1162397c8b30e5d206e458872e8fd322b439747e791521cba3e9c8af0e5d116642a84588fa3214c22c47c990ae116216dc81b05b5056e3f4815a825f1f9c09740698fa601a23e2c7d100d101363e4804c8f871f0c02647af8f8a0132001c7af00051eb63d680028f571eac001455b8e96156a5d3c759174d2bde2f08af6930f19244c34c218bbe30825ccc00f17312b660178ad8973700e461f47a3803a1e8a588c5df16212e0e3ce8b828c4b179c3124b7b868a30da577c63d16f5031601680c4856301f415842af80fa0aba0bcc07b02f12aae3aa8aaa836300740d841b3803a06ca0eec02f03b9076e01781da83bf00bc0ef40ab803602aa573c74915cd2bb63a48aee8a131d2c576449584d23182013c0271735124601c8490892700e424a44758072124a01fc02708e900ce019803e858f021428440b5804602d2041c083058d0b1604182c4831702040c5403d806600f2574c03915d1036601a80d881b700d406d41f9806e07e20fac03703e9037601a80dc88e3009c23841c7804a071a0fdc03703f507de01b81f688e7009c2394479804e11e20e2c0250389070601281c0838700940e141bf804a06fa631c02318c5308e2668c2287af009c1eb47a38bbe17a42f5800303661e8c46187f0992b016c1ee4c93891e18d2581c1890bb922ae46588ab160532460c18450991f1404279871e991b1c6427a8720991712dc37786889133229c44c4c89837a08b2643c2e5104322f4410489591962252642c1310895320e0b483869903141c2ec4c7f8d561ab402e4c7d84860e123e5c7cb00d131ee136824e98f316b43c84be589022f9263bc61b05e931d6148828f05e931ce09582e68f8f013443b87c689af1c6426b871e98e30d743a34c6f830e1132636c7490ecd31ae2d485348f4f1e9c00147c1809a1f0440a4c6984920e12633c38f0709319604e82e698c7025c09980b498c3066c0e24c5f833a0e1262ec1d70bd6187a62dc6cb0f013166125838498af0e3c2244c558302044c0b84c538cbe1d1a628c38d070a04d45604b658d261a2a361c6bb16c91b06360805b0d85313e0f58304989b07ac5ce4c4b85a20fbc1ba4c4995561e0c623c3e513e5107e0f8830c883b107c038841c988b0fdc621c5a50f093106393872b181a1e0a61fc49109e213fc38d4c3d95be0b9261dc5930b2a01721e9c05900b60f4a61cc16f08412c4631c87431622188261bc40501960c1a61aca15072e28a2619c31905a20f8417a4c3191961434617c8ab0e5d2b762f38adc96a300dc5a84c2d8dd6104c3c74c2b8596)) (q (ReplayFast.packedGroup 6 0x113c13883db027e00cc0794d71865a0e3c2a7882707ca0fbc39b804f144a244c4d683cb1ae2062461d8d7f8a0e17726b8c8690042008c47d88f103120d1407941df865a0f941f783df03be209c2a78d2d0e6e28944fd80811359077e1f283ef07be077c2a78d2c9a4b116c23841df8eaa0fbc1f883e50732077c1ef804f0e6e289448989fb0f5230ec1608449068a1fee2a789ac8f53013c3bb8b4b030e34920efc32d059617c40d686470e8622e445f88b710fe207c3db8b0505d2083405085210f52215c3fd88150bca177c0ef4d6585821132699c50d0ac134be45c87429a5b28145178081136d34ae160871c9a4b113438985dc83bf077c15882069a2b08044e74cff99920dca56fcadf05cd33260c78255047130162d48cd48f8306440d942019aee1f041004b4d9a562a823e0cc050f82264448e89610b320e743aa8cc9064a0cac51589b30312175c6bf85790a6a2fc452688c70b4a168c2cd8b4c99930e743aa82cb1a2a23344638821106a2c4c57f82e719920dcc1ba8783168e068c050815305161f3c03487ab102233fa68ac39d0eaa0b2c5f887670b0a161c69687c71576227c68a86a31216207441a8b1306e60dd43c18b4702a60a2c5504d158eaa0b2c2ab882119f20b9c0508d328aaf1d5441c88d90aad30161ce875505961f043c288d911ae20844648bf10e66299c0d6852505d51f064c8891d0eaa0f7c1f783f107ca280451583470e8e1ccc31b830514ce07243e0832b13660624227844b052a09c404147c1835a0e74485882316361edc468820717e21d9c12f8d710b0e16143e042019aee08046024b4d9a5e2d322abc3730cde1e0a100ca81065a264448e8961073a1d541658d8b0402207458d8835162623441b983750f062fc414581530aae3492100ca811b160e744c889610b320b2c6b689b30a8229346b2832d073a0b2c1728201073a150419682cb05ce02846b687550f062d1c6c68bf1119a20b468a4d8d865a0b2c1ce852505cd362e1968d8b1636230457e864b1479362e1f28a2b07de2804196839d05960b9c04e8d6d1366337e0c48cdf1b0f15045264c05980a361c6bb4d898312337a6c3c39d0eaa0b2c540832d1b0e1e1446c88d710422324173852517e1361e1ef83ef140215042a78a4d199a26ca6c2c83d11a1080646c882d0f6a32741008afc99bf0d1466f4d838312175a6c0c327175535fe0c485d70bb6135427882c68fab1f542d34d7d8bc2261a6bdc45f09ee12426bbcd770e622a0a6bcc5b50b6233b25cac8830fa50836015802f12aa06b41054085841a06b44c5408183120d14225404f972a0204042804f0bb935de5408ccf8a9628f24c1c189130530165408d750eaa28ac1f28c050f0a236446e8821199d349e2d485d687370b2c1cd8d269aeb0cb41928a2c999f1eec5408ccf145535ce13187669ae30ac412f839f0ecd35be2f687aa9ab335640bc4d39832e34e26b3c82105cd34ae0d68d2b1a2d34be16588c7106a0dcc1458375119a20846b380690f8a2a8440887e51a5e144468981010346349a5aecb5d17e135b61958baa9ad72d741734d698e66299a606c6d508fe30345b54d67803600741754d6599aa28026b1c3e50f09358627b84bc9ab7356c2b74b3196622fc26afc47b1535357653d85e114d1333e1c88cce9ab705a42ba4d598f8a1fba6abc1f30c69355632081d30e862ac464e4c73859631ca3e6c2cb05ce0dd41b980a102a61f32639c39b18e5354e2648aba9aa308bc3454d4f873e1d9c12c83729a9b0fcc1f88aa091ab1a8446a4cbd85a232f21bbc37306ee0b640804d4b8c82074c5598afc9a93166466a497792ee002c007800d1151351e5bf87849a8b1ccc4aa414f829e02340804d438bbe18f43004d41904220e269fc00d10f534f600688b29a5b0b2c6964d3b8d9629ca69cc673047134de32987469a6b033c0774d33983e3324698c1a3156934be16588cd118e20843f4883506ea0dcc0cb86790472011c0d481011a5702841754d2585960e746958b4711b2235c41088c9106e33cc6648bf106ea161469287df176534ae165839d0f8a1f2c3f28d2b17e21d9c2c28587176634b66648259160f2c1c40e4d2b859623344638821106a34941ba4d298cf208e2693c0a905d534961658cf305ce02840804d23911e1f4a690c5df130d347e39989c89a3b1ccc5124d1b8e6626b268cc5e113cd1ea668b87e70c020b5c3d44d178bca178c3d34d159956055c17b4d138a1e14443d34d11833a0932687c82b11ae0bdc3c28b27816e2c9a686c50b14a5342e51883e1140d34263f3887d0bfd341e0f8848f19d9083603c807d0419341607a8572851f0a1414782069a071ddc2b98d01871e03d41ba4cab85ee31d465580c499ff33e411c4cfd88d61812580c101160208e267dc5e1149533e628785ed0fd133de120868a902f022c08087e5102e0aba67ac50b0fd133ce165839b19e302a41734cef82c61132676c00f001600da66cc1ad0bbe2bbc36b8cd8904f06b43238827183d33ae0d686048f9b0a2c3e64ce98db618b2664c2cb1991339e17485218e5214843004bbd834606a45de4b29965223ca672c73114b9338e28785110f4933863248afa99bf033c0764cdd814e267266dc5170f5530161f28333180933663008aa1098e2aea66bc98d12b22af266ac0cf0a6d334e2f68cd18a2a) (ReplayFast.packedGroup 6 0x195c114414d8ade1404344414b829605343c2491f88221e4248bc345019e2d62489c4110f2d241e15081f692071d9c47dc8c9109123de1a28189088d23b60fb830c91d71d2c3b448a5851a2292472c195031a0b92452c281085d21b616a851110ad02260448ab4815714ac2a780aa908f1d2c455425b8afa1d343b44019803223dc6f28dde80ab0e8c172805384b610ba011c24907190086274861c803337d44788009000e001402988c50032015449540199246240c0028007001221b445a83a71bea23c402988fb05920c4447588e5004600841f487490f36006417b80b701d605cc218884b108e208458982e70f062d1c6f58089195500663cd8749074e23ac4728019105620b4464881f109623645738dc705ca380421887850f062d1c13184c9024e0a140a68abc90e7074c658486d800a002400387311083378c45941cf8ffa077203bc2a5084501562d9878d0f220a9402a807701ce03346fb85da80ef23b4011802101d614ec0bf8ae880ab37d447880050012001c6df8dbd002d014e4208731039e24ac16e892300aa014c0048007000a22d41ee88a510da1d3c3a5874d10ee22bc43985ad0f1a1e4437986f5082a01da452c923120623ec0298009000e00141ef83e110ee1e441c385ad188d21b64918903074e21040e7892b0012001c0028df511e214b46fd836110f6142c47d82c90622247c4838733122606b4172881d155e1f9c17a85df1b9e072431789168db315e42eb41cf839e002400380051bea23c4420852d1bf60d8443d850b11f60b24491890306220b7402a805307d2376c45a83dd0e921e6c6a38783168e311443686d905e921b647588e5154221b43cd8749074e006441588c9103e215c573876905ca19ac5a682630b0a1a8a36cc009000e00146fa88f10a5a37ec1b0887b11f6074c0e588eb11ca248c481879b0e920fa46a38b47188a01a44528aa10f060e9c16483110046008400c82f71bfa030407587a702e610c44258cf90db1351e1d383e905920c4446c88dd127f208441687bb05ca0bd40ff8e0087cf1e6c3a4857d0b36351c6e341cf8012001c0028df511e221042968dfb06c221ec47d82c91246240c18883e70556073c17a882d109624fc4958de11c030e9c3cd842e927f23ec491890307ce0c441648009000e00146fa88f1108214b46fd836110f6073c17a882d10960aac01180211c0203ac06e893f02d61e42700c009000e00140b9842d074e3782420c009000e00144204d31835234c2678c3a519e137fe2db878c9bfb23ec29682c91246240c1888009000e001405b80dd02ca0bdc0b583e1070e21da6fdc0230042001407780f302be03726fcc785168e1f526fbc4f500ed37d60048007000a37762a688ac924737944918009000a001c456854d1bba23c26f9cd6b0ecd37c614d862e9bdf07d431a4ded8da21f2a6f5c3f705ee055c3c24de9811603fa05dc3f701760bda6f3c0f5070d37960048007000a378e2a588ac9bc31cc445a4ddd86be37726efc7351245377601180211b2930663f48c1888ab11542514ddb8012001c00287311083150445943b18f5e21041d84dd9822615dc343838c9baf102c2dc87909bab1d0c3f388b69ba70eec1c24dd1876a0e126e7c009000e00142f085df115e1bb448b4d13834e344a6e6c3f518ea1e0a6e5c2490d1537261f482f497f31d545fc4dc78e922ff26e2c189089d2b8632381ad15c21d0a6e1c16f02d20e226e0c5b715c536fe011802102fe05ac0744d359a6a23126dec6eb0dd201da6ddc5e30bca1e9269ac023004234d2483c659120e244a6dcc87d0bf936de2008790920f002400380050ca6197c451887b1a42241a6dac46d08ce2ad26d9c7e7118d36c606580e897ef06bc5fb46af8d621abc02e4daf80b2015c3624dad890a121c55143d1879e0f4402e4dab90621cba6d4c3df070d2b26564882a9b4f0e1c135838c9b4b0a1c0c982369b470e9c19281ad1b43220441085ff1b3f1cac172416382c6062a6cec46b0a1a366e5ca85fc9b3315cc2bb8143099e01726cbc3ad0d421d9a6c9c5e5059a215a6c8c0311576364206cc16501b136462748159154108a60f5834b0451027e1d383271042220417682e50146027c39582cd0bfe180434f86a108ca2ad24ccc6470e850206006800f006900ce1b689990eba02041ea804f07de0f7c6c88d93140600cc4da4d939b220db44cc875d01020f541f783df00fe152c4fa8d93134d36560c480f29b270d140c4844f01e609c409f83da9a5b167c5b5408187ca0fbc1ef8d911a5a02045164d2d87ca0fbc1ef854b1a5a287a6c8c54f1b1f153451f4d8d88e21842413c32d104d362e36d862e8103280c04089b49ae3192c57e4d2d93ea02044d34b2f8aa2151c527499987ca0fbc68a87550596077c3988a05145e26641c783470e8e1ccc3298a6b14ea01fc52081ad08d6177c6a1898710fa0cac3f389b70a16260c52849998e620fbc1f283df1a5a15345204995962e350a3d4c59f0f01077e1f283ef07be34543aa82cb03be248c4ca8a87145a1ea41c788690b26141c35e85d30bba166422181890e3a26d43648b2f1ad91ea65018995124602044da832b014e1cdc3d48a690b161dc461d81ad14ba0b04174850d089a20742e887e7174a1c720efc3e507de0f7c1b681df0a9e35c44cc8a05145e26dc019c189068a))) (q (q (ReplayFast.packedGroup 6 0x1d2c75c8ed113be25dc2d48299053e0a944f0850d17ce1e6c4ed8cad118e1db41c78385089227641a389d705a23b561f78ed390ae3a1646b8788995b1cd42868ec90b321cc44f6873313c61a542f0874b12ea23d449c8851195a3a146994be78e962f9a764c7350e623b244f64be797ce305a768c7351d7216d44ef4ecf89321422766c7351d1a3b2e75c89de9d9315f475c89e10b52277a763c16f0c5e18b4761c4fd16a13aae39a873113da15e42be856f13c137c622f84909a2f0b444ec4abf89021b2c6104677809e12e4258810d022a017455f806c89cf013c39a8e9f13b2252c6b189d713b60d1c182829b052a1124227813b15810dc613e87350e6227b43a48975127215f47618ec5118e2c4c42887850f02157c2b084e7093203d40a88aa106e2279c365867713d227944ec86531be20e321b8c7350e6227b42be88f50e66278c49c8e9f0d122764349837101fa345c7554ec58e6a1cc44f6857d0e66278c60a8c1704b61a4c4f3838f13d23a7c34589d905262cfc38c89db0e8a1122761c7350e6227b43a4873313c60f7c14e878511ae232460a8c170d261a2c4f34ec19c823afe5bf8d629d7b1b2c6034e859d0a276275dc4b709721242590c35f16413ae639a8eb78a7e277275ac69518413ace23584811d6318ec6104eaf93b20b444eb4ead899e12f2755cdb30ec93aa650881ad137d24ee49d89bc9d4f15dc2b78137022d3a9604c81168103013c00580809d47033429b4ea183ce0c1274fc04f0492314274ec13f07b93a6e20b8e969d331bcc3c64e978dea1e3a37dc2a50df52b265648ace9d2b2cf44794e938e623a34748ca511d1f14fc52048b5809e0034007800b11693a365a2804f0b6614dc3c685351d1705ac5744e89854633b2743c0d70a6d33b60278cec9d0b03d41c641df85ba077a019c2dd006508060fe82009c7b0c6c71e495b8cd2256a5fbc69917ed00ce0fe80328033007400c4dad806236b26a7c74f1a9d2ef600e8bbc839b00bc0e64ae1865a2b8266bc91519ad31263aa8c489ac71d546b14cd38eae334a5dfc501177d2f362f38bcc9cdb1d3c73648d58c7a2352706c6e71c1934b63a98d2c9b8f1e6c6e3494b8eaa252a625c75518953a0e37686349a73096469c4d1185363442727c4f71c9d30f60cd8c3c81b3026406c4e81809e0034005800f1145230e027800d0016003c4614de18132378273fc04f0016003c006891a9cfb05b41864e7b93a207ac5394b51809e2d42676c00d19d939e61f78c9c9cef0e9c5f1c31117c539d62088304900b033c19f8308807700ec4028bd49ce71d3c1ce8df29ce3029c18a82e69cdf0f7c17b4e6d873a1d9a735c3e91b3139a6125868a9ccf078c1824e65802202d25e5c3e117950a0e218843505060aba731c4010f1d398616482f89cbf00542484e5d880e2e7272dc6d715da0a3472a47ff85f21ffc1054e5997d21e0a72bc25d055d39562ef861e9ca70d3406d4e5186662662603c31907d2177c31e81d30c3e2244447883111b6301c6e44e4f88be11d2726c1270861392e1d58e498b0e1da217dc31d05f5391e2af876509321a4c3444e458636029c1d382c9159238f2721c0a705d939063a783970ecd38fe1d4842e9c7b0fa45674e3b897215ba54cc651153138e624c856e9c6f1fac0bc4e3584be10ba719c30d042e0c1a718c175086138be08a838a9c5b1a542ff4e2b91f610c2714c1150ae9389e5eb87829c4b0b446914e2390ae20ac5674e2198be07d216dc7ad05b5025607980f1012a037270fc39713e13876161871890b319240d6885911e5386e4f88a1d181e2852483c309120e0c1a70cc24b0d1d385e1de83bf00b92afe3418277157e314270ac4130dea1e5a709c4dd0286017266dc51519b5384609881189c1f22044108d9f0c01383632a8e0b83d218ba234c69f08d119de4638851119a15842af83710cee1fa2704c40b0f21381e37c8e0588121e3a656c757195925ee4bd800d0016003c45e4e0385861c826fec783168e052c1428aa09bf737dc517879d151537de3cc879f1461181600f801d0c0937d602688a10d4525c62fb8d9e914f25c4006800f0016229a6ccc2c906220bd2002c0051b310f4600283d09af300146bc4081800a0202357c0050d5d341e0028d0699db00146764c25800a309264cc005193101b6002806c978f00145e3406b800a01aa01ac005006901be002806e806f001401b4af9800a2be201cc0050071246e002891a8d8700143614c3b800a30ea628c00518a131fe0028c7e969700145a54869800a21a22c8c0050b210176002805c9583001456046b5800a1ad26eec7530b361e0269ac135022d30f6134824c956b04e422648f1862e0b2461e87428edf0e9c3b748418db618c2147c1d1051e187a0d5c1730bb100660d581a5156900260d382cd05d1001e06b8306800b002400380051082002400380051bba22b400c8009000e00142a6853f1a6a23c26eec0190012001c002834d1bba229a5aecb5d15fd372e3788dca9bcb1b6c3444de182ca036a6efc7050bb1376e32a8b5687470e8c0d782ec9b9f11d429e415b81f60f8c0ad412f8b5a1e32052c177014a04ba6dfc5a10f0936f606b830c81470ebc05182ec9963168c5b54c478302113a622c6cb1815119623285e30c012d36282871692571d4c2cd8784924712dc36f86888453) (ReplayFast.packedGroup 6 0xa1c12a8bfc9ea30d6c7a7c18901d93d3614a8082827b0d74224844b057a04f402e4ded8da637b2775c34516b1354e2be8562878b0f1c1e2805c914b15cc2b7810d096201720ffc3a7114a10bc172805503fe2ff60ee8eeb036502263cd874907d218642f4808884bf0e9c3cd87491096233446c8e0108622b9c5fe825f1bfa049c6a94c7d878231f27a5cf4b134a0c744d04f4b866a0c8c4f941638bba058c2e9412b8eb21d5c5074089874e0c44164878311b2235c46e8821105a23243dd82f505ee2ff4554805505ce239409584c901113d2647985df167932ee3178cbb0c653d1e3da87429e8b091c0064f4388721e2c2ec4f418df21e3a79fc3b9076e017279ec3c30782017279dc49d15793ce61fd83049e6f27141998a2097531e0c5a38ba89c6b099471a405384c2014a0e5c31905a6072c6e44f358dbe1b840054e139c2627243208a629c2718e432389ca809f013c7094005809e00121e8c04f07a135e60278d788d5f013c3574d07809e341a612c04f184932660278c98978f013c5e3400d809e0032005c04f0015003e027800e9937013c64d46c3809e1b0a61dc04f187531460278c5098ff013c63f4b99809e2e625a5c04f169521a602788688b23013c2c8403d809e00f2574c04f15d10176027805c9583013c56046b5809e1ad2799cf3114d61cc45344f318e6e1ccc5434f2f86e227ac39d8a689e5b143c2888ad8956719040e98ab30e853cae0278385070e090c086805c9e53013c676800b001e003401c86309e4f177c31c85fc9c5b17847164f2584ea0712791c349199534f6027800f1a7930a602785c10b8630a2790c78f1d120c32745ca8507d228aa70bc5d70bb613541634d3f809e385a641c04f0d6a1a2a275c04f00ba1644256856e8853013c0078d3e8767013c18486331d1618ba147c4fb0aee2c3c2b781371d4909763cf8a2a82ab05bc64141298626074c31e85df035a180443e888711122abc4038b1b1caa188417a82f9051e081c17282e909d6055412e842902521f2c1d94f1f854607d278ecbd71ca93c6e78d8a8b0e9a298278dc7490ea6297a78cca830e922a1278bca5d0ea62a2243bc04f001a002c00788769e2b0a741264f1394521e7453d4f119bf62a1a787ca090f3a2862786c1d30c861882785c35d18a53c2627b845f09753c1e00a84b5049d139e02784b109ce0172782c0d5061906e60dc8c369e0701c403a84910026036a752c1651d493c0624785349dff19343174efd8afa305277dc10d07153be631c89e49def05ac29b4ef589e2176a779c5b119a93bc636589e69ddf0c8c4eb4eed82de059c2b94eeb8ff21fc2774c2d10eb630c2773c1890bb53b964048bb29bd3158c2af81531bd13b8e3c885cd08993b6e1b88eb713d53b4616084509d93013c3b88d2b18753ae62a089de9d6f152c4ee4eab809e1c6438b82c10a0e30ec434877681a7034c0354cad9d6e277a273c1071db50dc639a8eb913be1cd44f4837113ce32b436d89dd0ca633a42468b870c5e139c2a68537133e03240668af903de25da656c73513ba1cd4656853f13bd32b6027873506e2279c27389e916fa27bc4f2873113da1ccc4f18eab0f36276c29b85351d92277423d8e4f0d2631fc75881870d92176c2eb86910a0a1c4c0a18cad15863b4276dc58d0ae53aae75586931d913b5e46b8aaa9d931cd44ee837113ce139c4f485370a6a393c3448ec90dbe3b6c4bb4eab8e6a279439989e313ba18ec23585df06e2279c27389e916fa27bc39889ed0bfa220c4678535182a393c7554db987de0b4417e44e78e6a139c1b889e71d9236e2766c749182a2dfc5bc4ec98dc227a2762c16d02de0c1a68bc2670589139e6dc8ec90e6a345c3498ed71d9a27bc2cc837113ce3ae44ef84e70b52235c4f088c91d893b2639a873113da345c4f486931dae0dc44f3868b1d9a27bc3cd89db1b720a4c77087190e8a113a68bc7350e6227b476689ef0e920dc44f3873313c63ae44ef8ec90f36276c4f48db90b520aec4f089dd1dc232b4765840313ca275c2ef863b1b3a0ff468b4cad8e6a113c1af8cac9dc3013c2e7818718fe1c72764c7350e6227b476689ef0e923b242cc837113ce1d944638b130f0a0f7c2738db8973b079c5ce4edf812203fa21dc43b0e8d3b5e0b7873506e2279c344868b09f23b4614e89769d97194c76343719d9a0dc439a89ef0e6227b439989e30d2a277476589e50d963b5a765c73513ba1cd47688eca9dbb2fe45bf8e409da31cd44f486531da20dc45c389770a6e3b6e0668cac9daf3ac423d84810a6a277a768c73506e227bc39889ed0e66278c34a8eb913be14d429b847b1da2279436589dd1d6311ac7584ed18e6a27a4329848d173e277445480c9195b15344cf4371809e1cd44f789e90cd21cc44f687330b323b5c65686cb13ca194c3178ec71b720a5475c89df0e321c7c26b85a91b5e173c02e89e104f214341b8844d0f36276a656ccad1b731cd475c8ed113be16c44bb4cad9dae3b242cc873513d21cc44f6873313c61a542f0874b17ce1e6c4ed82bb1d72277c4ee85a908d6278465689e50c7617f42a6887d133e2c4c1af81890f120f7c2274cad8e661cd44f1846b13d21cc44f686950bc2383432989bb0c5e3b1c324829b195a36e276cc1f30c5d3b5e28086c91d92166439a873113da1ccc4f186950bc2)) (q (ReplayFast.packedGroup 6 0x17283cc50b14a141de527853f147d3f460398fd0a0eb0a943c650738a9e41c62a089a8a0df153c4d9425d84ba2a02836ca8104ba2a0a835c16b02ce026c0355069873a0e5c4ed4d559436281453a8a871aaa274a833ca11167e28927bac2a51ee93f4603a842487af0f5c26cc4d908f10f5e30483d6924f28044e78a2b1a8e27a2239c31d0e850f5e493847307ae1a3c1c18574924f18244934bbf8016419a493c4731fa20f5c7fc9069124e2efc2b7492787ae249a834c2a50d1111ce3048472a0cf01bc45985450b523d72832c00b09f238a20ffc8e503fd418e54490450e8541866228a1305960e742ab8e6ca0bf29f45028a75181e274a70dca131c3626fa818c5ab1162003c0059031116941762a08f5ca0b71bf473f5059899a1174238503b8a6e40ec29a505799461d0a660ca1913d60b2c1ba4531949a33042985055951229ec51f8a4f14e63114240905397ae2f32828c3971455413e165839106e934564f48d15142d41365148c45144d412e03a841aa0931b2c3c44ea99d522762778cef113c92afe8238a6914f62a1c51f8a4f14e61a5455f50478f324092822ca07062e27ba821ca532083290c2a28a88a07f29b45458a531486258c53b8c218902308257cc00f00162be281ec535010240ee06a8489007140e63658a26a06f28842a28a1ea06b116c24850338132036a7eec7991fb9401e53e86cb14e93f2680387769bdf195c6f7447388e63f22818c79911653f261eb8ff91f91405e0078f9c9f933f242d5800f007d11ce239836d07ae0f7c15282a107fa104c14b840d0aea15bc1bf8777202d2a5e54b8a03062228b254bca8d152d405e80f901b08c6166438e85a9200a18d47ec8735202d40862a08feb8a9628ca239d02107ae3fe47f58fcf08e5249e2ba8473801e002c4938472a05f40bc3aa8751142940be50e875914fd40168028a4ca04301c41eb8133a04215d204bc09702652db65b6902d907a1cba815cb3914361d6453e5029948614fc5295027929e1d9a812c54114a1408e2a58a3aa04300fc23c8013124d407e2698478a03b134c38e501b88b600fa80bcfdb1fc218dc80b865f1506253c542878511b2235c44088c90bfa1d9c80cca25074e278a80bcfe112d240543c2900311b222047f2501594da27bc50389d514ee28c44b182c906260e9c465500d95022a0c3cc8a849fdb290c2a28a529fa33f4400a8fed201a1834809800d022605bc2b88c23096211c2809c2a1202309140cf500f88261054006500d802a00fa7eccfd91505402e4a78a82a013293c2a189b4a00f0dfc2ba50058a822a02801c9c914c629944fd8c4517ae303a7f0cfd51fc139464e28e5114413fb63048feca003250c3aa8a1a9fff0a947fec29d0d153fee4ea8a8913de0cb44ea8a7715122acc5034fed802a11cc1eb80591fd93f867f08a8a9fdb3fb47fcc16f02ce15c27f6c0111fd93fde20c8417001904ce09981169feb2c4c6224bc994a629dc5e48a429fe70b2c5b6413981de03c409c80b49fe3179c30f4fef8a1629327f6c1170ae93fae1eb8574979f2364440888d1fd23f945208a5114fa2f3c53a4fe59fb63f927f4ca65148e298c51b8fe789022f327f2c60112b6279c0d689cc9fc732843a14fe18e921d4453e4f119bee3c425b1ca7b14d229cc5438c4516c6256a69dcd3b14f53f7e53286cb14c53f7653d895b14d125a65358969132e29d44e98a0513da04a61648128998333045384fdb984e29942f38a629fb32a147ebc79b14553f563a4874b14fd3f463048fd09fa72d8c2fe4fd187ae3f3e2d5856e9f9b0ca47e5c2c915653f261eb856e9f8f134c2384bc780ba12c45e34fc582d605941c64fc38542108a7e0c165013203727dfca750afa295a7dec05900b60f6a105c1ad064a082a7ddc1d10d9e187a7dcc5b50b6222c600688b09f6f100c2274fb58dbe1b840404fb38e3a1c5c14982670cb60b127d8c38f078a1da46fbcdf7145a1e6c5444faf85b21f9a3cbc6ed0f2d3eb629a8537091e3eae06680809f530a6c3484fa78ca218ba65bc0f9196d3e9615081f49f4716cc58c4f9f818e0daa7b0c4190b721e5a64dc5c50b8e326c06a800b082e3c8264dcf9f0b8a171c64d878f082e39fa64dcf9f0b8e1be43718c9b1ec2005a7d0c3030c693e7e5aa87910f1a3e4c20b84190dc63d847cec00b002d36166c283749f37033c29d8b450f1a10645744f99868a0c2a7cbc6eb0f1d3e5601e82229f27105c20c800e9f2314cc1864f8f81960c2a7c6c4b90d113e2e24680389f0f003c00b4f559f0e0c347828f551efe00d27c4c54f0a96269a7c3c4191b793e161d384309f0701fc0754f819d1218ca7b6c48f080a100c7b64f7f891a18d27bec34316593dee1fd83869eef07ac1a186551eed3de643487769eef0ecc6264f75852e1c72458c00b001e22c27b9c50102de0a940064f7181aa14f27b7c40516a20cec201808106113db60068f629ed71bc437780809ed31c7c38b827305893d9e3fa87c29ecb1b8c3c9433d867a313a7b1c48d091e002c01c4f6183e2003437b8c929ebf04ec0c54f5d801e002c00688c49eb70cf45964f598016003400b4f5783e6341c29e44a7894e140c26984609a0b2cfc1ba85791a092f0651b8a4114762f0450f44f189e212425cdc2c517353d5637b86f901013d4e03f80f089cf16bc2734bfd831a) (q (ReplayFast.packedGroup 6 0x18dc3a2837114ce18341c790ad1106233c88d50ad92a633ac4e6460d870a0a4c224446fa276292a159c60d08de3cfc159805c979f0aec226413389a61cc401f84d3179e11742d7865902652f3e2d483d709a631e45e790ad227e40a488b8e90a28314fc528513f831244f6899913b8a7e44e62a189a6a26f28dc52391358a8e26b2899ca33224b15344d45119946e15344d651178f3642c6510901d8a7e287a5e7c03f0b5e16ac00784d308ba15d4086901d07ae31e486086530cb216a432f859908c618dc85685cf08f2016c5e7873507ba0e125e7cfe11fb60aec39a871d20521b245e78780a15b196480f85dca11b1e04365911e89a700fc22e84d30add411e1618343088d2afe8239076951b423450844d3807e11742ba84d30026257c02c860908f1134e01f845d07ae356c2698609151a1ddc1dd90ad0b821e3c00786f9157d42b62d490771fda1e7481b4a8d8b5a2a3255fcf970cc12a3626983d7007e005422d845d029a2afc02d85750c122a3433091170776166433387391ab618dc2d585a9001e07a45428a81216218d485686c9162a1d4453c5117870a093c879c29b053e18d2546c03f157e016c22e84d30c12407c6ad845b151a19543bb91250776445a546c03f08ba15d426986090e7205346ad83d70c6e199488c83bb0b56003c2cc85a921622a348798a88951b2a348118bc11fd944663bb84d297831d0c45b8b130ea22c543c286cb22052afe01f845d0aea0434269805d07821dda269c03f08ba05342ba810d1ab600541eb8bc1223216b4788903105762afc84884d30b9e3cfc2264abfa26616b42d480152062446478882bb08c618dc80f8abea26716b400a860d08de017478890311e7e0aca5e0c5ad178144c61d38986a25f0a5413d4bc1807e11745e08a81214a4082896c3b7056544ae87c8784856708ec159512994060fa451651278b524082891cef10d9629d41d38a26a22706b44e84bc1807e11740a68575021a356c22d83d71782195489191131a7e0ef41da84d3222e4496373871d052a18d254aca95063a0c844e05117801e0b142795113870a444c80ec2932039444e00a824f224a003a5e0c03f08ba15d46ad814d0c1204348918fe10b320f5c23186370cca16ac00782b9203a0e141c78d3f076a444c88b84d30e3a1b243c088d71192152c5e0512589e6099c1c251238c121cf2890c23b070913ce27985010e39447e5148b7913fd407611d829f203a01720a6cd5b029a4304007511d9fc2445c845878111ae232488dd027150544662d6900ca07f15d41c0868e957f1c743648abf207d445e5368a7f21fa2a2a10ec1e3060a08740cf5115a1161e02889ca7b150e43f4534511193fe0fa4514510f82260e32886c32d1629404680881ef0019442e11f819ea2130b245005107874e28aa849d09313a54416036806f00d6416a881ca2707d227f25c1ca39143e2e0c4fa510184960e32801c9fb144a0fa480150ff944a1a5451450fd92b62a7c5e14c37801a404461b82950e3943ee00681ed20213af652489c51442292c75e89f6a1f33a2c50050f78a82291a808d011001943d651c8545149143ce5018a2d07d2415279acf3501b5058e0b190f183e60c12877c39d1ad9058e1a68162a1db0fbc50050eb94c6272c51388f313c926560d6899511e543a654f85fc807f182401f4ebf9d7e2cfa873c9430ed1439659f8b7f17f1438e4a1876920d228744ec8dc7141143862a08a0c9867074c61950dfa0d243244ec50dd819602027a3c8cd19463d1a86dca17167e28aa86cc541138942962d4856ea133417c5eb9098a0e328544e690a513fd2f2650e8a7f14ee27545038d0d05a2074c2f38bc90fa52cbe38a844e908716642eb43f98d96179c5e689670f0200c414684e902b21f1443a88430b4e0fe45b889c3006627722a4d071165e1524519430b99da020418550d7862e27a286ac1871d4a15ca869c0990069342e6858a1c9793223c5e450d194260f945134f3582da3cd2867c3e914113cd60b285709a971b8479a897b001a3a0443b88b1116a10a4459832105a20fbc6a550cd873a2aac4eb414d896e0532159c2b304f5429616883212149432e1f28a169f9f12dc7e74367807a0d9c111423986f20dd41448238a14f1d3c85350c9874e2822642c1351909431e24088bf111e3c3255ac13f156943167b381b0a1870b445014c2f9cfe30bc48d4adf95be1d0a860c689053e1a3a85fc317065e268285eca11155627ea85dca2b1ac6285a85cca13129627f285bca0113d20c5c17350b5836a067a859c23d0d150446088806aa163079c182830d069240ca857c34902c542b654b89e8a157142c6cd50a994120fa44f850a7873a0de2852c3ef1565428e7a2868aa14316bc2b9509f980e25ea7cfc30d060a3e7c01a4eaf98563aba804d0732011025e0b48096a1231b9c848509d83e60c32546ca8d152e275a84dca1b07de281284cca1b14ea29f450286cb1555425e50883e51449425650d83e5145d424e0d689eca1230aec38e508f8016045a846c3e11449419e8338769182e30d2845ca710d9629e2844c29d052e09ea843c9fb062e278a842c2430d1d33ee67d8a46a10729bc4e68fcb13fd3fee50389ef05923fea840c5bd21022ba43c650818b7a14d21c1c3830aed41fe0b5808087af18241eb507d94322fc44f5507b8b1a) (ReplayFast.packedGroup 6 0x22fc4478a0b142626fc50a832d0d962f3458a8be508f6166429a8a0c97f73f8c45c88bf116e1ed4464888f1626386c5fd89e713ca275c60789ba97f72fec635c9cb1e8e29ba5fdd0710d96418455580331379181e3038bfb1662306e820879914e629ec4e88a3f13d62864365839d0596306c445914f17ca11ec6358a4e9837207c4238d6d0a1626d46028a4e97f715e45fd8a89143a2a2c4ea89ef17e20cb45ff4bfb983629d45438a1b14fa274c4f681df065a2fec6224c1b8af2306c5398a7b20fa27444f58a19118e00cc7fa4c1b8c0e0bc42bc855318362bf4831ceb720670cb479ac54b1385306e60d8427117222fc45b87b51192223c58990e71e6a272c53789e514263d1e01990609e6b40ac79a897507f2279a79ac39d12fa0fe450a4c1b9e8e438a303c5790c0e134c598ca8910e7152c52144d39d5e234c65084d30f32224453a89d3140a426c43948d39d5e29cc53d89d113d6280c50c8313181e074c1f78c1a8c0f181c50e8a8b13de2cc48314607a132181c7f18a7314f627ac5018a190d960e744694607917222fc45b88c9111e2c4c8738e1b219a0e7477840e78c0e039a69ecf3f1ef52ace8458782954b0c3418283451e692316136838491472c4c88e460ba2522a22259c65b01ce18dc451860b0e7631e41ef84130822100420a81f9118a2acc25985c1154a067a556c56d08c201b2462d06515a512ce259800f116a25ec7408d3d0852020446188af115a00e42f38b0f0f3e11cc86388c4896712cc5564ab392f63a0469e842912ee22d4461832105922aca451c65b01ce182c39d88a320bd30de2e08ae29147016c2d687910f1a30b41ef84110802105438486e9186e2fd445a8d3d001e230c3cf88a2a0631ba438e4ab38f3e2aca073c73701cd3fee207840d001938667ff816f22a11bfe70c824b033e12dc34582a30dfd2e065c087829c7315cc2b7810d095a0172073ce3901ce2a0271cc0e7199d37662bc8e38978f04545698da720bd21ee6d3887a977f0edc62f910a90f700141c340e78cb6039c4918fcd10f622c42d7873b12463f344588113177e37642b983871b4e050c5e34bbf87be103c1ff8f111ff521ee0738fcd124640cc43d85af22a121ee81980e70cb618dc39d85af12463f3443d824b001e002c5df88ac90f72adc345868f0d9215b443d816f071921ee2cc800d116a002c4bb90310e92443443d503381ce44fc51f903322ab14fc5275151801634f28a2c7991fd544fe07390332041448e82f88a4a10711d429a507b9ffe31a282fc58920f540ce4918fcd1b9e044c70785769f9b3ffc74fc6e11d3d373e00780811b9d3e661fd8f98979f0ff45e740e781ce408483b4abf8f021b2c81140e78b52039a158c7cb10260ac2259c4b300dd22a6259800e81cf039c7e68abe89a71e6482f40e791523f8432d863701ce3f342e985070ae60434269805c87f30fe4622403b86260b240e9803a978334ac02e40e79152196c7e6873b0c6e2f041ef80e697833f8482a8ca320ae22dc3da8b13206640a2073cfe1208641dc31b9057117e223c5e080e7039243d44b3902281cf0c14186836b01ce175a5e0d057116e2c4c65187b5206622fc4478bc10efe15048a45033a09a1e0c7789033188a26344ac891504be29d2819c98f12ba246412f8a7c9f9b22a47e5d0a51c1f393c29a4bad94ea274c5438a2f140a3f344f648bd84ea0f72454c8bd1e2222a455fcabf208522f62c4858d00ba3f8432d8637175a22a4269c73b09a60f7c1fe83ff07f641547fd8ca10e8622dc58987830d923bc469590830a0a311474044d385823cfc89f844d11ee06046d38385206608fc13484d3061922a62c4858d00ba14d472791530c16383a451c8a9117a228c459887b06423f2a5d6cbad20832a1c7f5c54b14812eb631b865b0af217c45d6873b1fd6448c46690410a82451479751238f6a454482b8a73090228fa5d6c73b0c6e196c2c4858d00ba15e47f0853508f6393c8a888cd11b21da48a1915507be448c54489ef175a28c28aad1531fc211ec8a888cd18ce1da28a9c577022a08fc11d8039091245328a8c88d0f6a415c8a78a88a247448c605514f94e62f3453d514d801e044c2bb514b945a0e9c4f544d389a607da4b5c96b1a1545264e28a49149627dc0e98ff0a28f174422651078ed2441c4f451459b8e28b28a1ca7f13ce371c514513f85823cfc226844903120da27f5cfeb149d44be7f88623090228ea88fc5df16e1445634a8a2497832f0488f501f807200d429d4e0f85823cfc13d46099e7e0e2201fc60909b200fa62bc1ad1c1d257e50589c3147227d46198a1e89a70a6c897445d8a9628e2099cda3119900fe01f845d09a61cc42b78133007e11740098609203e15d44af81310bb90f5e7ed913e856716ac2d7800e82c70a6c1824133807e11742ba810d1ab604cc1eb8c790b5616a400781631fb20acc80f85dd0312197652685431365058e01f845d1ab616ac007814d07ae134c63c8fe10b5215d408681330b32118c31b8c5702c6197432b900b1fb62a1488a88d9227f220444685fd1fd1058e22e8d5b0b56003c63c8fe10aea04342cc84630c6e182480f873522362a1488a8163225544768958a84a237402c46c888114ce42b6856895313cd315e2cc84630c6e0acc88d865706ba0adc62b911ca2370acc8058fe108c6))))) (q (q (q (ReplayFast.packedGroup 6 0x9d4282822303ce33b259dca3f07be153429f89b5149e301459d85a90c163e343878ee695ff11ac2ef887f11922bec2368d971c92069c5d987c308ee338c2528857059e1eac23e87d08a332a1c2ef8aff14321d2451f854d0a7e26d45278c0516c6280c4a582d111ae215c46485191d7e3ec4516818916dd2bfe60b8a3f0a7e293c2d491228eff039c39e877f15fd3086161834f078a11225b1c50722391dfe8938cc5182e461a146c0e70c6e154c3bf8a3f1bc629cc53d86cb14d22a1c34a899312ca11ac7588b6312b63084274815910fa1f54444828d12cd378e3bf8de30b3228fc55b91549b2339541468782982f1ab48b4439f8d420e7c636477f81ce45bc8bb80e70b32331431b8d910d261c443878feb0ba6417c13682790efe3f6c2cc906120423e242e9917b180a15e42698c1708e60e1446b83df2099418645c887f2311364607391770b32331431b918520c236447f55061a0423e248308c0509a611cc8c5c54b143d36467ed8d90a30f408482f8fca9b2322e443f90230d2a181455c89811b2228e28c2c2bf230a3fac3bfc73d057e016c1288fe10b32154c3bf902120863e2466a84d308e60fbc8c388d7209a0f148bd518790fe461c60b477f85ba3f6c0fe88b9182e22e443f877f2313181455c89811472364451d477f8b0e22e443f846d116e2c4c45f888f106e1a543b1898f123229bc51d8a1517661f0c3bf8e5b15f620243fa8cc903620b5c1b95187a046148c4ad51858e7a16641de81bb04f6408429a8e4f22a5305e4648c172045460e82f91818bb204c42b9517f801a1b84851517d8e12174a8bdc35b22f3062422851779bc62bfa8bac4b911cd45ce80f80c90a6d378e2cc8de30d5a448a8b8c13b0bb145be2a58a36a2db12e44918fcd229945ae08685769bc716640738cc522d61cf20dac27b1c5e06d46f1516ba24645a61de82bf048606ec13d4cf7821a15ca1c1d10d0782090c71788b318b233dc1c1838b022601da8b3ca7314f61b2c3a48993124214243c08bd7229d4596423888a9f1b32647c688b28707103c2069151096e1b7c1c1868c967704545e38b3b071a16fc124800aa2c7208412f44878daa121c30e51619d4a14da8afc3fd07fe45428aec40f081a454246ac8d5153e0ea28adcf3f1e5510a60058428978331fc5e051598dc20aec1fe8ee10899455e2a08984a27f31f42c8511d8d5600fc88e43a98d420ea463641d183a21b5c72a5129899217f288ec6ab0962162426f4e4d91821eec45c88c9075639343b44d4b919221fc34f8f27098a3052018c031005e18823bfc5df116e2c4c45f888f1cb61dfc0ac8e550c3a00bc6a5510d8b22229271fc4b109bd0ab61568e3e9a9713a46a54e49875e3922662c0e70cc911b6236869f0bf92f9e27284548a131d443c088d7112a232446c888117ce38b44ad8bc30a121314130812d09c6331422a4d91917222fc45b887f1192223c5898e2d12b6305c5e18bcd1cb6311413084c5025a3642871c33b060943361dd8776a18f0574098818aa137033c86c50998592215a66cc6d519b141f60d68e2ca0e3272402889fa9bb322544648c171bb21422832cf6f060d418682f85d70ba6061c82ac50700b9410e2a58a0aa0830ccc19a899c9feb284c3658a1481cf1cdc07341df8f46215a073c0e703be2a027b8c0c70069386e4c2894d0fa935562a08a4a9a9715043ea4c6b8d263022073c0e715ff40842d48ab78a6a14dc72788758ade15dc2c68ea48b4f152c1fcc9dd062e27d20efcb310e76039c1fc86a70cb618dc0ef8a3f0b4e455451f8c050f5b15344da45a7943227ac1658a87073a274453989651242400449185531406074c1f78313193a20ac417882d103e20dc44788d915fe0b9c66083730346022c1178ab70d161b246a586230f120514240847f08fa169c3d68874981320e446c83730f0608bc60441df81ce0fe435389230cb618dc8a281df20410be61ce82cb06e5077e17c8a1b13a629044f681df065a35546028551136d0be617c900118d616a46028fe31c361b2434484b91c9e3dc429e80d7214600d27f1c54f1339386e7a38afd116e2c4c3c180331c3627727a3c32d066e267a70dc0330aa2267a635ca0b180a15444d142f9a0023f8c45b8b1318d60be45094c6b8b5231ac3648e0f0d1131ae3c18aab137a00cc4eb42f99d5e32847f188b7155e22fc44789bf13e2074c17c80b718d61b243448e4f0a7131ae05b8b150c4616645b44c1b83920c125fdc5a50f110fe639d83f882ef05dc55e47cd8a8a2942303c4bf00b9134e2a589f487f318dc073865b07f2134c5218a890c6e0fe47888607208616a46c185511371134e60d84d287f30fe453b8a89143a2a2c53f89d513de0b2c1ce832d15be1d0c45c88c9108e147c5f843f9a056154c3e6899714ea2a1c50d8a7d13a627b484c86cb065a0bc41fc87428f9b181c81587cd14e629ec4e889eb143200cc1ce9055188a16a446b8573106e03d466047cda056154c5fd82f10f9a25d44ec89e713ca3bc44ee89bb07f22bf419b8545133e30144ef43f9917e22dc4478b1307f11f365fd87cd15fa0cb419789c3133a151460289c48f9b2fec178902b0aa622e445f88b70f6a232440f8837111e2c4c70d8bf118d61f344b989cd0d960fe65fc83f88f9b0e74019832d188a2bb43c28b4718e6263c4ae87cc9c37) (ReplayFast.packedGroup 6 0x3c4e37580809def151451b4ee187be1e4a702c6eb1c093956196890a9c7f0034007889c85e7188417987e69153162c4544e2f9466277428587ac915330dc3c687910e061bac3bb873907a615bc77688a9097933de61b8cf69c53001470cc5bd204134d63758d03882e1e3a67bc78d0f221bac20c88b48b7b16f43c89081195f16f477b45298a52180262dc9c9144a30cc4fd4c03830e17625e0c35b089d053625c814c962f16f43c648d38816170c3c948b3819200d20a4c14902f11f462a789ae8eff276419789a28acf090c71745098eaa32ba275ca2706522792242c9371cce005a1e4c31717750e06125819e81cf0ca44cf4005800a039c330437f80ee243a0f0cce31f5e1e920e6c4850fa100160028b30836b11ac52140058ace06d453980e714d21dfc00281cd03c221a43ba85a919ed08761f9878883c316641c785df0c6e28b439c85a90b5616bc4f58a4f22a2078450c875507ca0b2c10e8f130d961e2446c888d17ca28fa10ec6a90dc21a2c117850b205a0dca0f0c58b1e7a1dcc283803f1eea137c2b6838d053e0a4c38e4005839a1dfc073856703c20f241dd886907960f343ba8773000a15bc59d8ea50952132c31b85d9031206042208439088634d48a883070e3a004446982a31e4a3e520f0c1cd0efe159c53981b501ce28b42c581e114321d541f28381043a3c4c365837e87031c3c8b88b4a86ff1ce44f58a190596162c53986370ae615bc68181351d4a393c41c8a3f0a7a22345f28a4e843b300c5e041e194d21ce44f5858b145a0e3c53985df0c6e0f0479e83c315a613ac002856f11660e041bf81130952199451f800d03c208740cf846b14060684271c601162e2f8a0e6c77f01ce159c5348a730bbe06d431b8c5b0e723b6c70c85990b161ddc59d86930d7a2d2c53d87510d9638a450c81cd13a2142451f878908d63f4a0e6c2cb14e629ec36587510bbe264c4908aef10fa2c4c4448aeb0fce1e248a789670cfa144428783f309c60732714c10d0aea13e47144cef82de33ba714d15f070d38663df877e9bc70b243a885df035a0c4c6078ce78b22222a3dfc58b0eee1c3c3df8b4a98b728b42c587390eee27ac38786a916963c4c3a886cb0f7e16642d485ab0b5e293c8a8850b181228641f282cb1da5302677d810d16c70a741c347bf8b1646023bfc56719ce1dfa3d6c2cb0fcd1dfe62d838f0ace2a1c0da8f1101ce29a45398993124218dc2a98a3f0efe29ec3d683b71e7e417c14647ad94321b2c34a87490bbe11ac7588fdd08fe11f443e888315d6233c33e867f0eda08c42c385850f7d1dfe2b381b51e22316c51f853f149e2d8c79f877f214a15cc727813518111dfe2b381b51e22316c51f858d20be31fc135877f0f59344e15d86e11dc1339e2d49076990720ac17a4c5b836a159c78880e70cca28fc161917b0f593026752853c96771aa44918c830eee15d46ad903f21820f348474567967630242b385a918b6339c4348cf7a01206246bf4ce78ace2cec62d87770e1e2d2c0c385dc99071aa42588f7898132cec2b38c5b190630243bb8cc5851a21a2641c6bf07961dda62dc1b5181b1e748c54c098e1e460c5a54bc196c61aa402e8bc10eed300e35f877704d645f43454bc1826a15ca59dd14503692afe79f83fd08991dfe77387090d15164643f881f19ce215a2b3c1b50f32162c7f54283869e06ec11141b5836a164453d8a730d9628fc0738fdb0c6e0a0c2cc823d11b222345b8877e850718dc0738cc5050606d42c8858b14d23f6c2b38a19147e11ac53d875114e6264c4b289210e7227ac1658b3b11b2235c440888d106e2afc4a9914f0d2611fc6a68d029677311414685088b23449c2b38ab72041159e141858b19ee2d2c3bb8f3d051b141c2e9423d8ea2316a0dac283198a039c11e81b514e629a42ef828d0ace28643aa859111b21ce44f582cb0fd2142c3bfc5a9149d16462b38a190eaa1dfa2b3c6a9007e159c2c884b11c7e38a43848fc91f1916463548f3d1e56248c70c428d836a0a0c51f853f051a293a0dad1270369159e2c8856721090e0e79e8776836b0a0c0da8cc4847b0a0c35480e70b3208f45398a690bbe2cec527858b0e722d8c2858e3b0eee27ac1c78869145a0e0c50c875505960f943f48c08967708f414185990b1615bc727856f096215cc71d86a90eee21a409a853d07063a92284c3df07ca0fbc516850914052afe43f88571a26180211ec23d050514661c88329085d08f62cc85190479152650682cb13bd06d6354858b16c61ddc49181b50ae604d402e826b15821c2437085d902ba423a11ec5490b162d8c2eb85d3030a05fc384850500ba417411e8c828a331664146450990d20d0c5c541b58d5245b488683c1057e090c0da428d8b163f3c71d90828507039c31b8553051a14641418a6922ce2a1a141c637051a14640738553157e3f8481282831fbe300c7f44283a1ea3f8457f85450a11049e09382828a13292c48489850a112bfe48289811476142636587810a12414a55fd16f1fc23fac22e8abf11ae408c2d486cb1bb11dfe3c087851ac6252c36483df17811466334828d01ce331431b85530efe24844b2899314e629a451f8a870bbe1d24606851913d62bfc46b87810f0a1b241ef8b3b1432358c4a58bc1945a280c1a182c316c6113c22481870302062402e8bc1007a)) (q (ReplayFast.packedGroup 6 0x2adc32c80bf148e38bc39a8e250a8626b2717c659146e291c5979134817f12cc55b8e1b0bbe197c05f87351c4a3e4c4e18e2f13ba269c40e8fc9859643ba7c9c5df1f2502fe2ef865f165e3f2405f452989662adc32c8529229f28dc892c53f148d41867128b2e8a5312cc1b78ab716fa400429486611c36177c32f90611386287c7178cb313b9418632f90690bbe14fc7d7c9c51442277c19282cb130d14a655b8e1b0bbe12cc55b865f0c6e1cd47d789c31c5e277443e88c7103a0b2c1ce81ad17e214a41754faf9f5e2cbc7e4c53f22492cbe32f807f06be062407885db012a05ac5974faf8bbe197c7128f938a7e27144d489df05960e7419589869de30b2c0d68edd8fce21f457d4e25868e197c03f818901e203cc2eb80c70b1a02d205fc9a7138628cc4fa80bf0a160b440e98dab1b71386e5068c418a7e282a330c73509650dbe1b786610966196431b8c411426298c53b8a6f147229d4513846b0f360e5c87e4c41896619641b786610c6e2adc7488c411476290c50f8a0b1c3628da620cfdb205638945368a47144a38647f490970a1612043cd888b1882215a712ce251d9f14fc5254e258d2a14fc5108a53141a451460d4e1b9c521a5460dc79b1db92f263cd8a248a0711ac7f2436f8cc212cc32f86590c6e2adc1b7850314a629245198a511496291c8a2846b12b621f4444914912ce0d1c60d45039fb640ac830902b1d1e3f6c29f89c31476282c51b850b1fee1a543f3887d1de10dbe33084b3156e40ac32f86590c6e154c1ef8bc909c2140c364836f14a628344e28a49146629445258a470d2a11ac4ad83d710fa20e446c88890f12074470d81531fe60dc21b7c4b30c6e19647ed902b20c218dc25986590cbe198455b8bc90a061b24282902b1d1e12cc32c8fdb0cbe18dc7e4853f138628ec50586950a16174c2bc8f9310fa220c57587e7119e19fc1b7876c97933f6c5e48a49146629445258a47228a1a5423585fd10fa22248a48403080a3d725e4cfdb0a5a38945e488a89c4b40ac20184051ede21dc45a800d0016003c4bb88ad113a22bc165850b08d61a546cd4bc98a5a3f6c8158bc90a7e270c51d8a0b13ea142c7128c0e8a07198425986590c6e14147d7914f14a628cc5288a4b148e1a5423583d7112e29245258695228a3ac423d8ecf0a05453e5a7853509ee21d28a2ca530d96292a830ca1314c629bc51c8a750d2a142c2358d9b1fef0b2c1b84faf8cc212cc7e885051f5d3f262968fdb14da28447f4850b111614241b84faf868e14fc2e9905f058234ac13c8451031244e27c9c6951de32bbc1b84eb59de227ba714ca3b0d96290a70ccfdf14d933de7ae800d0016003c29f88ac8cc312cc3c686eb0d9230dc2de87910cb218dc3308e1919ee10647fb8f931d023d7400588ad113a22bc240846b1d69386638486eb083632be0b085da91533f6c8158a1314de451453a466188163ebc7408f5d001a002c00788ad113a22bc24086951d6112ce00286611f9212ca3dfc26f04ea1132259c005096619843df906120da38a463c47bf8cc22df40024661995e1efc39b86608f7f001465787bf115132be0028e19195d45165318a49147227f434a846b05a242aa7f5c507078932be8158a7b195e2a026a8c31313d532be65789d1000a16f45278a730bce142c00285bd149e29cc50c8a3f090230dc7f58a0305a2348c7864caf800a16f45278a730bce2a1c50c86370cb628fc53486950902142c2358eb11b361b241688d51140512ce65784b3150144a641c8374a24f102420591509b0b0b443a783971c820f846c24cf599ea293a88ec9e7176a28a2886ca2b140230cc4e746fb8f1a162c2b784fb0df61e42825c07320953f262c585d70f1a1bcc37a8fc90ae52c06217843104fe051c58050a5898a44a2847c4ff09f6118403750618de612dc81fd03f20a7417c2b7504da0be139c2b7428f89fe0a3a427c099109e15dc2678572a07f12dc4734caf800a12cc81f8caf1b0d40fe3c68004995f32bc3c84f599f2610647ac4caf854a32bc29b8ae9051e02021eccac104d60f62804c16102d603c27d5cfab0a6d3f4e7f78f8d14012b2e2588aca9f5f102420588b49c5310242058e15801e3d62614ca171c8228aa469c54314a112ce00285ad000a30a446987371c523ebc25986dd0d4e38527d7cc370009385670a916d0d1645441258fd291a700142d688d29aa33ebc3c748d398521cdc7148a19185228fc32d89d114e6001431b8a870b7a293c240850b186e3fac50182d103a63544516879522a2234c36486dd225e459453d4d5194060b4453987031f620f842f3882b14f61b746a84fb19f6229ca7f5cadb0f2210648a84adb882e1e42381cc3315b63c32259c4b30e061e327e9c415178e01aa7e4c15d0262423a7cac4cf0aed0be63a782f8985300142d680050f2238a40028c29082610547ca4c299c5200147e48e05186e30a470491509f9300147e485ad000a2df44544fc99c5200147e480051fa638a420584091f293f7663f89229fa738a45438a1914e629a42ef8005145a16b42de8a4f0a161e441cb874f07be3ebc50182d10fd220e44668d049f931e447cb8c289f6330cc5014faf8832105c7cacc3722a135461cb874f119220dc72083730d2635427a1c7590f591efe2d687bf0b1621a43c687910a0e3d0a7c6c2d110ad) (q (ReplayFast.packedGroup 6 0x1e428ccc2c90fd1465e2e18790913b104c8078415001e22728bec413082a230a8b6c4b92299442688487e8a2d71d2416483e9062245f27eec4b722d63f728b4ca31140e0c4416483a714da29dc4ea901511961a4c7e650a78e9e1d545454f0d91163c327c9c6930e3122a615d86a70dc21c62294d0a70a5222a450985df22d122a62d585af22da3e4c454516d8e621cac39185ad0b5616bc2cc8f93122a26347408a77144e29d413e90d10d0a3b043cd87850b0a161c46b88c9106e353c17c87c7102234e27c9c5df0e66453a044c0891b9114a685385ad0b5616bc2cc85291492284c53b850b0a12235c7c988a994920b7453880c711513e4e5138d630f361cc453a4e8f8cbe261a294ce1b0e62429c74885af0b5616b42cc852906dd19661a9865c8a530b7474780c70a52196432f91370e9e0e7416582dd22da3e4c519516d8a1614fc3f389a7138620746b645298a5244ec8b6452985960b747858747061e14a28b6c733148d031e1a9818906be197c03f809501e603c40638081016a0aec2018ab49d1f0b2c747898514a624244a68a2114a21d5434283e507221e6c2c285871ac6236446b88210fd2232441b85110a1e147c6a7837305d61f0c0c787aa9d1f3a3c8b651958e664642747ce8f0a7e290c3cd8a1ea32722c43cd88c2a2db142c165916d0e9e215c46b853f143e358c5215191944a36044d65131857244c28c7ca1510ee3a5e2048e96a31b147c17348ad8016003c00688aca3130c9c4d051878d4e3ffa8b6ca2f14a245b4545517784e21c728b4c733142144c632f8718a25722643e9511f91ae2fe2872cbb30f861e943fa80a105ce0bac19281b2a14f02fc83b506987c6413a66cc63d19b1419e1d391769c7b1d5471e4ac985922b22483c011120d352e3cc8d4a87531e6c1d450018c76447a6a9c50d1aa53fce376878d0b5a16dc3c7816f16a218d473f829d0d223ffc2688f0899871d5c6614fe58ef244aa044c02f011137f603e8dfc91770c4445d4fbb9672419a7dcc5f11fc92cbe5978352856301f415848d58f3623527d7c48d0a6918361fe860c9d7f1e6c87246858f363afa33bc6850ced3b063cd8ec09d9b1e6c7664e5b8c72396a0e8c63d03a13e6e2f38fba9aa71d346a94e73859639ca141c2bd05053c1e16590a69d2b1d3c7f94d078b663e6a5f3c1f31a0d25ae1b6896a8967109c25944c189822f9a54bc2dd152d38462d98fb898d701d4783445589821152619c779200105760ae8e10809f09e4027443580f601f421a49238d4e248a05fc731017d309e1738f43103902fe39980be977308d45dc4ac9814e0c545644ab78d96211c46b8c0a930f0d843a3470387ca261a259d1850636267a05fcab7017e3a421a0c73513d902fe55b834114ce0d0450b8341017e29c21a9c35f0e8d02fe25980bf06a619861a3874686a7177c3a784b3068202fc3a3830f06a60d747578fef13d21cbc58d890b139d12ce1a08a670682285c1a08a710e0619841a080bf0e8e0d841ac84b28cc30d043308a70930f0e5c16591768cc31984381c341017e1d1c39a834b1d2919861a08a4d22d20c3c2ef874f06821c0c1ab86608e07142c3a790691d5e1f9c40e837105ce029c4d94341a2d20c3c1a0834706a60d741af8ab7226e3abc47f87030a53177c89d8a3313be261c4e24341956e45a4294834d0e0645a4294834d068223fe52488a98a8626ba1a0d1690a520d04834874f06960bc4454891112aa262c51288ff148e278c4e4850b059635b440e87e71fb62df4536909722ed22a68b48529068241a41a6834b0bbe44ec7d74529a2d20c3c2948a13142228242ef870306b20d844ec8eaf137e44c45054703941a150c4d14529a2d20c3c3818a63144e27f452483e105a2142c6138acf135e0d641b08529171e29dc5be88a8984f0e5c3a7882b105a232442b8c2716fa29dc3cd8c6b18d91c0e8b4830f230e24444aa898b144a27ec52383e1226e0d641b089e3139228dc6198481105a1c0c12f8fdb16fa29b28c3d1690bbe461c510839722660d641b08faf9f5e28ca8c3c5df0e9e142c89d835906c23abc42b882b0a7e257a8c2c311062a26928c1c2d11b5630ca8c0c0d90a6d45f63f4825ea2ef0c9c0538d679ace097a816d02d189538f61688857105638f28b8c3111a1d45b62858d630a12235a8b4c0bf0e8d459e31e8e2ca2cb275465e89bca2c7287c8afc54d1349455631e8de2a21b137426a8720930f0e744c34b298c862722259c9cf142e29c453389e914562ca488640bf89661cc405f490781aa241a89ac3130656268245dc8bb1b31348e6918b709d2b177c50b8fef139e27a4515874f05963a5244ec00b113902fe05f8ab706dd43be5428a3d21163ac285ec46b14793f4e15081fa91a7234c4db4ef189ba1b1a76eca530a8626e271fd0bd14d938be27784cb058d38960058e3e8cc3273c5008fd3145620ac619436f949a14fc51e40bf817e29d41b78b7d0cc22adc259865914ee197c5248543135e4184294c9e5131a256448a89cb1426289c86890eb064a458a05fc4b30cb20dbc5be80bf14da177c5458943143a290c32f89d50c6e2adc68687351de227ba05fc4b30cb202fc53585df096619645358a4114360dbc5be90010cbe18dc33085290a162adc528452993da424c1658edc817f0dbc5be9001156e14a43cd90b10966) (ReplayFast.packedGroup 6 0xdc439881ed23ca2ca44b49169222e1d248468e9f1f9a0f7c3498c7f16fe0e3c60441ed892a00a42d785ab06de1ccc39a87310cbe3a3c01e897b05721bfc0f691bd1f8601dc2838227226209dc36241ed8572197c39987350e6247740f68daf22611bfe74f8fcd04920f7c63f88d322923bec1c791d8892b00a42d585af04da16641b7855323ca470420690290e621ccc7488fe10e6a0dc488b8b29229e125488a88d90f021bfc1a6846fa1fa11ba37fc3050392211224acaff147109b637f8ea080530db4399873506e21cc471d802904da2ca44b49015200644bc1d38ebc84db00a4399836f0e6238ec39a83710cbe3a3c01e8e9111260f7c8a488c50af2163482f8495057e22c4364871904ee469c13682270716044c7e148c59d1e15cc86385d691273a3c32f87330e6a1cc443d8113021a431c0f6897b092714142ed41ed8572477438c84d722421b12014c73306de38ec39a8371112600a40f683df092625742bc88c52051257628285d2918b2ca424a88b1118644544668dc72072450a461ce29147122c68f091db0d2a0e9c5144495944a406470c879b1cb1124e3988e9083db40a41b787330052224c03a919309260c1c39887351c763a4443d8fe103da0dc2249c745118907b65948de1069a0c140e488b080531cc41b887331c7625744498029081a2f1c43d836f092612548638de10bb6175c18685070ad607b423c8461006d125644987330e620dc471d895d005210341a68305039240a43998b290e623f8439a83710e7e1254458cdd9108b2ca47ed9115119a4494281887d111221145138a6f0f362eda422cb5b0c3e12048a244959fb63ccc53a909316ed00a600788b51c4a0204461800d116233b40058e8108520e9c457849500522114186863d035a0c9434a83df1b42097a449c95d06de1ccc32f86ff1d1e3a842828893022a431c6f085d9163e162482f81e308f20afc847871e912715cc2bb905f057e224a795c87b1bc20c1a750c081239938ee1b7836d0e661cd43988fdd1c76448c12186ad1f9a1a2c3648ea11d1e25a48d9909f0226339c2b9838b07be15e41c791da9d433f744bd811319ce41342b983df04861ab42bc88d307161a2c8a4838f0d92476a71dd1c112ba02046768309069a22b237fc34b1d41005e452887b178e04347958e3b234e22f437f8016914b016c2c488a49f6b3ed463f868c9567402c7f08fd9200e2acc53b90ef14d9401e5459007148229d47588a6a956743e455951a99b5e46a28dec07723ae108a8cfc5e70cfd45265298a31140e27bc4dc9107874e2b22559cab311ae23248834ca9859232a26f1ca210a862692691c5af19cd2e3e8cf88bc887b14142d5871f058210f482f85d896e3229c2a18f5c96532e3c5948a3691ff3f6c6f18d2311fe140c43e888916e2452287ec6cb11fd348e523850b1a45251e53b8a53148627bc24089469a47291c53189e313f60b246914de393ba28e44fa8a3b146e378c4e14b2f965e16bc8e84ebda052400c88b91bd08d63af487e91ca96532ca45314b7f8e921e145bf8c6ca11b46f4846911511b147a66f0838ca25f289c4e089db1452378c4f94bc9a2861db43b4869517914456440888d0a063fa26ecca391466287c7148a3b146e44bc3cd8dd91115400e512879b20054446630911107d244528d9ca77148628c45368a0713de27541d391b3059234828f0d1db074e47828f3c50b1a4546f650f879b237947962d585af19ed478e520854d136d47865138a21143e3acc51248ad914e153445651dba22e39663a48e58a3270b141338271070923162828c8d0ba6417c02788c4a13f464c21488c31c4a427c74051d9a3be476489d91daa3bf44ec4fb4e39a0be38e2890d1a7224147760388075053e3a241c68385044e043445e51db921226144a68a2113be46d44d451d994a227b456489b6a3af0a5c38f51d58d4e3f324bdc8c3116a3d74458897b114e39144bb409586a60d7c0c4809523a7198c110844ea3a30d7c0c48094a39f090c357868ea39b0d2c58f8b51060d472e29f8a3aa39320745f14f4f86be3d3a5c0c749170139c61648e709c7712e471d905f009e4212493c9270f0545b60a58430a1430b2418891a299cf263c0898bc7220201aa4c7c07100e645b24aec113081e369c82f90a0928f27545038a6d128e0c4c0d682c919cd246648c895d131e2af28e3c91112aa262c55e51c5862a2f528d2c0cf069a46928e1c2b903ce08aa8d2d1a5199545a68b48a8a96c72d8c1c55169a2d222c28e0c40d1d3d46fe390871705320b128deca37147238a44e18c0713e925a65358a4108d625a28ddc69513cd46e606b8080a36f0b241d383e90622343c464881f10ae46343b44b7794d6290453e863b15f62ddc4b3508da11a440c3c251af8a6a14dc72791aea36b0b2483350cf85ee32f4867451b8a360b9a756c5771d5a15ca750c40d1d412f5e5318a65179a2f5c60551b386220c644dd4bbb86222eea8d8c1bd0c2146be06c8576a35b10342078e14a35709d40e351a9870a469e13c83dc95cb09e45724b89819e2e2226dc4db08f146965a8830897b32f643c151a39ad61da2778c2d50f552b2e565805c95cb1b1c7788ae4983b33b40408c1d12f5465e6168c3722fa465c46151a19b4e093a7e0cfc101dd467e086838c81130b24188808922d546762e1919b882a)))) (q (q (ReplayFast.packedGroup 6 0x18dc398873306e21cd42818488858f005c09e84790e661cd42818731017e09b40e481f10ade15e47ec900b1fc22a0c3b288cd105a43e41634479802e04f428180750e62211423c864f0d8200fc3b59105022a2f1c2bb83fb09f622d223cc479002d211600b813d0e6a140c39888450c9e1b0401f876b220a005c32786570c6e1cc41b88ad3091315e4533900b1fb23f845418765119a2204856848908d606b44e14845802e04f423cc26d0ade15dc2c4811500de122c230873308f1159e440860305c21fa2294c4952321140e25b86ef207d04f600b813d0ca6140c2948015173e00340898eac8a53005c09e85030ca622c401b88451c7216242948f3f058221ec00783ff15863152294c017027a194c28188b1006e38e42b3887b229a117c294487b8ca601c411d88af070914a62b38017027a194c28188b1108a15e432e87310e6a18b41bf86330d921b9c089838706e20f7c20781f51d1e234c8a485291cb20e9c8b14567802e04f43298503116221142bc80371c7219743988735071e09c402787190d921b9c007914d0226117c43d863307be103c0fa8e8f11a6452472c85298f36458a281c6db224611be12186ad0d150b1e16389e8885306640cd862f114e0e12163ca011b3228aa09ec13d002a1cc42378fe1002e1cd4399900b1d5a044c0069011034210a431b86570e8a071c02d8275058e18342e98fd90af22a0c3b288cd110212265338e2d0a0510a600a8ead0226003412290110e661cd439888af070a10a413a8c71038d10a600a88ff097a15bc2bb858d022614a209ec73108de005c09e864f0d82195c39a88b10386441432e84891c72016c89683b720b6044c69e84288913122409e44299162441432b864f0e6a070c39886c10aee15cc22f905f085208ec84483888913229400b87350cae01fc23787451c2e12242b38c631f82431a2b3c87b16c6058482d44898912159c43d48a5802e1cc439a88ff058e0e3c7ec846f0c9e402c32b86371fc2174c2bc88a48acf0c14878811319d91226453840d02c239fa09ec46f0e62005c244873511623e2c01c884508be15e42c4905f229a01c4457890f0e661b042b3912d1e7e04f40e145678e62417c11d858d070a005c31786c90e6a22f448d8567061a0c141a68f0292370a648ee822506c200f2487c23b0e6a3f8414a81e90e66402c36081c3172209ec896838f1fb222965418769119a220453390bd2159159e7ec8a8321f22292237c01708de159c8918e1702c2003480882771b9522965428749124d159e673848488df005c237864f0e62229489182c7128e243c56985670016013c6e5490f921e1bc47c3490f923612e44874947995e348a237c731002e2294891846f1a460ffc4a3446f915e2f1c23780370d6212e400786f1121d251e398912300ae3f64121898f1a4601ac77683df0ace15e41c78ac10d922a0c72c8a84916304544588ad291ff016464a48e789f613dc5e948c5847e0e2a45ac4f71bdd22c67ca8bf4915f0dfc5a88ae90c5d229e15286fc91270a8431a4037806e00e431948458ade15cc089837f08be00e23b5c48b154d1bfe007800d203d19767c585348a5322f4808450399fa28ea24ac9e3059227ea237cbc719ce372c007800d007211ba244c6330c5a0a8c37e448599321bc4006446f9f0230ba214c6fd1bdd07be31781ef033a443c794437f8c663a2431640958cae1244579809484db13ec27b862c817f18bc27f8632812b124401b8632802f005c2de85ad18f202fc6db8413082a1cc41b887350e663a4c0c59197186e2df41d3900f183a003c712800b1d02025445782c906223a3c34a88cb0851062e00b85bd06dd031e2599188812b105420983df12ee45f460e88b51eba441c45340298826403c80b40178e7e0dc400b85290b5202fa00bc0290b5214d400b85a90a6e02547e58e4f0b12417c79f9153070a0fec1fe91af1b9e062477a4095822605ac43d4017805216a429a847b0a6e0db4399873506e21cc47e58e4f0af216242c6905f0aee454c0898095235e005c7478fb5165225a47f090152006031c1d3912e818f031c80a40178aee044c559837f002d025601485a90a6a393c2bb81131f96417c8a9858d0af211ec29b87330e6a1cc466a818b012a3ed42ed8fe10a0a373c136840d070a0e3c8f180c703db290c2a689b8818f2ca47ed8bc9119a220444680c70a0628e4461861c818f3f6c5318e190c39025601485a90a6a393c2bb81131f96417c8a9857908f614dc39987311fb202541ef91ad15d20c0c81d88e7033e42d47f08fdb201606845948a83150a1d948458c1117ad02563988fd90b5214d4727857702263f2c82f91530af211ec399873506e20e1400b838f1fc2402c803876b119a220404a8b2914ce28ac2818da3138502561a5826d09121212014c02903da12542d585af0e6a02541fe8e151eba031c89d409586da1ccc39a8731012a3c2c0638969115a3a7c2374095812a197224ac02903da0db439987350e62125403f896906de2cbc2378fdd22461ab437f8fcd07fe2dc2237cb291fc23f6c4a3846f11fd1bfe452915a892b00a4185cf0b06dd07b61fd834716b20c1424a81ed0b5616bc185449585360a541c6844f031237820f6c34707f61ccc39a887b1e56318c1a9818920c2474c0794029892a00a42d785ab0b320dbc1b687330e6a) (ReplayFast.packedGroup 6 0x97c49f88d0851f20b412f41b58ea22c5208bc1b514d9002e2d68117002e31e458c8b670ada3d6408b87330b5a045c00b8b1900160a3c2de8fef18f200a45b3841b1fe61cc450b878d0d9240ac8058a7914562804533839705a2178458f87e9093223347fc85790ed9002e08b85ad002e15b45b38ff3005214a4005492f93e628944d282d1159d0a3e08b85ad002e1cc458c8a82822f0a3c2d68117161e1e3218dc31b13690a3e08b85ad1d32045c2d6828f16fa361a37fc6ad125e1c62147c5ad168a2cbc37f816b169d045e08b828f186e2a02097c847190504760a3811d1ab1045e147812f0b5a45444c781171689263e83b828f8b5a2a9456d898f051e1e324c7c98f15b704bc2d69021168a045c37f400b8b5a002a552d19d154a42045a24aa5825e467482e898f986e361a43ac69b0d3a1f0a37dc9c1066e2692005c00f001a002a097c5ad025e263c540412f90ea16b4597812f0f3e1bec3ca90368df716b45978d86825f16b45b386fb0dd604ba37dc5ad0df62a0a43ac5ad15b62d9c5978b1710ea2ce48108a7b149e29cc5018a190a16179c16887e70fd2231c41c8a810dd61e543c98a2d07be2a92597d07516892c5e5978a8715061bac58b902496cf1be43c64b2f8b5a04bc4c786f90df521d62d68874890b05f45e040598cae1212005c00b1d5a3a9c005805909792c7e50b8a671fde29e43ac85e1225619f2567ca2114522b3c2f08daa961f1b7454046bb8d761c6a57fc64d0c59045e0b58167022e2c3a37fc00b0dfd2bce080818f06f12b960ce81f495a7435c50043998f4a1eac5d987e304620e64080837884d309a41274ac383d63e9a452c0cb11492a3654689fa9567079405f4aad9502299c3228a3c954f28fc2358a68954b0e5c6824a93837a0172547c31d1525263e375878c87270e4c55d497b8cae12224bbc449089e3cfc1e2827902760f6a4b4c8931472191453148278722209a4a3c5e11e85249e7098742822f045c2bb408592ea02144b9491b864e39ca487cc5b142122d654b8a8f13d522c685f8eef133d22b60de8224822f13dc22f8eac80b30164256806b022d229e53e85e114d5229619f830691470af464447458e8a27b2449c6390c7e28da43ac4130f21211653589ed15c2274a360c6c10a6d1dbe06c853c8ed71be470547459436413c51746fd94f629a434a8a868de3191432389c28d8321d425e8ead00b23a922e1c9f513ba0b241d385c28cb3105c7a0464f874e42822e1cd6b0edd17068758a128adb17045a945298b863822244c6f11c1512160f5834b0766313a23cc26d08be0dfa214c6f10d210ace50b8c9d140100a601c919d0072005c0148653185a30dc3718f2884e714a44f141ef88263d02014c039002e16b463c8b53005104f64168bba807304f42d78038838701c443d4095973e003201cc1ef002e00e4329813d048a02540068844812b1b9c15d8b9709ae173c55f4039827a16bc01c40818e922fa43c0403f84ce093a01cc1ef007e04f400b87310b5216ac01c86570c9e229403f8ced010222b47cc91d0807316ac457837f090a16ac01c8844807f1cc400b80950c9e195c0f7813d0e6a00fc3a285ab20b640448d5860c807f005c04a86570c9e1cd40e186c103de04f42d485ab20b60ff4896803f220a12448798b66807f417c0f78017027a16ac82d80950c9e1b0401f801304e618a422f81ef002e04f42d5905b07fa16a404a865700fe2a943b5427387fa43cc230856d095a182204ac017027a0914457905b04f62d9c39a8273002a40441c28733235616a404a4273802e04f412288af20b609ec5b3837f1f1619640f7c13d002e07bc329824504e62e7c2d7800c84e7005c09e81ef0ca6091413986db19d216bc15942c7945e0fa450242b3915e00e47944273802e04f40f7827300e2228a139c6530e6a091439888af04e600dc005827b16cd09ce3298245115e003c373827b05321ccc8d48718848b13f4280862c83df1cc4139813d0b32005c39a82b30e6607bc31b86570e8a0914089816f1d8a440423c4245802e04f4139873505661ccc0f786570c6e0dc42cc800d2022091445291ab070a3fec16341ef885201c4089816f22021bf40f74429915e00348088245114a2e3c21442b3802e12243278273027a224c15988a59b961bc412486910ada2b945b142b38b5e0acc7ce4893827a16bc00b84890c9e195c31b873504e6166482d88930c5211e43a2840d060911e64f482c795063f847ec8479204e40648058aa914620b1c7f248938912005c32786c1007e09cc09e90f311262d9c556838c9127229c44948a3822605bc43dd1a10719122600b8273027a16bc1bf88af108a00e4399848880731bc4124869116ce12e401c48458b5e0acc00580368913005c139813d0b5e22bc2d4905b04f62d9c24490f11ca64272244cfe1027a3f642cc84791506319c813429985320a5431744799146231a13dc29b053e18ba139c5ab027b005c09e827b0ca61b94282826d0e3e1c5c1399052858f402c46b911b119211ac5738a1e84f704f4244801704f6195c03f82c7027a3c0423c80730b12417c79f823f070a0fec3b5d1d10a0726cc21dc54d147909ee1638017027a1cc428184790e661b0405f826d033206742b7858920be3cfc5df843b04f50b1e09e82c7091315bc27785d2858f04f400b82c70cae)) (q (ReplayFast.packedGroup 6 0x15344d74fc18a1a295a7dbc50d14a93ed628689c694c3294c2898a609f4f356c38e4f9d9fb604ac42b4f99948e28344ef8a21138a32bc5244f97934215344fa4f95946a3e3e2a689aa99673d0c6594f8780e601c43804dc19b823d7469a8d3c9f03288c1f28a0e9edf26fc3248a0a9ed327344e18fe71389026e04d806a9ebb3e5c7accef50f21346668c89e29ea71e3c0b7878c9e9b04dc1c340d18a9a287a01ac0d1006904ae0958a150eb62962487c3ef209117067578821121e17027a4c2a3052a1c62795c40b00193ca669a8b7e9e070aec204844e9da3102c6e0800c93771d3446488550ed215841c780f507111d064e68695139109664dd832f19463284187874104b13b167a6830484b3273c4ce81891da230cc84d825898673b1461d4259933a06245c68259001a141476885791376274c781844b07be101c1fd89d5137e30cc5f888c716261e142cc8ee69e07274c4ce8189171a096400685051da215e41c7804f1e060f7c203843713aa3c7e38e8f058d923962781c143133a0624781844e84b326747688189080a032c12c844b089e050c781c2711e093b460c48b8d1da200340658f029e0b3bac1ed4f0383123d4a768c1890a0a1772762c3cb1da109660c4840504b2164c2838ec50bb12e3615d8fb696ff2e346eb8f02874700241d18b7f05d902fe05f862c90770dec41d85629e0716dc0064efb84de0b12058c0b100d53bd62db85b9001920ee429883a9ddf13f40b6800c9ddb0d247c74cbb802a32ea6adc6df0dc20032273c4e71ab50e961d182e900120bb416783a51b692e3e19281ad0c7a177c43f881f15de18041d182e9098e119c393872d171d3afe0b0815f06193af62be8a5a9a1701cc685482986260b24577882915993ab61688dab1939324e3778c9289a31a2c34884d1097532a66548b789d4f05bc0064e43874e390a011c40d00453a86039807508410b8644088650fd22bec170852a82cf0e2c1c2816708453a7e20a841300193a7616491c498c7318c5df4e998dae0fc43c14cd18bd23342740c40b0812003221cc4391ebd39fe5438a89145a3afc50c4e61891a06e22eac15f0ba9070613b81c0848b09141bf4d8f9f12363c4da447389a23c242394e5d8c0a244271dc3ff070938e61ff800c9b53017415e917a8647280419189b280df1954161822480db3dbc19e406b80d601bc036800c88e71a0c31641e98caa2a240f482b908e600345c38fec88e71b6c32a84730c5d2b5e35585070e2d11ce0f482b9057e19540f2820f04222a2436d84730d121c5c2658ad688e731fc389817b0bb617746bc816d028203a483941e98caa1b6c0f48a890e32135c38f85051c1a003423986ad0db61a4456bce3b19d111ce32a86db0e3e141438c869318fe1a9c53686a91c1a003452186ad09ae38a4503862f02f6191454581c903ca344456b8105146211cc18e88b9116e21fc4648aaf15721c8c395876705ea0e3c6d441e99c72403436d865503d218ba56bc0711ca609320f4ce39201a3c4436d86551c3a31fc35682c309ae1c7c28281e9001a2b5c3164e539e7e0ffc2264ad79c762bc46888f3f07fe2b5a71dc4e71e1138e654286db0caa1aa434586890e2e1bfc2658c3b0eee3cf46888d8a9c5307ac32a8d8a9c4b15f452e4bfb8dce1b9400644c39af214f222bcd4d17f62a8212cc8690895065e3a6883910e223341ba83730abe1db40cb84570986096465b4e1f950e0204544408384ce020a70aca0d05a227da705c33f199537ee31c8dd49be716cc3c94b27964e32f26f7c7550eb628c40058a229bb319c42af45c78b8e17140064dcf805a00bc730893c85231e04148878496870d6c5a14db790161e9c07e82389b4700346d0c5b71d3135ae466825a9acf1e3c5444d599b0239c44f94d3d88320032691ca23138e23cc52a490f905a1fa42ef890e9a1b412c3c785010f21342e03a84229a0b11ac4d34cfda27228ca597c5b3165d33de353868a8c472dac36a84e90c4522ae3ab88aa99db1b2460548418caa2102657c2cb1e91326628687e695f30fa418882c91671003667b800d15f1325606680c9012a00d254cc53302da0dfa0dcc535048a0dfc0b68538817f3c7c3194037953212340f58651017e2b0c7828037083e06e48dc4c89893e1b3433e4b3396661d0a641c9890016266a1c9c395072531e6686800b1489319e4f98e1f1409316e2858e3c80ef0e2c1c2816700ed30261ef838512d513c624884f100ea3022497ca210a1624ba4b5cd0b12d642a262aca090f36286a624cc611409258e4b18a8a986f295452f869514b130be520846b14d5307628391be982327e41f48a2298131b947b44bf58afa28ba5f4c9f30f3628125ebca510f3628825cbc299172d2f262d985d2978f079c72e4bc19ce643246f94bbf9b4e3a741c34bb7989242a43c14b9f88fa11fc5514b9199aa0c2418385b50b622d425c7c81f10ae364c17682cf16ff1e941d28bb296ef364c16686a316e317bc42b4b5799b61f3a59cc3a71acd0aae13684bc82ef10bc21882ab02ed2c7e5ab8a99080a2ba258bc28300b900160058004948b14342858a44845707a415b822a961f05ac2124adb989e07ac1d94acf89ea14042ed4aa58e7237ea4c7c2dd06e124fe1628293052e0e122dec50d14c116b60648f8b0c6915b63a3836103d914a61d383e91b8e) (q (ReplayFast.packedGroup 6 0x194c3a3835f1c2d027e46688fd12fa25045058f6f013d31060b580da941f06640df413d8e6a327c09e8653142d04f64ec8579193e23f44be89411882283474687311cc2287450d857d141e16a45a78f01016e3a2c5048e9913e225ac188813d04bd3a6664f80d501ae025450b4e8b8b5243542eb4c9f8e66385c00b8e8b143a283c2868a131422327c74c8e1a9dbb1cd44ec4e999412284c2ef88fd12fa25043988a1b0e6a45ac4ec4e1b9c3627c41a68b9113e13a2e505853f1d1a283264fca0f0a1a28442ef835f143a327c505863b0a7e283450b8f0b0e6a3aa457d887d0fce2e44757413382662aa273ac1a70e4a364a722c189068a113a68cd043143121de4c3887702573464095498794360f9c005893290ef21dc4c38e751439261e3988e45143121de7458987143a327c2c58fcf0eee21a41e584b109ce430443b49878cd2375c4c34e8b8d52285a73aca171cdf370436e86a9158e3ffc7a9841a9c8b1d548214e4383d60c3271ec4ed050a1f2a6bcc80519aa079c6bc4cef9806061c2808cef089a0a940064da38a9e268a6d0c6d71b412af66a58e5b1579310e1f68c429b430fac3c14d4993e234d477a87910f1a10643748876963f035429e46518ca22c7c6264d19801640ba62ac2cf01420ba2392c7250e521cb42c849879b42463a3a6ca0918aa28740058a0f0e62286c3a68e8d141a144c39a873306e2437c50885431346261c4df8b390bbe17845098ff31429342658c8655166e34343604c55884e31543988f0e9977054c0ac8cc08eb320846c041038206026a1ccc759073105de1988176831714cc0c5428f86220a3a487c751121d322639f8032990f1d5474c4c71864e390a0e1c5e71911045608781c282131bb4344406b821201aa081c10300d5043e087806a81ab035403540ad815a01aa057c0af00d502d608a806a810f021c0354013802602d208cc01302310046008811881b7004406d40dd802203725bfc9ab04b626da4f4cbf51445250e06489b2858f0b1c5454937923a25844c88a83150a03244f489b314023a2c8da8a2a920f1434511486b8b8e1ace8cd800c8d633a5c3c687910de63caa357ce9b0832368a331c663082a104c6d146638f221e3c37a8ef48a63166c4fb83e91441147649b8e6700d5139e82f84e682bb057439986a72009042e085806a87cf429c4a18a1a82bb1ac482f86af0b5215cc09885d6813344047b98af481070fec6e9886f07761834224844b190a020c133805d16b2399c04c806b049e0574359913f02990a56182829516fd088639487250eca14742fe40c98e62032451e853f149a0d4c39a89e91d1a0f9a064ca3d019214fc52640c99d1a03220c5c0cf069a04e603f89070e6a04e2064ca3d0a62032429f8bd7149903262988a0103120d7c31b80c90316296c541857d0c46143451e8a710e6a27a439982c914ce198c2ef846b0fce215c43e886110562bec29582e3013a36547a78221016e39bc227453186e20f9e5158a850192062c52d8a830afa1434538899112c224746e388cd105a21ac0448a01069a0f9c1ef8307199602dc526859b0a610f9e48e8991150625845158a850192062c52d850d14e215f46e388cd105a022450088c716263f6431183e70f0a35245264c618902144c2f388ab1e19188e541874d1e32002c52d42b18c7a074c400882b1116235c1038deb03a2188c1584beb81f62af25ebc35f1723033c5c84229863208a2147c28f1b312e8618c82c917412f0673a84110f221e3c2dc85b71d112e860d6891a819303241b74b39859206b43f391c8925f0b240d68d0884530e9c1648bea81933a3439a8533140227a4164892f06be1ccc5338229139e01fc18981ad03123654078809d016e032417480b5103a04fc5578e6f08952ace6718856925f14cc50089e905922a144c88961123a28ac74583110e66299c3988a831e323f6412f83a71a1e20844648c6d12e246da48dc25f074e321a299c34d19aa2a6c48d89370a65246e54d848f19aa05bc8d2484f9eda1014319824506063d5a299cf8b0a66107a360c16f115d18c65fd8630896712cc4d089d7064e27ca063c0c7002e197632b89868453195c1a940c792363c2c00b80c71236195c1148015156602542df8039801600e43604229802e16a45a7865d1e02213a063c735002e195c00580390e62401c01e80c7069607ac1148ba1197609bc0e240c7818e276c4f789d9133e34644ef8c5b13ad031e4b58edd18e22f5c757892f018e2ce40538e3d18c22f0259cc93112de23bc4d889a7135a26a412f8b390bc21a54235850b0acd38f61d380a71b0239145e088211496155c506492f93e646144974bd798aa2f5c3cd839d134a2b244f94c71936e229c50d907914a228bc71e8a049237407c638873120161cd40058039150627a44d980a71456246c50b501f86ba005c80bc6570e8d31c600b865700161cc46388fd8925f24bc5045015891a18b2803d00700161cc47f050078e6225b25b3c79116a62d9c20a800c92db25b48038a7c83f30a840fc50118b661e32807c2c90a530c942944e17934615345054ae382c2385a2e2c5c515c5401e3ab8a5ea00704141c6403b9356295c51a89e113f200ec4e344b3896646144ed4f3b893e3cea7fcc59916f93f9e1f78eac9fcb15344ce4fc39f8628e27eec59310d13f2e1f08eac9f87) (ReplayFast.packedGroup 6 0x1cc45358735001629543318e8d16ce3434523857d0a8626b474785c10ca62cdc3608b188b832724546809f0e6229ac80c89e3144a27ec1888495122225544c5800b14aa298c2e088671fb63fe40cb4663a00e1d6c331887696cf002c52a85131d1a291a564c3151c4529be1c88ac8933f28d44fa875b1f19258e8f48f20929f44d44cf831f13ad21ae76c879290cf074c7e54763985a3d623a5cf411eb107be5b381ef1de91d0651b89c3143e04cc4ee418b85521c72097cf8b0eba04bc2a586fc82730fb48b6412f8eba1d8c61b818b025e1cd4286875d18923d5c09c90ff074e3c3c803827d1fb61f32271ce2b0ed10d662e2886a825f0d6413e812f08d604e487f83a70e9609f4097863b0eba062c6248fdb129e138c0d68e8f0e81062e29f8f19129e3a1c747818a8ec709f400b41398ec61d7479586fd02721a5413e8017186e15f44a788671f151d2e13e874a91771414818477b8c7a0b240d682e5104620744478aaf00a21dec566486794de18ec235835f0a1a3a3c03f8d95013a14ac43388830e6a3ee23e6c2c9167a39c213ec94f0eba3cac37e865311761b8c4b1827d0f3643fc1a987639e1e15347c5427d8eba253c79586fd0ca6351c87f827d06a63c3a13ec75d04fa312479586fd1a8e43fc39a8f5705923d9446c88210ec6031c3e68741027206b45ea4d479eca1d7479586fd0ec6031c3a0894f11761b8c4b1827d18923d3c6a38f569ecb1d8c3ae827d1892253c45d86e312c61b2479586fd155600a404f47638eba09f4624894f11761b8c4b18bfb028a1b2479586fd200e1d8c61b8f6521fe1cd47ab8f731e1e3f5446688d90f021e0c2cf83f51c923f3a7eac82110ca1d7479586fd0e6a3d5c13e8c49062a0b2409c80a70afa14345ea8fb78bf614aa7b9c75d1e561bf44a78653186e3d941a990fe9ecb1d7413e8c49129e22ec37189630d923cac37e900707d21e0c46b88c91e9e04f47ab4f4f8eba3cac7b948bb8eba3cac37e894f0ca61a4c38c82a91f1622ec743c54d1e1d22ee3ae8f2b0dfa253c39a8f5704fa312474389630ca60d4c87f91110c5e1e6c1d381c911753a1e4a7875d1e561bf432986930e320a645b54d71985a2dae77a878c931f16d4751470d83021c342838e528a7316e47b2427d8eba3e2c13e8f191e9e14e44a786530cc114e613e8f190eba3e2c29c8f4e8ec71a7c34d8a648a7314e413e898f129e194c3b18ed91fbe00323b1c94f0ca6263c316894f0ca614e413e848b09e114e64c78fb684fb09f429c8f8b129e1d748178be7061a407c067865320723c3a13ec539091e09f4006816f1d0d09f629c8f6d07be263c3ae827d03e6105c20689631faa18bc4a7875d0caa1d8c32986fc8ec71d743e6874121fe1e6c4c78f8b1ae222e445b88c11c9a232458987bb16d62d1c3b184c922da3f3a81dc5b10b6a003229cc98f17a63e2c4a7875d0a72033c06a8f0f202a194c81cc5510df9263e4a78bfb131e3c64817c0d71655263e4a7898f0a5a2fec02c8fdf80fe40e4065834d02fe03c24c7c75d131d3ede6ed894e9d9f1c6464687008e97298c34a8a6e8273253c09c8653205d04e688c812f8e7e253c09c8e8f025d0d6639a8f5682730d347c581391d9d04be3a0875d0f9a1bf45318a65129e31243a581d306be0d647ab84951fbe258c0058fb7025e0f7c7ae4fdf944a1d74624898b12222554888828e8273253c0678e8f02712f7e336855e8e971d7437e80171f6e298c7ed87410f9a299462481d30e96258c39a8747092a18dc423812f11160f7c5ef90708e97298c3ae8c490dfa005c7db8fdb0e8229943a58fdf165201444458735092a215a4c7c98f0df92d365fd8b4d204d40be817835320733c3c2a18f18a05f253c349902b205e123c8138537019a44627b2c40b1ec940be349894f0a6a40ae2d885b5204f2fec00682bb0e31407e246848f01ae025406a4b7185a62dc2802c3492009091629c8535019a091264ac48d091e3252802c0cf16593f3e7dd8a650d4224627ddc69d0d2a471a4c7c5451f151f363e6898f0dfa3cae2a58f8a9e33292c34a8a46931f263c3e68f2b1e321d047ab831318923e2c03f89831d9f449434a8ece9f1728ec34a8a368f9b3c6479589d30f9a27b41898c4900fe29044c191408f9b274c3e68c4906423dce39a86fc9edf100c202800c9e9f151437e47cd80fe3cac78c8983131e29043e686fc9e333d3c4e98f19145d3d3e3a08f4f144a0ccc1928f2e9e9f1d0434a8a291e330ccc1928f189e573d3c7878f2b0e813d5e8dd89e29e9f274c4db8f2b86560cdc78cc3710df93c3e4d8869513593c361e2844b0892061c780c2c100b91e4e77a87929dbb16c47804e638dc6398a754cea902ca0042754d0d302ca04625b5d0db1dfe3eea010cb6b0daa00821d9c3b30609346604f8d189d330c5c1648dea9d171b545864e1b8dba1e3c3c6868909f23a0270bc6db1a93362c37f8d10993f195470e49a38b420fb43c249878f1e25063c685b71d011d360c48b428c9f0d145c8422986922e4209ec3a704b5027e50b87331dba250464f8653013e268c70d874d142228243988987143604f41148e8f137d027e508894114121cc450d8c9f0ca604f439a89d90e8e193c4f88d4906962874754809f1b8d193e64f894114121cd44ec80a70e62261c50d8653027a1d343274941993e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2c187835d06be0b9c64180a71a35178e2908017130a207c1ce82cb1a3a28ac3298747061e0b9c48580a7138219744d24521930a23243a7839d0eba148448389e914461db45f886b318ca2614480894507351486290881f073a0b2c65385e3061e0d7464187331319320e1ce82cb05ce242c66e45e38a42320c1ce82cb0e66263469b88c90e9e0e74286891d12c215f42f1498d931a299a653c3530ca60322641c81f1906329c1a94c83873a0b2c4d5889d1ada27e402c89c68a4314844c28d6918cb0e741658733144a263640f898d13f628dc78589c900fe35b44d689832249263673889ad06be3a3c03f89c91b2a0c4c632452191921d3c1ce875d0a4224544ac8a571f7e3f042f1c76d07371a5434f86a1098e20dc40f874f073a0b2c2848d930bc617dc65b823907363b92290c9850e9e0e7416585df10ae241c2868a5b0a423c2c7da4521903e21fc0d6863d0a420baa4c2c83711921e6c57383e50d260be41178985131a17c40978427103e23241ce82cb1b02096c64187a9002d320e40f88c9073a1d746918e8f16fd26364648dc7106e0f9474a812315ce1324165879b1a9e131c40f898d160a1f1c44f86a30cd21ccc097498d930a109c40f839d059626347479194931b0c9468f49858596207c1ce8d81128524b61b7899a91d3375c6ad8e9716d5131e2638651932617a62a58980898f19444c4850d0e9e018c030805f008a010402182cb098e335c42b85df1259131e46484c706de266c4c88dc712fe207c1ce82cb0ca60d4c4b78d6d0bd1194646484c7103e154c00b8c831b8e25fc4c886510ca6029c1a9896e898f207c2be8989098e264c00b8651013a029c4b788e9125b1ccc4c548e9903e19744b9890b11e60c3c4bf807f1b29194600b806300c2017c022804100860e7416582e705d619444b78733238e06b432e89728ca3005c19585e9913a25cc02c8978898f15f44c4881f073a0b2c2a7896f098e142c28f898505ce301418b8978898f131c165839d0afa153c4b78989103e17a405082e7062e25e460291568bd31d3c16588571192320c3cc8e6d00c2017c02088370bd21f8c40681011a723c1a2f4c74f0596215c4b9892d11d2010c40f839d0fea1f0460f8bb5062e25fc4bc85e90f5617ac6c986508bd3178c2f48651931619444c647c18bee1f02263c8c90afa320c3cc8e6d0e7e018402f8041106e207c3a7839d05960cb401982e705f23a54050851f0202215c3f2880f1a71131626384c50ed9351e2c18b329a6b0aec0c49179089e013c7ba4d0380b6015c2cb4bff97fe1d9267ec3491bc1339e1cb8b329893153c4dc4c3f80161ccc5984c19940e0c844ea4bc18c9a0012491c92323aa00341ff815519cd2e4e32a800496fb17945b3c2d70fcd2d3e067830d03e640bc0064b19a1e2437418348f79ede23da564c0151591293613a813f00b907b63c081ed0f0507460e886d707d6389a4afc69f12be11b22decf1b00520f9a298c57d0b361a120f6c5311821040e0698102822f2a143988a8b1486275408b86530e6629b45c98371035a40a42de8afb110e2c6c0f6853306a6281c73b8a308b7b06e45c38e6114da17840f68a7f192a1b6c6c58ad7169e14dc25d8fa91c21045e814873513de005c2de87311e3629dc4ea873314da045c0f681ad0bbe350c43e8a4d15c70d345c84a4d949a281a56ac1811ca52b26345868f09f612ea546c385081e10340064a4d85921f9a4fbc0af0135258e3c78ec70f19056e0648502817b02f40ad495f953e30524a0ca2712b2263448a89fd22062e8244ec39d1ce11ea636d868a83d317c439f8c3f0c7207a453b47918f222d8c2b9857509f200323c8c11315a91e2e1d68d731b3d1d8e2d8800c8df3101c1a281891c8a112c1388ec48deb268c3e58ded0f511ace3ae836f1fb1198e13d8d170e3516e62f88f2e882b3bd435944018b061f0a1b7c7330e6a10041b786e30df21bdc3a58ef5083200321b7c40100160dc4749836f1dea1e2c37a86eb053e401c7ed812f0b8210544668662882b401c3bc8e8d18f21fa4165809f0b7244221b7c7791d1a31e47498791082a0dba20cc07315c5105620082a50dd22df43b1800d200e3f6c0978161083210542eb8eaf21be15e460c46639d7a1db22e0c38f073a0e1404f4413854a41fa200c73508261704331865906e23a34749878f0f1a3bd4204800b1266027c1ce877918f2100435885df10ae20ac44e853f13ee3e643e689431d1e26a244ec95f19fa219e74780c88d6328e429f8a488cc7104c3318eae88271e3c3c684131de9198e2dc8ff7013d19663c68d031de917060f7809f1fee17043c7878d1dea3b1c32c8653140117062e08ff30802002c398878f0f1a3b1c31b86530cae402c4e189cd15ee271a2e0c78f0b823a343c68ecb149917061b8878f0e621e3476386370ca6002c2008ff314b6401c2898943201624bc2f085471475100620085c10f223bd47028a6689ff060400644018b82002c52a86630e6a278c1ef84010812101c2058eaf1dea27ec00686b110ce2b3c27f86f716ce062429a8fdb135a2b245234867928217023b1c4091da117062e08763082e3bd43c685c10ec6105c20c800d0dd2299a3b1c5c10f223bd469a8a668b7310445e0891f0f1e2d141a685b91dea16dc14f89628b83299c2e087631ae21ba444e45c194ce) (ReplayFast.packedGroup 6 0xe7411687991cda1da434985790e2e13fe28085d2845b07140d08521103e0e7416589b5014e35b417389d1061e0b0c01e822c838b0134290881f0e9e0e741658c1f05d6027427f878d114221ac026852105961d3c1ce881f183e0bac04e84ff0f1a22846fb81c513a20c4c5018d8920ed071602685210f1a37dc0c481c505960e7440f8c1f05d6027427f830f0586196c5a18833073600345a882a5044a183c38c46c18036161428f86c10f850e6e0c4839b16850ce636d8cf6838b013429082cb0e9e0e7440f8c1f05d6027427f878d114237dc187887f05ba0db419c8a0306260c544e889b5058606242278fd1038a0e6e0b58f50838b26d40c482c3089e45e404e800d16a20a941cd81c51ea10e6e51f8a69154e2bec30186371f25071653485e10bbe29ec53988410caa409c0378c9504f203740e2433985961d3c290804d073a207c60f82eb013a13fc3c688a114d22a244b28df700360c3c464887f0672274419589b5031236245c680ed019600342828943160618dc2bc8e2d0eda29ec3498d5b1a56417c1cd49438a42013440f82cb073a0bac04e878d1bee1d3c60f84ff114229a419c89d1065626d46c48a8912ca006c18788c90a0a20cc1608b030af2417c3b6839b94ba29141cd483383121c7c8bc4339809a1484165874f073a207c60f82eb013a13fc3c688a1067221aa379c2c31ede113c0c0800d007a470a19cc521009a1e346fb84ff058607f417882cb0e9e0e7440f8c1f05d602744508965084e006c187883710fe037c379818922f20ce41ef8f6f10663a5438f808b0c6e36ec57d8a3e914337dc18782dd065a0cbc3cc8259208a26e41618d890de606248bc8f6f0e3e2e4c32d865514c229b46528a768e3f1414646871f191e013c6ef486b814e26d23e0c8c91cda148441b874f0596215c019867305f11e3640f82cb073a0bac464874f0a4a1da23c5c2dd065a096418b89f30e9a42fa379c2c31c8916de6ad868a89ff0e7440f8c1f0a422a0419789b3062e28045da8a2b05960bac04e8cde832323243a7839d0ed2160c73684c9098e20dc165894f09fd013629088c9073a1d74005804d032241b42db465999920be22dbc25b14b513fe2b6885686f31bb44c3419186f206444c38dd70de600320c8c04d032229e21bcc04d03223a5c53c4191873a23243a781910eda01340058ebc832301341ce891d12c2002c52d82cb098e1d3c34d878d1861013600584c7103e23243a7839d059613fc73687690d2613240c88beb0cd21a7409783790b6e2c141738c7310ea013445086590f16096c4a8478b8e9e0b2c28f80a10d8335bc42b46598d3a13243a7851f16ed16de16e830f065a0964161865b11761c64375800d0816311a1bcc8c909fe1d3c1ce8769001614847124191919213fc3a7839d0ed2002c2908e250cb216dc464874f073a13fc3b48e6d0992131c41b881f05960ca45da8857160a0b9c639878b12e206443e18df50cd2211c2f68673025e0dcc1bc83df07c2022c3d58959127a1b8c326886a8cb316dc464874f073a13fc3b48e6d09921a4c00584c7106e0b2c48089451446215c32c878d14521a2c11786c11dc20dca360c2cb0e9e20dc46484ff1cda16dc32c88571dea1b043c7478d8e9e17bc34e89428d831a4c1ef82f91ffe19cc51446598dba1b8c5148847144d16de464874f073a13fc3b48579001620dc16585b71446144c2ac8a2106ea16cc59183df1792175c6f9850502be3c4a2dbc8c90e9e0e7427f87690016148440f82cb1c4a0ca48c644ff80161484464874f073a1964349876d0af216dc27f8cd30a261b046418cdc8d8340443828bc889ff13fc7028ef489ff23241ce874f0cb21a4c3b685790f1a1e5437484ff1bbd16de3a782cb0cb21f0442b879f06da1484464839d0d261db45a285b7130e1b025a9c5df148d1b0651385e70bbe31943538a248b6f19643e0879f103e2d4c2db8ef5166e383436084090c9a270472a8a2496a70db4165865911920e743a786930eda2d143c647c186da0b2c29088c9073a1d3c349876d168a002c80887c11ea62d4a3e0ca730f8229ec42b86a70bbe29a25a9cbe10b6e2d4a5f0c521001a38344e889630ef2148440f864d14d2242c6ba91271acd2d162bc800b0dba1b8c37486eb0e0a3bd400685d902f61b0c7ce4659801614841658be10cb21b8c68687c10dd22c8c2098b449a1b196437486eb001a1b8c5f0800b0a420b2c3cf8d0d0826102c513884716463372686c6590dd63d6266eccd30a2628823e0c7c114b92a8e4b289211545334e52e879f1445329e38b87190c5e18b428282991cbe07d2641c79f149d19665f085210e9e0b2c1b690110cb2261c0058ca70f3e288c5108513108e215c51385e1166e320c5124ca7801629745278513108e215c53985e1166e29a4641c78d1a1a05bc5a88efe97c314841ce82cb17d6319436e874f106e1a2c1178be106e5319653d879f145114e629c8b4c97d71484474902314f5263632d8e1c930b14844908965098e20dc17c8e95046603e45f547c1949e1f045394943906e334c3398942929f156466d818f1e0d250e65b83788f83144c423456d84c63d9c3e045218a420dbc08bc117150a197c2b646b385ba253c4de83151339178e36d8d490d1514862f18521002e207c1ce82cb0d661d1c3298657128635b44e746b3873a)) (q (ReplayFast.packedGroup 6 0x26620c8c6db12ea063c4cb812300c6018402f80450082010c19c91c7035207140c88078838b0e3c03e807b10021edc263884d12fa314456083df077225fc192842c8353010c022805f00c2018c02081230672471c36d8975031e265c0d481c900f22004263897d07162bc43458c7f021a11ca03cc1ad00fa01e41048649130106a60918d8a834707f447181a9038e09dc0d141a983fa238c19c899083471ea44c8418f9322048c0fe818e832307246c5418f8db61aa434586890e321c5c37f829309de132c162800d10d201743bb813715a2385a091c6510ca6264207bc6351ed60c22049c1810ba23e9a037c35122f1019608b8b30809b07a45424005809a00142908b30800b013429088c90e9e00146fb806503fa3924037406580ca23243a7839d0a4201340028df70ed2207c16e8ca30a3e1df2037c8c90a4201340028df71cda1d3c1ce876909920714131801d098e20dc16587af0ada1f9442b806f07e60f944a28191045a0004579406f91921d3c1ce8769038a20dc17c8e95031e156411640659192148402680051bee39b43a7839d0ed213240e28263003a131c41b82cb12ca28b41f282f91d2a063c09187c71766227c55982630bee19cc3514005838a00740d08521098e20dc46488630e9e0e743ae82dd06da00140328a810312068c4e882c306b62d0c8bc83df1f7a0be474a818f04aa06a40378a690366196c3f887f701ee1f1c26281df0126161429541df83122d0c161835b0cb608944198b5102de05143ef91790eba0e6c080813f0aa6165c2eb40f792ca046c07b86c30f4a1844229847080df20dc2908a81031227445a183df1d2a0d6c1619179038a0684464874f073a1d7416e836d0be2077c037811b024603e41ed876d14ba09e437e878d1066089438c8f6f08261b6c7a88e651fa5077e41b83df05f208bc74a8521038a068454082c30e9e0b2c04980fd10ae29742f08ba50f1a29ec21e868b044a2d4413c84e680df071441b8521150206244e88b4307be0be412a818f1d2a01344b284c711921d3c1ce82cb06da01bc0ef814502de080436c876c84031a7c3e041df831227445a182a106b60b0c5a8842510660c0c10c80f08353071441b8521150206244e88b4307be0be412a818f1d2a01340d0836d013a047c04581a914d201bc1508f5106062c3a037c52113a20d6c0e281a115020b0c4b284c7119221fc3a7839d059608940378a3f0c6e1e345398a5d0f4603ec0ef84690f821db20d4c09d03122d0c1ad82c30cb60e6c4198b510449068e0fe839d098e14840e2800500ca06b440f82cb04020c3c173809d106e0d145018c4b023e0fbc17c807f147e08bc0458a8114d206243a780eb034629ec353853f149e03342db41a3834606a44b288c904721b043b6423992ca1a6c3398bbd10ad0806290800500ca062440f839d05960804501831305ce02740fe807f01e50806002852100ca07f483b807f130501960028427106e207c464874f073a0b2c16e87990ed20804032812318e6147c1ba825907be0b0c722878a845b07144648e6d04c61d3c1ce87690992131c00e87c710221f0c3fa87af0fca20dc16581b3178608e4049810100ce054432c4065838a007446487991cda1d3c1ce87690992098c26387af0fca2ecc1008005106e0b2c16e81890a3e15b42ab885704b22d0c1ef82f91d2a063c049855902020194671420191921e64736874f073a1da42648005038a0074263881f05960b744b082010322296c72485570ada0b8c42b90b7180a3fba002c521000a41bc54040058a42183c4da822d0a42183c4da8401000a27443798a03062a2102379c3430de521063078521136a207c1ce82cb17551f0600e87af0f8615b43f287ab10ae1454080460f8802001440f88c90e9e0e743cc87690a3e183c3becc730aad183e16e830f217e1bcc12c45578e9e0b2c26381c5003a23241ce87691cda13242b68857103e463228fc1c511921e6473682630e9e0e743b484c9003a131c40f82cb1caa0cb41738c731bea147c3e04401838a0074263881f11921d3c1ce82cb0c6e183c3cc8e6d0ed2132413184011caa32241968c7315fa37d43da855688031e64290854f126226740c88b93135506460e288c91cda098c3a7839d0ed2132400e84c703221002307c637038a007429084c7106e232443f874f073a0b2c4b289b50f1a297411689d10cb619545348a3f14e606bc0d38cd10bbe215c2348cdb196e20343e182390b062f12116c81f1f9100160e2852111921d3c1ce84e1045a183c002876d0efa29743c6cbc11726444c534477d8a4225940e2801d098e20dc3a7839d0596160c2c081df06ea3c1c12a8cb883bf16042c1852112ca0714263874f0596156407e877d13a2196c32a8a6914e606bc0ef477d92ca00740d68d3114d219346688a72800b1414116860f108214844da896509c201cc40f839d05961d7c0028a5d0efa03e43c6869f14d2196c6b689d08efb071400e84c710aa20dc3a7839d05960dd4783877d07e60fc40c78b570ac11e360e282630d2614844b2801d098e1e32420c52112ca138403981c5003a131c464874f073a39b43b486930992098c0028a5d0b061e3665c898514f637d46ad81ad0e3a0b0c4e8460f8a4223243cc8e6d000a23243cc839d0eba153c5bf40058d262f040028c8b025d08b628288c90e9e) (q (ReplayFast.packedGroup 6 0x104015916a811300ac02080888adb00ac020870283c300ac0f043b180820ec22abc04100561f52299c04100562ea2294c02b008232da12fc0410056097a28fc02b1b7513be01580411bd904a6020802b025113b60208f2c89cf00ac6fe40198056010400c44dd808236b2266c02b19c51326020802b19b1131e020802b1971131601580411955000e0158002897f00ac3d344b3808200ac66144af80560104663449580561eaa248c02b0f4911c60158041154110f601580410f9d10d6020802b0f95105601580410f61100601580410f8901a6015804100d10f6e02087c687b301043e143cb80822aea1cdc04117650d5e0158041174d0ce60208ad8865b0d7c0774303808200ac4ee8a41120a270c50f900f13e90b8e020802b13c627ec24a8911144a27242948a6a85b727944e5894114e909f601582da84ef09f45ff82738de245ba12bce2d14d6229c617860083d307a45344255951e339a11cc71d1eea0b120f4ca730bbe07a4539420d8e220a9a105c30918820c12100c6dd1d361abc3c941e9943228b44e89183140507968618a1883bf42e453b417d82fa0334076408f87fa0e22018c5c500610236020802b106e0b44555894b07de32f46e68deb09da32ac034808f011a204442b8c4b06f6095c694404387fa31a2018c795001900ae0158200805f1dac021402d9e521be2015c949005614fc4a6402b929200ac2a68930805700c44ac89490e662554017802b005a14cc39a893d12720b2432e8935062619240d687fe806300c411c81e8806308040f28201005e00ac018888b112221fc403823912aa0954139893503be0834105832b128a0d4c498427384aa00c44488831040209cc3a3865f12c109ce187834b1b9d09561b8820084731ccc100c20112c908b61da887884130d245c442018a9625220f6cac104960f620f4c9550c7625220f2c5df1a89077e4b089550bbe18dc32f8949176224d20e3c2d31de1071643b89330eb6297a0dfc24b0486043c08284af00b906460388073151a059a030c19100c2063a0c8c6a903221ddc2c586a90db61a240c88777099e1cc464f868b147e3c2431a854d033a0a6c4da81f516f6454425a84ef1ee234ac7758d1083231b6c3548689193e01fc398868b147e1ce41dd886907960f3468884af0956132c38e8635057610fc221854d0922093400689b51cca0334074418f8eba3cca030c731147e1aa40c787770b161cc43548a3f031e386c3bb873913d6339478b850d03220b241658a0314323dec7e683fb026e31640308ea911d9064651f8a730c7611ac2ef87e710fa363c30081ad0b2616546d489d0831f1cc42358a730bbe1ce44f583bb10d228640c782cb19ca14343ad81a303220b0c3f389d110fa2f720d1c50710d10646020873107762864434818f19ca1d6c28686a90e7227ac16584bf071e29cc31d846b0bbe19a4490896503221c7454486c90a121f9c397888b10fa20f4745861d0c3e180423e818d035e32dc6db8d4d06e906463548e1a831f163c59d405980b202161ae901680b31cc41b780590e6a195c0428ce9126d0216398836f0b7a016439a83710e66045c32b818f0966021449b8d8b0392064401488d3148a477c6f182c909661e6c1d38e6b1056232440f885718da25c41394191813e25ac6158191145e28144db8a6f14a106460208521105639e46e789f311f2419c4d04085891a123c0c8805906de02120c8c97b001a195c6c581e501a62caa0c7c05906de3a3c042c7310e6a24da03dc1ed00522eda021c5c71f5901062f4899300f601044b985e9132606441ab8975069625e4164836112de0c3c042897f031e0e9c0218759109506462f48993008225cc3a3865f1321021602089730bd202144c9418f8bd2264c03d85e9132601044b9819112fe0216785899081071e143c3872718ed01e66b88c2d0dd21052035c06b00b9018e1828cfd061901861a1808307762e2a02fc57909ba3c7a022c65b16c10106328804100f5010e1d384348083017c030804300c601040228079010a25fc3998371238e005c4c4850d0afa260402f80610086018c020804500f2335c2ef863d035a07f4235854d15f601fc4b7888506be1ee4295809d1b2902161b8819100be018402180630082011403c8cd703fa0b7419283a7086a212c4018733238e18f404241238f7e06fa03cc65100f201ee398899680f301ec4ba804300c60114030804100be01e448c8123200e063c4bf81a3132106a637189628347194c1a9896f0a9a26020c7c3a7064a063c0c8c79b1259063e48184348247018c030805f008a01043998fba80f301e403dc7350ca101e64c881a3024607f436d8191038a01e44c586a70c223bfc674827b0d122a740ce84cd1f8e3c2438d866312460b041264079838a06444ba86db031e265c09181fd1b1609ec0e4819d03ea01e40d4897f074e01ea0d4c18f132e048c6c581c900f22004263897d0f6e22fc73183fb1ef6266c0d4899300520d1c5ac807d990a3aa203dc7b7109a01f403d8325086a10b43cd83df0f1e266a0e2c191034625d4091806300c2017c02280410086071c0e291c6838f1b6c3538611153a3f1c38b41c584d6048c6c58d1106fa071459b899a838b048c0c78997071e362c0e480790f6e22fc40088c90db606a44c980291312096c3cd897f15ae3cfa0d4c32d0f32) (ReplayFast.packedGroup 6 0x2bec23282eb0bcb1a8434f85e50d551fde2f188cd10420dc4014809f073a0b2c6b687f18a9a270a2f1c029013e005c1b8873306de045c7368d150d2604bc32985e28fdf1ccc88c407d808615f41b7811717e2371c12d809f071e01f48b147d588d619244a944c9919a04f2028ce4922323e5c16487e90fce1f4c39788d910fa223c4188deb065a2ca47e18b0b09920142103c6db040d031e06380168f6f06b474e473185920fa48b841f7868e0fec03e8307060a0ee47549101004607da392c34707f601f41838305076e0ee4754838d05362fb232ec01f003614aa1accc2d06b1100624783419f4214f213ec52904f908ae115800c8627277405389a6820304043f084708563177c1d383ad13e627041648313035a215c158432d9fca270a01dc7310075095e24a880c821f043c1c3403b8076478c1a687d500fe3a440678ccb1536335418490091d85081e70b8ce91d761a4201dd1e30076081c32e89d2840f00ec8f18e93140a1ccc6178a410b7a29ac0fe864900fe0d0416481ad065a100451782571506194c6c581c9040d095e5358a7d114e2e5412b42078e6629ac0d6831305923a4c54585bd1b9220ac417887f10ae1edc67588a7040e1a4c1548802880300ec8f1835f1a6e2a0a196c73314d606b418982c91d262a2c394850d0e4a180452f882b110e00a458d809f05d223cc65e809d145e02dc1964129880205e201dca050e6630bc74985bd14d62a2c53a8017007614343ea89d30682074c2ef83131fce04a23ead1e31d1e2a0a063c059018d1f3e25b800c8ef713bc1cd440188021fba39fc29b15c91c4640584708d5f04d475446ab814202a43b54591886a1e32242c40b09090f6e50f879d148504c6075813101350c961ed881885cb18e452341338a9628d2021c36f00771ff401d809f022e1f544e3873314aa1cfc4868ce514be010c5118f810e6a27840d682cb064a1a8a021c37114b61fc401d809f0e7e339452f839d05961f544e3873314aa06b421387f7022e177c17289f9146a348457d832b10fa26ac3f38bd7148900ee3fb81170faa271c3998a550f9e297c3ff873513c2010c01d8a230d5e1e6c52d87fd02661a4c2c8840f081a356c006850522ee08e22c8c03b14461fdc3e78a5f0e66295408b879b0e6a27843ea89c714b61ff409986930d5e010c47f87ff0b22200c355805d0486369c5608ac91d521b8447646ab8f9e297c08b803b14461e6c3ff87d5138e1ccc52a87f70e6a278452d87fd02661a4c02186af0b22200c51a81352202008c0fb8305069a3e3a2c8c27123260f7409a80228077296c02183b91e7e109c1c7873513c21ffc3e78a5f0fee045c3ea89c70e6629542c8803b087e1aac56b8c250ca6295c17282bb03ee3ce44fc42e58bbe06b4164831305ca232c3bd881f0d420ac2355c70b0e8d00ee35585070ffa1f544e3873314aa27840d6871d1006356c0c08bf3089e0d7c01d45919e7e1aac1ff83fd086e356c40840438e6a27843e78a5f022e1f544e3873314aa296c40389f90d5e010c349859107be20a43f84591822e1f3c52f873513c2201c3578a5b0ffe010c63f8187179e1f54710844d05521c442c88d8b14ad010e08b87cf14be1cd44f088070d5e1ffc42080431001210608b87cf14be1cd44f088070d5e296c3ff8d5b0db60ffc0c08a57089a0aa42c848018e6a296c08b87cf14be278440386af10220aa42c887f18fe2295a2c8c73513c21f544e3880713f20c4c16487fd0e6629540d687f70bbe074c10385911001204638e85050a0e2b54006480794b61ff43ea89c70e66295439a89e10ffe1f3c52f87f7022e01f4511879b02661a4c403840f081a356c006850508de08e2403cc59070a0e1c1218249127e200c0fb830d02ca356c5a0800c9007194c36d871880fb0d1c5ac83fb00fa3dea3ffc3710f9e1ccc61b8a5914be045c3ea89c714aa1ff483e8883119e1ffc5738a228fff1ccc52a87cf14be1f544e38a5b0ffa41f443e8889022e1fc452b8c0f12ce27e40e483471e711ff63ea89c70e6629543248a348fef1cc478d46af94461ccc52a87d5138e24344fc8c110d5d1fc632983531f291f563ea89ab1d1e296a3f2cf1d0f051f562a68a348f9f1cfc67241db887a1ff40ed47cb8dd20e6a3e3cb8d00191f1635e87768f8708cc11886f083f701cc0388475002a07ea3e0ca330c8629223dfc4171a791ec608e84308f5f02dc65e47ab8c82270a3d4cb8717f63b6400647a79a7e2d8a3d2ca7b13ce0c5c4ff47a3825e1d9210ac0ed01d608541b24795816a15d23c9c1e50fcd1e3634e869b07351e1e65089d11aa2280a3bec49508790c465a98a4881130c4412f882d01111dae248839a8eb311ac57d85fd04c617da381c43507350b6e16d8a62838f3cfc224402b8056071a020c04115451be60208df48deb00ac0208df88de700ac02086f48de301040158f3a8dd301040158e3c856300ac15846d9805601045b946c1808200ac55e46af808200ac5d0428f8056010414746a3808200ac48d466380560104807439380820e4a22bc0410056115a1d1c04100560e8a32cc02b00822e3a32bc02b00822e7a0cbc02b0082065a1d2c04100560e92328c02b008236d2307c02b00822be20bbc02b008205da1ccc04100560e6208ec02b008204722fbc041218917a602088748b8b00ac02090e48b1f)))) (q (q (ReplayFast.packedGroup 6 0x208441b82e706e6413c14581530116047c080414787220b2c19488d911ae237441087b5106e1eec5da82e70e860dcc827843100aa10bc102812504fe051c40b42df8bd61252158cbfb1dfd0a6e201844c84db05b42ea4207849200320fcc63f17c907de3ab87e9096507d628688aa833f1d9c3b68df7001638920c2d0410df5058e282850718420f145b78161030e2d4458b415b866619040e9874315620bea0a0c4090816003421b804f206103461608e52819312742bd855e810b0d6c648407d8676141c2828f6f1e1901ee2a588c280a30b0c8bd40398f9e1a32014c3e9051d005e4d18d2d086900263ae836f022e16f4028879b00fa1ccc0978009143e289451485e108d601ec4e087350faa19244ed888511061ee44678029002e00e2014c00906de045c028879b0e6601ec39a89db144a01f45148a1f025e27043ea88850f72220c46788871636192423585e11fae1d742de86530e8e0c3c485809f005200e6021890713d2367429582df0ed9002601c830b007201f4399812f06de1d742de873502b6021402180091fb603246564009810a010c2be80390eba0dbc08b873302b601f409785bd0ca60dc41a986612266166c0048871119a2364699876d01ea0e3c1ce80d1013e0e1c1c583ff15d21cfc31740d18eba0dbc2de81170c5a02fc31986c9033a1e241ef85c0801329140049136810b056c01c80170ca60d4c89e403980fa021400b85a91dba14d42468038810b0dc4021857d0a1a01f4399812f06de1d742de80d1010a056c32983530cc2050488c8f9705921f9c43e8861103a0cb43db85e482831ccc03e91190bc226c42a68a3a81a30344785815a81a33f6c021873506de16f40ad80c981a23f0c06482c91f2e0b2c392809e819314343f3887d22322bbc196407d8e661cd403d836f022e01443cd875d0b7a056c03e80171652010c28680c906e2034450f8a251382289c29f85df035a288457d887d0fce0b245718be881a3005c03f835f1b2a062407881f902da03440cf876281930dc41b7811700f61d74028815b00fa3f0c3cd85bd2232005c021850d0bbe05044d38a1f13860cac0d680c9167a2f52064c017019105062ef801700861434235854d134a26740d68d4310fa1f9c064c2cb013e0b240fb8f9680fb01f469b40c784da37c203ec07d06be140c03e834700f61b6c3298d8b15ae18b439f80c71e122bc2063c6db0ca60d1c6c5873f0d1631fc0c386ad0052417c693820680fb01ec1b7811700a21e6c7eb8a1f00fa0d348af407d8ca61b6c3168ad71b160d8c37f805d030a1cfc3458af108e6117c82f8d2709e101ee1b7811700a21e6c03d836106ba458a03dcc5302b5014639a805080b3016c60e40518eba0dbc2de873306e2014402c807f00fa031c06880c90ca61d1c187834d00f6329c317862d02821a4c0e482a1053613c42e0845f0ece1a444668daf104220b48d383851812027c75782f5127501ee1b780c700a201f406486530e8e0d34399805900fe03441b8875d0b7a045c36486db00f604bc46b88c90a423bf404f802900850506317862d03ea005427840c98e66014402c807f00fa031c06883710eba0dbc2de8117002e010c2be80c9069a05fc15881631ab601d428282db18fe061407981410bb90b6e3458d170e39058e0bf85c9001a07e40c286e118fe3ffc0b1868a85632ca409787a30e82233444683d708d63fa20fcc0f30bae176c681814120a905fe0bf80cb01e103461a9818906be03c406881f9201205b422787151dcd07e61af81890f8e4742068c18906be03c46ca80730a0a474477385dd09f213f426c814108c239947b840c780fa016403f805106e21ccc3ae836f0b7a045c4c780c7002e010c06880cf01920d7c6ca819f0373003428285b11dcd067e0c480cf057645e422791ab027e07e414e819f002622ca068c0c7002e010c028898f00b201fc1b887330eba0dbc2de81170a6e16c48d28b21019315f42868b290eba0b6c18182e30bbe11ac15882e11ad5031e028898f00fa016403f83710eba194c5c38bfb06a61d1c0dc88af001a18bc1878c95172e3d2429b85cf0d2603ac04e8c631ce6027a03ec0c900a1016643380518e664464028805900fa03442a68a3d0e66031c021854d0afa0dc4785865f143e1d1c193834b0b85034639980c7008615f4286837101a2233443288210a9a14ac51e85fb1e1631c450f40d18e66031c0218371027a10ec78580d080fb01643998051018e010c2be850d06e234142958865119a04f44d28f0b136501663998051018e010c28683710eba0dbc2de81170626029c235807d1dfa23342b385e10bbe26c402c89ae80fb0c4c23583710142029c054801b0e66014406380430afa14343ae836f0b7a04bc350869f00b226cc1cd89af1e16147c31d89a505c21322028c3710e661d741b785bd022e1fbc2f180430a1a15f40048871119a39246cb8bf11dfa1e8c349869f0a0601f43598f9705920bb4477899d073606b43ef80a3014237a428f84991bca0142051c0a305d10bb605380a317aa06b43f840a3903a20943f387b90bea14aa004c88110ca208432e832d035a1794053832b0a5600241768c5501460eb432845e5835a19744d38d050c9233ac2958afb08ca17922f1c7ef06e200a404f82cb073a178c466888110421fdc47789a7133a341432481ad19d6) (ReplayFast.packedGroup 6 0x17da329d11d06c918c6728824a8c47100c5ce432d9ede0cb2305c33b20c908261048d7883871d5c0e145fb8dc63bfa1edc3db04a513ae27582028beb1dfc04f43f987f2094a2f5d0870401179682281168bc7408c1b2445b88b63f1a21cc1610871096612c83808bab2fec6ed456f8ade010a2b8c571008515de2bb80428b8727b41478329145d17060678349061116f63aa8784833f064c58040098012067a2bdc0091a7515a600487a48acf002445a456580121e1a2b1c0090f25079600481e48083002402045218012357228fc009197513f60048e7e89f3002470f44f180122ab2273c0091b1d13660048aa689a3002437e44c980124572259c0091f6112ae0048cf4893b0024893447380122eb2235c0090c1511a6004914a88cb0024836443b80122a5a214c0092019108e0048cc086cf00241b3441180123e7a12ec00904b90f9e0048e7a8793002478843bf801235d2019c00900650dae004836a870300244e8437d801224821b4c00914590d960048a7a863700241b2431180120da2185c00914050a76004873c851f00245434253801228fa125c009149d086e00489ea842b00244da4203801229ca100c00914d107b6004866683d3002433241c594262c44508419981ae2e120b9c541121105762af856302a63b7a063ce1320ad030e00481e88137031c316406b8c7a24ba005c6dd0f1e01e436e88e90402412c005800900d61b7480890f514e5002e0058c1302de3bd45a8829d1d0610a422f84d080d70f7c47486dd040201ac04d8e9f1cde030a071c79f19cd030e80886690012002c021913d01be003c3bc80e3029a057449081e5149e28fc5168a19150e29a4289863b072e177c756840b10ae1f9c3f481d903ae030c060884910fa20e4234837306ea03e40b987eb073605e4129842c82e720242488cc908c9057681b889302e631e40ae41738c260c442ef8ef682bb05742a28a4114161e7c4cf8d2e82bb003c5288e150f3e37520a6c0090299038e00480e3029b2a4450140e381c60c7481b40e380122a5c0058043001e24840f28a4f147e28b450c8a8714d2144c240863b072e0c642ef88570fce1fa4445887d10722d6c234837503ae03e43ac40e180123d2c501831b1459026e36e8dfe8133002483b406b8dba2b1c8c38b6a809b247c77a807100ea10440058bef1e420a7c147403b80122a02007c00f12da002c7f0403980d61a2a007c00f0c45008e77a8796801f003c0e280791e35003e00583e7001e044c01180b5049600e43488c511cd219dc25b82e91ff6108a01cc00b07ce003c089803a8047002c1f3800f0226043425c80230ade00e401dcd5b0c4500e68ba8aca8047002c1f3800f021a15a40a68c7f0c45003e007800b07ce008c1c5824320be1e42011c00b00461d240324023801200ec00583e7150e00e45178023066a0ca418e89b713da281404c80e113ed008e004800b00723c4401d83e700460ef469f83bf096207b423540398076002c1f383b71e7e12c457a846a804700ec00583e7009a008c04c80e1013604fc5df91a706fa103c01c40e18012002c1f3803b01322a1c7b880d520e5026657a9101096e3fea026c009145e23fc4f68a87071e00ec00583e70e460b1c502804d013207b4734805702861a4c0ae86c7108a29ac5c980e10342066447886391b1629d2070c00b07ce44048098b490ae502660048099150e026c05b8bbb105a212c21880e3136e22cc812409980122a1c00583e70e4e2b7c173881d103e2abc42482f5079210bc21881c9016e080c0b980e113a626dc07680eb04360e0404d404d827e2efc8d3837d0d1500ee004800b07ce1c9c04c84b1096e1a1c341838d07163ffc174841306160e3c69f800d1e22058420788b50ae6050c01d88bd042a026c04e804d0e9214dc748404d8016045c61f89ef14da013456f42158012002c1f38e65221608543a48c3f0e7908560048a870a9e08544db40998aee002c1f3843b013211ae82f87948877090c1c582790d1d003e00583e709722c742ba905f22ea1404121908504f20e246e182a5001d10ae3a9856484fb1bac00640918122128424e827c88170b446d58bca87af279c47989cc875b002c02142698cfe1f0c33e419b833609a211bc711046d0dde3e089c486e30a1c378436f8e7e3e941c4403b82860f72004c00900750d8e16580fb0fd244a204fc09f1431045e08b8a8886c3128424e876a86bf41ec347868b02ce13ec546408d87ca139c21587e10796094c1bb4001968e0b44046800109890d76167849486a707ac6498f6f18990d362778aaa806300c470285c680633824018434b891e18c21a3cdcd0a650a3e54686af071907fe1d3828f059207fa196c34516310c4e38287070d7a2d2c434859519dd0c2e152816f0a020032181cd7f1ef10bee6408f78808b0b0c02240bb997a02ec05c833882b319047cd85e70f3200846078c45047a056436c406b80d61a22176c2ed10d2164c28386bd0bb2110c38e42ed837e0bb45a5871318dd0bb62838eab1ef21c548a341bf9d921ddc6018b4a80d7092412181bf001a12ac635806a85d30ff471c42e385860d3c22442e18d3e0f2a145cbd31f42130a099ce071bae261c37b800c8087010c0998a5c84ff177c01086c0840b40ec66a411f968e040421782850862052c2a086f482030e44165884b1092)) (q (ReplayFast.packedGroup 6 0x1ecc24bc64304a5118e36686cf0cda133c6a9426386ca0484147869b0d3a079404f812b06160df408b83ef08c615f413188d903ae1d841d08aab12962d1c3c686d30b4210d2231c12109a200ec0d98693092e19343378b4c85d719342f8852b08c6184479781a105d519be2d5809909d33a8c27344978cde027c185811707de0d94090828f0d361a7426881e50256080c2bd85e7156e211c76987e70fa61cbc3b0875f1116218441e8c4b06e6054c33a823504660264296855709d22f3439d82530436125c295845900351bee29f82528ce70f142838ee68cdf06cc285824b0b3a19bc2bb85730b12120a337c50b049616748b085fb830e16342eb45f98db20e02294c3150429120e29a845f88be35821a6c59d0ae604d48b04121836600ec0f2809f02560c2c1b286930a520804290834d02420eb42c581170eee0e3c1e684830a16092c2ce91610ae5120e397883d06e6312c33780f51da616642b94121869a1434090434d87be0fbc7ae811682431fa446c872f107a1a6434b875d084e0df4349848306f60dcc09080fb071e0e6c1e588e10f4217e41a681168bf31ddc61d82c11176127477144838fa6223c3ae84270cde120c08b80310266092c101900104a5120e33784828a531d7479844838fd23b4c46c85a10b3e19bc1198aab086a237c3d043e18bde006a131c50d19f21fa42f786730ce214a441d41d79072236437d41b380761bf42b3821b0616027c1b483e106ca098c268828f0be2001442488d709060eb4286800510561a742f8839106160f841be8d99039217ec10184b30bce075c7a18687103a02a40d98e7689070a3c1b4830b06fa045c1e4825f188a20840ff4263813e0da437e821b0722159c18583e103ca04ac1b2875d04c6162c39b8f330a421a5c34c85970906069c11a8b0717c5165e10d809f05ce1a1c40e850b106a092c211859d0dcd120e04f821b07220f841be80a900360e6c67c850f0fbe20e4205814f0845098e3ae809f06d21bf410d83910ace0c2c1f081e502560d941be850d0b2e080c2f381f50ac60d8c34387e91d5a222c40e80a9107207640eb8be306e6098c3378f330d2e17e400d839b0c3a120c21a45978e0a07f4286809f06d21bf410d83910ace0c2c1f081e502560d941be86130b2e045c38385091e861fa475688d7103a20e45f1837304c62ff434b86fa8e0f1cdc29047058dfa086c39b86ff8702143404f8369072204ac18582010a422ce237ec73b0e72134237dc37506e603ec07c866f04660e6c3c4859f08691b9e07a85728bd334042b941b383661fd42f446af87be1134224818906211646028865b0586263401e8ecf0546089a29cc64d0a71133e07c80fb0b210aae2bb8573099e0aaa13dc00d012a09ec3734015802a1abc5cc46f7822a21ec246816502d214f2379c65b1d9e1c64152829f07091bc620a804110be2ee2375c38104060c2c0e9857b06ca1d445ec873b0ac908de14482368dcf02d41c646e18592027c026830a8db318dc32686d88dbb12642b7460d90a22f7a01fc3fb070a3ce4306844918be00fa36ccc0f04050546038819b032103fe8aa830a811714343a887e910e223642af8d330cda022c07f81510f111b1e706840d03e60dac18246b382260e1a357c4d50dce3b622d7c33d1eb619540f58ea101ae104c04a8f7f01a913562d784d5001913de195821488771ce410d441783ca3b5204bc56f012e010a200c21b08760efc6ed838087270dcc1bd839301f611c2135c75710aa09ac250855e84d7215442b8d3305ae14a2123c7bf0dee326c20040239db61ce40118edb04d62cdc123426b8f7e2d5439d84d1025e4092123c73b2015042645c88c90afa1982011c6931db61bb4345802303e6105c87882471eaa0cfc89e40238d261bb434581091ec23bd4011800d122613dc25a88e71e2a30f431a826b05fe0bbc05784e685ab179c3668b0c82bb21543ab8b7111560b541b0815c8d5715f428688c910aa391a15bc56508120adc1878dc51161171e2e380d7207917d616e832f0bea00144db46918a1a36cc12d4319951e0c2c18c83808d1f0d6c228813f01d90ac65a882b08d0f0b2c61343b383e20eca2e4c3ad15490d2e32a81eb06950a8640282a11c1516fe4ed856719460cbc4d2901d045228822ddcdef0f59065e3958196852b0cec14a415d8e5a057212ac79f04a9165e6e08d08817b05d405e40399cd200e2064c7570191015e02b91ce8aa7154c2e445758aa6165a008c553002104662a981188977154c25d40438aea010a2b9c573008504460888042816b02d4021410b8216010a2b5c56b0085041e0838042821b043402141138226010a256c4ad008516be2df80428b5716bc02145a98b56010a2cec5a9008516362c680428b17162c02145898b12010a25bc4b7008513562dd8042895312a402144b98972010a258c4b1008502fe1d3875d001e1da200ac015091a02fa02fc4d500bd0e66165839884d31d5c134408987d20222179c88905e50576393815c84ab1d3c12a43a58ea21bca00fc01f074907160e2809e802f1d4c00b40bd8b3a02f233bc1431e99115e3aa84568ccf003c3a246659706094a330c25d21b505ce0b9837c81c71d3c07140c98a1a032200dc01b0d55197e194878a832338ec0c8441982de106232ec753134519463ce8da08bef007c328401d803a) (q (ReplayFast.packedGroup 6 0x9403b8737051e00ec1d68117099e0c2c1b2869304360b240e580b90b12163479f805d0582034431b864d0cb6080c1c081d30d5e2b72068cc8d0e420ba48a340b98616086c01283ad022e00a409080770e6e0a3c26783650d3a00ec3a8836d06fa1a4c05c83df0292069c10a8e711046223c44c81ab04ae2d3410185e70f9a142c125859d0ae6034406c8b690c49095e32d85f88357044c2d58572834f06240c681a7001a16ac35985d90a0e3cfa0d3c189057635fc55f418d8a0a16a42ec4149804a0eb408b830b01720fdc1fa83df043600a409080770e6e0a3c01d836506fa1a4c1c783af0f1a10d4270814903122f3c359800c82930524006846303020c442254149875a0aec22483111c1a1bca05cc693024200a403b80250e6e0a3c01d81cb0616086c16483ad022e133c1b2869d0ea20df40d381ab071e1d841d78c0b17b21e3446c882d111a33e417b80b70292085474e80b9031a12420a4c3ad022e0c2c1b2818900a20e0437586d9169a044c2d581488397086c1858565062a196c1618215191a0ba43a641ab85921cdc147869b0d3a0eb408b87510d26069c73882e7042a06240d581cb03ab142c125859d0bad072e16488431da506ae2f683e0834f0eb408b875106da0df4411881d11322c4c557878905ea0bdc2cc80b701a21f9c2f382030c9a2d34089818102930ffc0b840d18e521444287856f09321a046d2819304ad01de014802502421a4c268858b219900a61b28025075a045c3a8812106161a4c1b4846b0dfa086c2b382c90052134410085210076162c34b86990eee0e3c79e850700ee33c440e8aaf0fce0bdc28580b70496022e2ce853680ef0b241be839b07961fb440a808b099a1fa442b87e7109620ac40e82f500ee0bda045c2c9075a045c0d38be3103a207c55787e710920bd40e5850b03aa092c157859d035610b2014c30b0dfa159c01283ad08d60d9408b85f11e62086c16483690ea20df434e869b08d2097c014860f104233e447280a90b89009601d826306d20484068828f0a1a0d943ab830b06fa1cdc03c87390402148408b846b0436159c34b86990592215c3f3882b109220747358bbb19e20f2c3f68815004a0e3c03bce7102920a02012c07908d60c2c39c821b06d21d5c28682c910ae20ac5dd87e710fa045c39b820106da1a4c3bb85791876059c04581a1004a094c57d8077014718dc38c408b86fa0c2c1b482010436159c3ab850d0592215c41587e7103a206c42980a307021a5c34c8cf107361f643ef8e6b0392218412984d906ce14ac06f853f0142022c2d080c481471a5c34c82c919e20e6c3ef850d0eae06b40e580a318aa0baa0b3c267056a059a140cb39085a0a04157426382420344147850d06ca1d5c185869307761cdc39c87770402148401d821b0af230ec2c9807905920b0408b87e710c220741318189042a029c7db8e9c84c70b245e7844d1ca6003440883df15d213cc3648ed30a6a166c12541b387761ddc61d82c11d561c84646870d0ba205765e7800c81a31434090836d06160d941be8693025e00ec34e857d0366045c131838106c203443c687df0a72125c0c08b4d02b915362a68252892f03441b0836506fa1a7401d830b02420db4286812f0afa06cc08b826307021e343ef85390d26125c5a6875d04a614fc125902b0b220ffc77385070bae19dc2ba449786ca0c2c1b6850d0afa045c1c0837d02bb080c0e9815d1116125c4b3453986fa193436c820302ba222a068c1b3022e0d84267803b04c60e041b2875d0a1a1d5c090830b0d26046c06882030bce14e402e85070b1e176c31b87b304a60b2429f821b049615341da8215179e40ec77345db8a0e1c8438b82bb1f0e003428082531dce16462a682148a73046c02d82c10aea14e42c7c18909cd14e655f8e531d9e2044006870909e61762068c11b00760d8409781210d2619345a681810a72034402e453986c200ec097864d0d262d340c082630afa0d9434a850d0eae0c2c283873b1e5e159416483af01520b9c40e85db10a21f9c2cc8dd8899f00ec097836506fa1a4c364857b0c9a2d3438c8717028a0b0428384ef00ba046c3c6436184c60e040d981170afa0d9434a830b06fa0da43318f2e824b2194092852a85d70d846f442638366045c01d812f0a1a0484185836506fa196c131824b05d615ec335873b1c1a2e1c10d800d0b1e118c1b442eb84c6092c01d812f0cb606cc08b857d0eba0484175873b1c1a2e1c006846308d60f242348e5888c7196c161818116c2394a175c03b025e196c0d9857d0a1a04841b683650d26080c17582c316c23b3c79f8bcf0b22061c54942eb822e1a743ae830b06fa0da423583c91cb2302c1d588d70f1a1f7c0ae4263807604bc0d9811706ca1a543ab830b0b36098c17582030bce3cbc2cd850d06fa0b2404485431da60da410a83df0e990bae08b859b0afa14343ab830b0e76086c1648543042a0bac2af86711da60f7c3a6846a85d715f434d869d0a1a1d5c349887110aa21944108cf90fd2235c2f78ddd00361d8417542638afa04bc28683650eae0c2c335866d0e76157c10d919910e106ce01d807902430c2c1b2837d0d2604ac04f81e5036600ec09084d1051e098c1d685390a1a080c2f387e7103620744298463099e0b0c39d88bb0436127444e874d0429133e1d6850d0702) (ReplayFast.packedGroup 6 0x1b8c1e482810c56082c04f840f070e0594186420b8416045a140c13b00521b8c1e481170d921a4c268864d0c2201cc611873b04360a3c012836917a20554136c09f0417001488f415580e201cc09d8267051e04540128155081e1bdc2b7820b0495099e09d84d10c9a0a3c08a8029004a1a4c133873b0c220f5447f804d022e09d40398071081e0a041368bd10dee21ec125820b022509b622d862b04da0c32140c64d1bb62bfc8c9845b0e3509d65fd8d2515fd099e09d84d1004a09d41338bfb04d7376c77f873b141d099e01280290276134413a807103361cec133420b8afa082a133c07307aa0f742649002844f19345fd8ddb15fe3b6481a848b173507ce0068bfb1aad04ee08a86930eee00a4012813b0a1a142c125859d0ae6335486385d90a0e3cf41a6413b822a1a4c3bb80250c2600a41b2813b078209d41e78271013e1cdc10d82010a4205841c083e70caa0894113834900790586659836882771a4c08a80290eee098c1b28025071e1d740b0850704a6017479e83d1027604fc04f821b059607cc1338381077e09aa133c291189e104c6ed41f384360b2c129875d03e6099c184828105230d242734281861e086c129838104d735f4799426785fe03b42c841f3861a0c1c0f58f8306d505863498115004a058438e872117f6189c75f85d902de39f20b0c693005204543bb8263004a07cc15c800d02c205bc0b68e4282c317640af81611c8507ce3498029022a00948df82c50e163dd40f982530ba603447c88d5684c701d428286e50e3a1c5c13886550589069e286875107ca1e2446b8855019209aa08ac115034e093e2d88098804f01d4372864d15fe2b0c38d848b058a09bc01386108477150c10a421d833a02620e5c20509cd04560d385cb0b3215e4014836906ca0df434981150b3a16cc81d85b50eae143408b821d1876094415a871d0d922fec10185e703961cdc1008697047508763498f75022e00a4012836509a20a3c1e480d9040615ec11e84fd11ae26ec14f8fb2822b00946e08365004a00a41b481a70b320874125850b0af2045c2a9816f041630ec39b82010a42072c08a809f0596086c452913c84170d943ab802906d20094105828e843b15e41d6858b006e087408b423b822a027c1f2826b1d0907865b381e0834f069c04c421d851e1e6c3bc8685013e13246d38113001a08ec15a8a8d071e13e4364857b03e60a9a105c79b0a160df42cd8685013e1324105838f07561e3410e88d710aa379c2b0421d85220e92105c59b0f360204475860d118d04561b287570d321a5c0148369004a0df426483c10e72369c1c2821b01ea08fc11d82cf059a34cc0068871022a0594432882108a60c1c00d830f1f6e0e8a0e5c7570fd221c42b0855f01ea19b476983df07ca369c04f41a7804a067666a84e68293123423040d98c9a1ea2040c59b0f360202014c0d90052175c0c481238a9a0852014c58f024630ec160802500520364226814389263dba091c02901b2009434984d1028605243268b4d1ede0604823844b068a0cec89e81810c9a035c5cc841f004e048c308414389a200a4012869304a60344794826302861c8476785d10535050e161824e806f16242c6805c80530364012809900523f742688143049e33541a1865b008a00f4451805c8053009404c80d90d26069c13380290f5210140c080d7006e1764592841f1732141c0918d8c8053099c04c80d9004a1a4c794819d005233541a182c3007a470c767419d880610dc767402984ce009404c869300521c5c38c8505057610fc003c007001900a634980250132069c2f88f2f05ba0e0479481170af60d943a8820304ce0e3c7c3802905760a8c7228b61033a08547bc809f014e0cac129828f05960b9c3218005103a072c46b88350a3e0872014c1a7013203640128693001a3334014820a84cf069c04c802504c7196c127c07f1306139a0e5c381059635b44118899111e0d9410185e704a6072c28685110a1e00c416a8f9b022e15ec378420b813e08541b282030bce0e041c785051806176421c844108860c1c38e8ea509f615c428685b90397029c1958686834f036466284d08293141434986e51d921c5c32684d082431ddc61d85cd0b963b2416085011ede113206cc02501b2100c15d8e4509cd0366129903b01a314fc1254077960644f2014c0250d260fec86684d100ee03443598f7b070a043406c805d058208ec408800d0a0200a206cc3fb01a20e143598507024200342d484a90add034602683fb1e7e141c06c838d022603446f0859d033a15bc0d384a9001903462838307061a10fc22081a70292176203bc693004a01dc79f850701a206740d3903b0ba5069e15d82a30e39067679f8f39088235fa068c21501a2092a0a4c50716c21c74279864d0e01036679f8507076e0fec090824f01b20674105830d0882036c0b685d882430aec14f871c81b30edc127903b033a17642208f3880ef009434983fb042a3dec1c2807705820aec1278c5f007e0c3422281651bc2003481d8b0880ef0fec22681870302004403b40d18a8e094a03bc3fb089211340c0818700ee034438e850700ba08ec15383010b9e094c2a385370495034603a8e89053e0c341c4811921a501de408800d09ea13fa012c0770e76009205cc5890b1a3c04068402989f615ba012c0290242))))) (q (q (q (ReplayFast.packedGroup 6 0x104c59541658bca15a43a885a7026a159c014852d022a086c164814d040615ec2f38213013e0594002839d11ae062448785990bae15e43b6855b119e231c44c88350cfa19fc28f81a389ca08cc2ab4165826a169c03a814d0aca159c1478189034605943a642138aca159c09a82c300ea05340c4874d05d20ff456788108423001476b420b84864214174856b0c11077662e861f0c3a076432b41d79b96066a0ded03b037907562cc859b049606f67309172834f16ac2b74141896e015c0a041558dde05520d1d17b0eee0af461d41a18d1211bc258805c833740ec7d541958226356c01c40dd8b161dda060c6e7189501d62d3819b0ace15940a68135022a086c164830f018217ac1619179009e06543a6818904a6021400786931afe175c2ee805d0d8a3cfc0b785050e1e1a3c474842516a2089479280dd00ea1674101850d0bbe18ec6cd419b818213620bdc245192a14da042c2c30109053608a88b10a52086a09acad30075046e64a82448183045406083171db5030634981150aca159c10d8315042a00ec35b86c3001e0a3c028838f009e04d40d0876d018216642be857281831a4c01d86b7051e066c2f2830f0ace15940bd821b022a0b2418a86c30d721a9c00782c3042a060c0a6856900a20e3c0d0876d16860ba404f800511ae20ac08d865b06fa07f43c4890f0d9215ec36886d30346069c17c88390fd233e42f7862f168607245a882fd028a05ac0b780410a6e030412541a78da608c411a8679205a15f42c2839b0fbe1fe40a781dd05f9068e01d85670aca05ec10d8115062a1b0c161821503060144027865b0bae1a3c54c81a2834300ec35b828f043605ec2b38565022a0c5410a86c303060c3c164819b0bca1ae4353800f058605342b48b4305d2027c00288d700a2013c1c7837d119a231c41a842305f208d411981a10f121b4433c87e9095e07520d1c50b0495068610d8567022a0c5410a856500a2013c421419b83361adc01d419b8ace05ec24e8565061e00ec16186b912ed065615e827922f505ee0bd8ad3007605ee08a85650ace0c3c161865b02f6086c18a8833042905ee2b2856705860c3c41988b0829b0f7c1f784471e7e027a08ac5670aca0c3c18588b1022a2804161865b029a281c242817b0d6e1ae44bb8409106600320bdc2c31c3a323413e4155896e1a220a6c30b029a28143cc8565022a280432d85670586275c458830f0cbe06248bc804507be3cfc0aa89f1000a235c42185bc829b1cdc08a4141806e04fe25b85a90add04561858ad3022a0c2c45885650ace0c3c43c411587f20c2c2f589d7116215942b3838f022a2804161865513fa177c32f818907be05042f28165001e28143cc813f0af2017c3b48e591e7e231c36b8eaf13e22c4c41a87e70b7a15141ba81530aba1bd209fc18913ae210c185879907be1e140a688d707fa04fa0b2c869079a0eec5a58fdd0a0e3f447ba8ea705f50506458856703120adc77a8e810a0a05042ec411586162b4c18588b10ace15940b281a3022905962b2856705860c2c4eb88b1061e003c502865f03121c7c1ef8e8105d217944f8879902aa001446b88430f0901d60388075115d05561c7830b0af230cc0278a050e321e64782414d829a40ec2eb413f800a27c208ac2c31c06021635e8b4b10d20212051c10d00850096012803a8123166c0d3405b8b1615ba003d0f1000d00961b280250052016c08a86930e6e0a3c04c869d0122335409140918e6e0a3c007820306d20bc41b2837d0b3216cc81d859d022e0f242bd823d11b2235c44688c910aa07d4286857d027a13f4699855f081a02444dd819505260a7c0518ff0810315f4040413b99aa40bc7af85d6822b045409d824f12b904ee268873900b600942688dc102761c0400681170af61a4c08a836504021a6434b8777040600a41b4825309b218ec0aa81a1027e141c1e98717081e087c1098304827f09c41c785e71e7a01740b2819b02f604fc10a820f042236c20d0c6930052016c26881150eee13640aa82010406094c31d80251b8204ec380800d022e15ec1b2838f0d321a5c2f383691d9e1c742838f3d02ca066c10a8217043205fa09dc05b004a13446e081170af61a4c08a87770402080c014836509b2055439c81e70d26094c09d8dc1022e1ddc1c786990d2e0da40cd8f3d0786132428390af0609066e10d87510bce027c1658165042a17048f3824a82cb086c04f82cb07ca1d441be8d81014e0c9c41081d70b2d0556100820306d20e040f480591e7a0f4404f8995043504ee31d825280b700a409d84d102aa09ac0de83810c9a1cec10d83bf04de016c349802502ca01c40cd80730342099c1478115044e117c1058a8d0ade027c2be8b5d03520f22105c0710c9a0a3c1b48ef504161c62113c13b09a205543268693004a00a40b280710336099c1478369044e2bfa135c1550d260094014813b09a219340b280710336099c147836904d6089e371820b87921b8c08b86c900e617c47978a8d04d905965fd8ddb1db200342828efb0e35055609d84d10c9a00a401286930c22055406c827500b6089a0aac13b09a21a4c14780290e7611a410d864d0c2200941b48073184605947b08eff15fe100408b83c903e2116c0aa871b013e0aa41f28005109210ba0b2c13b09a21cec10d8267051e009401483690d92) (ReplayFast.packedGroup 6 0x3262162c79d002622dc15ec9690e8502d63ce875316262abc05a8bb7219e0bd430d86190c2e1434179418b89a61aa47e6903b0f3a0acc3a9873900260fa40c587430a96143415c82c90e6214dc42b80b705ee20b446c87830c2a28e20c5c79d0d5222dc4608b130f761e0c364846f1876062a146c22501421ce4354866920421b6c14f868b12d608bc39b8873231608fc68c8eaf0c26004c3ce82a7117222dc41b8b13155e0dcc1bd8bb712ae2d1c1c8815303c637344eb40b58f3a2c4c557865d068d0286439873709a60a347ed9021056602d4095896b0e72004c75780a1120228a45128a0913b6289c2868f430d9618e4756887d103a3b4c5fb8ac503b233cc2cf85a10e05028675780131fb604ac4b5852d0f3a0af42a587430a9e143415c8a0b10ae1f9c65483911056235c40e859f0b420b9c5db80a109890af609588b9116e2c4c5db850d1f1a3fd2146c0b512d6408411288730e6e0adc39c84d3181a3abc009812b051a0af440f8743025614342a58857146e17842f9865314290af675780131a1d0a3675780130c2604ac45b8b13155e37ac6e68533051a289450489db0a1a251a146c31d0f3a184c09588b9116e2c4c557865d057a1cac14642bd8256143442b82d11a310ade39c858b0b3a016c24182a987a61f1205ac8730e721cdc81080b505660aa43a98fdb00260adc51289f313b6289c28682c91bf50ade3a98fdb00260adc4fd88f913fe27f44eb850d0d9618e40da81db0e86167c2d081d115c222e421a86990d2e1964054839a856f1d4c7ed801307d20adc3a1850d05720b2442b873085733be44f142b78ea622e445b8b130f06143484c8eb48567016c7278278816b089439c87372042004405a82a98a960f6a05ac75300260a9c45c84d3016a28a451289db0a1a178484c40b587d202d2153c7430c6e2e1c27382731c1a066a05ac7530c26004c45c88b716262abc32e850d016a215c146cdcd0a6617848b740b585923ada008c2250b1616742b98faf021a02d4146801085471aa42c587770bd234620eec6a90b1607741c1429f8db61aa46e5846f18761ddc79e850715ae195416d429b8c62291a14bc58b03550a4e2a082e521e9062e3bb838f1e7a10bc283818a8517167466a42879e46103410241db8ea61d0c58a88b9117e22dc2cf85a11156223c58982cd12ce19440ed428186d20c9c1df821504520e0213ec0e70452328a13ac275135d09e62ce853484eb08a44e5426d942e247450082b305a237ac136426f8866395c218426d89da215a135c5a90019099e23386d30ef9093e20684c90dde123c1458c92848b16ac006423f8eaa21da113c9c3045227d2112cccf0075016e2ce805a843f0b341ae421d8eb603ec8344213801600ea0f1c0691969077625881950085039e2df833501cd072e19485be8023017479e823f00220e142ce8d0b097a15ba0c8d0cb1509004611f88c5032200420dbc1b703c6399c184822302d60a5c21041b386322a541b441939b8229fa09ac50d0eae19a4012837d0fa61fa4769889910e20fcc33f82690afe0d5a048c30b082e027a043c669004a15e42c5850d026a080c043809f03261cdc1008521012219541c0807f04a6136437d87d5049622143dc852b013a139c4c180cf06d203bc42c833f043502460c980910b960872048c6690e6e14840c98087013e30ec35f82510b1615e4390871705821b241b48091056a072a048c37d0122092a0c9c737010e04d4101858b18761d4421d850d03ca19a429087e7103a1fa444b82010616027c012837d05ba04640098cf303261b245fd814504d1064e35f87191d560afc37f4087826a080c2c5850d18761afc2ca85930af21d443bc8669004a3cf439b87390402148410d81dd00260c2c16487e910ae21c444b882b010e1b2408c87190366059a08cc6370caa24bc1c040878ea21de433480250cfa19fc24f84a1045e06441c5838501ea046400883df0ac2021c17a85a103260a1c02041dd8406063e37d824b02cb139c77984c9169d04d62c58669004a094c09a818f029b18ec57b413584a61b2c33480250e6e1ce4100809904363ac4164847b09ce2a6c18540ff8406094c07f8590822b094c100863b0ea219a401285e709b2366a07fc2530bce1d4408a886900a20e040c486cb0c8604d43bb85dd0d6e1c4c28282010e7223dc07f821a826b06242c58c330a1a0d141a8830b17b6086a08ac1890b2635fa06dc4b70add01d61fd81f1060a0c341a280da80cf162401b83c505821ab404984508027169c12980d10ace04d401885650ace04d416181150b4e01d40a6830f0bca0594030800f051e084c10188790e9a0e3c00985eb03f61c7428385051e7e019c10c859d2105019e129863b0bbe086c04f800511163a2c41583df0a5a0b241be80df043e089441c87e9044e019c36b81dc844f145429680df044e05147fe800c844f0ce421e8db90fb60312112c21b013e00144458e8b10560df421182f901f608bc0ee868d0dae12ec21e84530fb60ce40628db8843f145c07e8b6c83f71d3443c82c31ab61b7c20985b507fe05f429d8ee71f7a29340fd87090449004e3a6818904260b0c32d898d115220cc6ad8413207605f429d868f002611d210cc4b90d11085e1fa86d703b21f920b2c13500ea05342b28567061e0594109c65505861d3470e883317f6)) (q (ReplayFast.packedGroup 6 0x1cdc0084063a25619fa02cccd105be215a008c01100c601646e0803a80b30044031821300221ce476d806306160b241d68201004a0d9429080590406053412940598e72004c1b480111db60eb43a581ef07be027c02c83910eae0c2c164850d06fa092c20586870a5e14940fb406380223a348104059965e3e8c20c841a803f341c273401b83923bfa008c2250022006c1b48117003e1aa439b87390402086c03182030bbe016404f823f05960e4404c80c70a1a32bc3978381163608a46c0821480b3089400d8117003e018c39b86a900223f3404880990eee3cf4283903b19aa01642ec8f5f08723afc0af8e33060e083c3904091844a007c354811e80c71ce410d873706d21b6c14f8401013e0f941658090803f006c08b801f0af6080c01280110eba3ccc031825309ce357c75840638036026200fc01b06ca00443ae80630a1a063c04f809909ce1ce4802821b0702007c7994063844a004403187370169018e00d809f022e08941b28087004a0da4008873904360aa439b85210402018c2ce82530ae6335442c834d218e0e043bb8ddf1bb5018e00d822506ca1cdc10085210e72086c008824b00c6142c0b08380803f17840b0401b90e6089400d87370e721aa4008854b0a9e047407d801f144a289c50489db0b7e42c44d285df0c720b2c11489c1035a031c28685bb0a4d031e2c5859d02761dda00fc0110a9604742a787370e721e7408a80c7003e07f40e58743204209d411486391359045611280110036152c08e80fb02561e7411f87390cd222e445b88c1103e20dc58987bb0cba04543288d2d08e2202c4ee8d1907ca0462095c6a90b161ddc810859d0275007e15c801e81f7089400d86a901f6047e61d877504860d7a07dc6a91f9a03ea08ec22500361cdc39c8011053e38a468c89dd146e287c1ed882713850466165839119fe2ed208ac79d21a2284c4f285330f060a1428c40fb8eee3cf428385d320764082073c81f0a36215a00dc8730e6e006a00fc7430396277200dd18b003e25a40088739003609f43ce801f0a9628ec27388c319aa16640da401b8e7203ec00f829301ce007c39c879d0a1a00441788743116e2c4c08a81190a82292c524801b228a07f40ed4119948e38646ee411593be3ad46ee40e780224084062c59d033901660f48058803f0044112801f018a039c39c918b02561e74286811504e6415c45c88b7106e2c4c08c8a651422278c84b8bf907220b2c284867906e5046640f850d20860f5c2f08f431d6d045680284e681cf089400887392162031400f80fb01ce0f9487040fb83963ae2073c50d0f3a04ac2a089df19f6152450683910a12153c3f4884911ae20e428c843117f22d1c82780c9850a0472062c01f0e72162c15480c50b3a016c66a857308be431c29e818d01ae07ca062d0b10e72007c2c582a900c6328c095879d1a320f9475c8391028e16f408f8bf880c7162c32a81eb1bb618cc5fd845f034d007e8c580b50e7203141ef801f0192018c1b586c7060a001c81d919303e21414372887b0e3a431c3b885d880c73bcc5a7401f8e7202d406283df0196018c75c90f71aaa006e3ce87530bc2436432381ad13322b8445c86990d2e21fc40f8e750c02119c00d801e80c719546ed81eb1c1a2fec319830d00c63afc7778da71876175a062c79d01961d4c06282a7116e2c4c3c2859919aa3e22065c30f01ce328c59680cb0ba903163ce87530a8224245238a4b13be33ec06289c50536191c0d688b9116e21fc40f8e751626180462a865d0f062d1c13340c59bb607ac5fd840f0189032632a81eb1b7a1ea2062ceed227902d639c858b052e2fec6ed80a10eee0f0479e82632356141c02c90fb03e608e4314901b082212b426f40a1852e162c5a58773021a2d8c135857280230894050811708d6004439b830b0e72086c16480130cd20da410080910406177c05a809f047e0e44064850d0fd21cbc7e5840b0f9a0d8c41c8b1b03b2108c1b986fb183e03f40628cc9101e1f72064c09f06161ce410d82c90d520acc255883906e60a8c11785ab0b6d02d610085df0e72086c16486a903ba3f343a9850d0e5e20c417b80b70df6092c81d85368123080439c821b0d520da436d829f0d16027c11f822f1c2e0e441b986370caa20e426c8c570701004639b80a106ca00440508203022e0c2c39c821b0592024412582b30a1a0452048c0a10616045c39c821b0592142c08a401181420804290811706ca1d44012830b08d60da41be82250c26004404f81e50122092c15b850d10ae1f9c39787e91056207441e88970e72086c009839119e6413c10e8d5904d203f436884c48123079404f87510616142c42b87e70e5e206c415881d107a214c04887390436004c1c88bbb1cd633cc479904f06e623940a78233039e1f8a048c50b03ca027c3a8837d0b36024406486d10da60e4c118867b06ae10ac2bf80fb0ef5004605082010a42045c1b28751004a0c2c235836906fa089439c821b00260b2405a824b0022143408c88570fce1fa4415887d103a225c26c8dc919e2180c0e481af0c5e1b245fd867d0cfe05141b840b58e72086c16482010a420d943a880250a16046442b882b1b92072431786c917f63b4c2cd829681431cdc439918b044a408414682b30ea6028439c80130cd2062c4b58eaf058a02d44fd89fd0bbe) (q (ReplayFast.packedGroup 6 0xb0404e80eb016e459401986c319da1c621b3c8b9117e22dc002888f1626284c4df815914290a9604382a50bf61b0a152c2c3010e196c70e8ecf054a1d34273435f86be3b6a1b1c59d027e15bc72784b90a7a035c8bf80d486bf0d7c1b0c54b03b50d7e043859d06be18dc57e88b9000a34621afc4e9028d0d7632083578c7e270a1a6c74306ee1ac42a287aa80eb0b0c0228f3f0de61b0c0c3818d00e9051e353814686931e341cd858103790aa616382a8831702d4880868b0d12068410c8249096e0ee40c54347829e27d21a1c5a10b7908463648212829f001441582110c2e39e2087cf7b06de18d46498f7f1ec60ba4087400f801e053a19cc00f107d018e007806280b3003c02c40e7801e039a136c00f04d9085e007821683c3003c0f041fb801e1bc2008c01103f50cd600786908657003c3554329802215d2192c0110be90c6600885c28187003c0614001801e0002004c00f001105660078158862f003c2b14315801e1e8a189c00f16f90c360078bfe84ef003c13b4305801e3732181c00f1d310c0600784e285ff003c37a4021801e00820e8c00f03a10bf6007865085f7003c62142f9801e147a163c011058d0bde0078cd085eb004427e42f3801e3ab2178c00f1da50bb60078b3285d700445fa42e5802230ba170c01118cd0b7e008897685b7003c8d142d5801e467a167c0110ccd0b1600884d08573003c25542b7802222f2159c00f1c990aa60088472854f004421442a38022425214fc00f0a650a7600883c88537003c7254297801e21b2149c00f1bd50a3e0078cb0851b003c5544285801e366a13fc00f168d09d60078d0e84d7003c3f44269801e1f9a133c00f10ad098e007895684c3003c5bc423f8022249211cc00f0f01084e0078782841f003c2af420b801e0dd2103c00f0f110816007878483ff004450241f780220a3a0f9c011145d07be00889ec83d700444db41e9802229d20eec0111515076e0088a4083b3003c1b941cf80220f720dfc01114d506f60078764836b003c33f41af801e19f20d6c00f0ecd069e007876c8297004450d41278d420b8207fc18906b61d347818e811dea14147734069801e18e43a188b7162622fc44780ff1172352c2ef887f1192067446087bb00d2052c1f68e4d064a09ba034c00f0c72177c01080ff029a01a41d58819024e2cca0cec00f0d421d9c13085fe82bf003c31c8afd116e2c4c45f888f11721e640af83a11a8d057e00788c90f320e7c31c85df0042352c36084c71b7d051e6ad87170e3214140af411b8b3a383c2b74101801e2bf445b8b130f32005c1cd83ab1a8d028e008800b06f21192046caaf16260fbc59385bc80ab046c045404b8136028a023c011001e28bc4928a1b212a0b2c1c8814717f2358c5a381010a3204e421882850dd2204c1578047009601546a0808c832b0fa40ff41938caa398436d8ce9091230047b1903b01a7034c29b418f8caa1a4c09786db1c39062e087800c82d319741d284ef07d62bb20b2d1592075058676e81d682bf0aec0064139801e04e20a6c00f04fd05260089024828706245c68204826b0044007828f0c062a7c004412b85960b2404f89170615048616586e0822b16144af40a9801e0ebc2c380a9234503fe00786d71b2102d60868c7f0329028636d8655091230040de40938dc6404489e408780220a72042c4b9029101d61dc812a80d7044c030c1ab1b4e00da02dc2c30caa2e8a007c00f00231cdc39c822500b6004403080750d5223a4042806a80eb004435480b480d701ac7ee8c3b0582024c228844d1ffe01d47e883110336408203ac0110242050a035c6a900221ddc7bc85071afe174c0c08d13088613cc006405b826a086c100852100d6028404f808507020d940a6850b00b6092a035c365004a086c286875700d601d408b406b810a0e040088dc102660c2c035820280eb0d943ab850d004a02141c0801101fe021c0a6809f219a01d4185892f0c92094a03ac01107762d2c0c38bcf06260fec437811502ca0bb40b4807518f505360d68f4310fa33841294135826a016c8104135810a05840af813513aa053486c415f82c229b40a690f6826b058476d815f026a29fc0a68d54826b0b2404290330eae04d20afc0851db640cc0af819313fd057e3ab80110a9e15040c5815f00f2281c3278a52831726846e089b882c3021479a816122dd060e174800d0302112a0b0c16105e2004c3a9801109ce06240c183bb179e3b6c0c58d55059204d20c5c0110312066c81d8505159e06fa0c1c1610bc60bc475780130ea604d475b4161810a3cd48b780111f1205841dd84d3068a00fa0b0c5e30ea60214831815f9d6e04d42a582cb1415037606e8364826b14340d686470bc21ef206ec2030af6179c09a40a180220eec05080dc816b02d486685050dbe3b220a7c20109b242aa042c22509ce00440c4808506b630cc181414d80620042082c10513cd03fe00880ff06c904ee0c08405089d04ae174844c823f0d440c180b301e504767b7800680af082c25b805682333dbc58c411580220fec6e94105865e26c207dc4b90aed03de5088ab9141502d600882e918fa374c61d80b480b7162c02d859d04f2174c265845e816b02d410340c7868607ac7be8c4d0c4603dc7b78eef01b502d600883bb07fe1ddc1c381050d6902462cd8a328023) (ReplayFast.packedGroup 6 0x5414e8011004e012c0f48a271472272c1d3864b00af15f4176404b804e00540088361053a15f48c583a706ba0bb2013c45d002a0a740028011004e07cc0ed863f0e8622e445b88c1103e2c4c3dd82fd0cba005c3f58813009615440f5404b83e607f414e80df050e0b1c0ff826f059233c40bc402789ce0a1c286854b120a287c04489f4802b21cc8108005002200541ff84e7003716d40c080cd1dce175c0b88507026e0ca200ac361000a021c3cc84e7031206e415d8bcf157e0e3c5b08d7f0c6e15e417640058022005400d81f706fa086c08b8203013e0b2c002839d1056212446b8027053a0da45fc83e50d461b5c217892b00a6005c1258813055e40bc25940278036027c10d80150022094c068818103ee001441582cb0406045c2da84e71dce033402585d70a0e0b0c3478328803721cc75b8d1906c21e64273801b2041005600a821b022e080c04f80eb010e004410d825303ee0014415839d0596080c08b857d0a7e092c273804b0cb6009a025c38100fe32fc4c1830a804f051c1b280250af603742f3855a802b0d8475b887320421e6400a85790096437c1768027142618fc505404b8f3215e468c82cb073a0b6c176809d09ce11746c4863f068d005600880151d723fb40a4879921c2001435888b911ae2bf402590371ac618fc048404ba27a01dc28285531b05005600880870be2005414e804b11ea27bc0f789e513b227744ed863f07ca2bf407188b9116e23041598581008f232458987bb008e3902025c015053a012c53b81dd143a290c002863f1a5d012e00a829d0022012c11f81e903e6052c15181db059618fc3a188b9116e20dc58982cf043a34b46438d630aba03f402c843c8097005414e8d19004f139c00dc45d000a22e457e863f0c82053c11340159d6e21cc1b080870f32346400284e71172235c0c48afd0bae18dc2cc814700f608e2008c0870022005402b81170436027c00d825301a207dc002882b205e022c3d7830a8037015c0fb821b013e001446b8849073a0b2c08b837d010e0044326801b0af216343618b4d053a0da417a80a907ca04e47008d630ada3e143748e36803700445fd805703ee086c002882b022e021c326801b06163b6400680870c9a2e1c013401b803639e2013c5a900d5005603280150c9a009c2d58113035615dc2c68d7b20b21b0c30882b719d20542013c64d17f6009c006804b0b1a00dc36182b50e31012e5fd864d001a0054025864d0d860a6438c402780ca005432685050b5201ac2c680370d861aec013827102cd01ae04d856e80cb01941ff806a80cb19345fd8065030e02fa032c64d17f6019405fc6c30e2e1c642838f0080cb16341dc818d02b901860228f3f00a10056326859d170e018400a8065022606ac155858d0db61a9c0d040658c9a0ac413d40618c9a2e1c2ce8e0d001a044c0d585770b1a00dc82c86c32361015e8108011010e1934019c05509cd0046043801106da015c0fb837d0436045c1018033053a0da4032824b0a160224185806106ca00942bd85e7051a233446788c70572226458982cd05aa0bec1478213046e08bc1ef8251070a0e3408681ce80c31a9c05a81411f9a1324030800c80cb015c0fb803308d20da414e8203022e086c00880870a5a16740328365004a15ec2f3828d00ea233c42488d7113204e41098239035e0fac12b403380ae0044019809880eb232444a81bd035e15e436e405790e63adc8108057053a021c2f88075144e07a448a859d0a9e26bc66a910313fa097c30788210a4a065447d80be80eb01d41b040b98a9e07aa03ac59d00ea015c2a58a1f1476139c1d385e719aa19944fa88d70592039a053c1390aad01d604380112042019635380b50b3a15cc2c680370342090c6ad8fc50a6d015e0088057006643d202bc0870022015c032807506c20db42138799069a22fc45b888f1626029c0ac8d54814f0d5c7b440578d4e0504174818b1ab606ac2c48057006d01d600880338066139a032c0450cb601d479f858d0d8602e2019c59d03123b9c2eb85070a0a00dc79f82e91ac9004603280330436080c04f80eb04a6004406840298cb60b0c09d8146802307dc10d809f000a235c445882b073a0b2c10180870a5a00441b280290af6179c0ef820703f6085405382e71046207444c8835036a06bc17c81a284af13942ab41fb8b3a062466a85d7061600dc5668e7904ae0b041c081c906b622b20efc59d03ee0e74165837d07e20fbc1f9830b19aa085405382e70d0e208c40e88210a1e144444c8835119a07ec0da81af034e126c11a8587073100462ce809f010e1a9c0fb821b000a20ac165820309ce335418583ef159a0e0432d8e1d06b60042094c57906c503ae0fb800511ae21241ce82cb06fa0a741b480a90ada0f945fc8139086209fc36b8128806740840198eb6808f38d462286f8806700cc02390df053a16740758d19000a22e43a182a508b903ae14e852d1a32001445c88d70e86139c114896b01d60c0c0ef4047853a16740f7804703fa153c1548cd503d50c0e00288d710560b2c14e896b01d627f413f83050606155a152c14f0c8226f466a8fe281d7001446b8849029e321c4f9813905fd00ce75b8361010e0d7c213859d0f320a9403f83670e8618dc2738d190bc633540c482cb000a0e742eb882b11ae15e42c6803705b6)))) (q (q (ReplayFast.packedGroup 6 0x5c00580731fb604bc1d6804b00c221fc0328ee91a31012e464812f075a341c68c804b061a39041754073802e01c6018902080cb2ae44fa406194223ba44fd4057802228440ce83b0809b0f8c7184029800a06241a880f080031e6457e88b7162600a429680df09a622dc5578b1311720fbc0008aaa802f005c023c73b0009005e00b902080770f7c7b782050b32036a00bc361002e00863cc8872802f005c02b802112d600ec5318a6d144a28444888969008d00ee00b8057004225ac01d8a77143a28c450385df0c720e5c16883350e8622e445b88c1056621fc4648837052e2abc3dd819d17860764105819f193900ee00b8057004225ac01d804d122a01c4513404d802e015c010803b12d614b431c8afd117222dc43f8b13155e2dd4026804900d627ca01dc96b142623f450489f10c7200ec57e88d503a6056c45c88bf116e0acc0e2888f16262abc0a681570105015e00b852d03d2052c0ee81bf03fe177c31c82d10e8622e445b82670a1a0122010c0170a5a00845318a6d142224444fd82bd117222dc5898aaf009a01261f782d116262abc024894a8043005c0108a771252287450385df0c7201841688743025e22e454282670a1a013a010c02108b90126182827f0091008600b85df0c722bf445c88bf116e223c5898aaf0042346402b90ed04d9015e31c8afd117221fc5ba8d4b02be015c097804f89ce00142ce818906a2019c2eb40498526155a00bc005009e005c14e8065054d005e02781bf03d218e40ee814b0e8622e443f807303e60a8c00b82e51e4d005e00881bf03d218e43a188b7162631142ef88bf111e008464388c10f7622e4431887f047e38d4062850d0052005c189826708e21f5c44d82d9097e1a942338049214a02aa039cd77000a019619d81430171013e002804f053a01945318a6d144a28444889097008e384c10487fa808f1d0c07188b9116e23041598585008d0196027829d00ca29dc4948a1d146218e403080e30d2604bc2bc857d06c62a12032c04f053a019448a8a13144e4344038c96900d70e5c3a180e3117222dc46082b30b0a232458987bb073e358c5fc81390f9610ba032c04f053a14b42ef86390e8622e445f88b7118221fc6a5888f16261eec5ba8e5b004201940af8057025e01ac51590bb20a2029a035c15f0c721d0c45c8d4b00ae1a4c1b1857901c6462a032c04f053a177c31c8743117e223c45b8b131cb622e443f88c9033a2dd46a58a0902020a2c6d1404f809e299c002833b02861fea027c06b000a0cec02782a70f320192035ca71000a0cec0a187d0809f001419d804f150a01960a18c4880c3177c31c8743117221fc236805680b31a4c7d3812e809f18e43a188b910fe2dd46a58d1902be0a2c02b804f0a05015e31c8743117221fc2ef88c9033a22dc0d68f270742119c1cd822103c1013e002833b0d2604bc0338362809b00a40af8d2d13f638fc16883ef1cf2000417b80ba8077284c47e8a1d00d22842008c2dd000b0014008803a808b043c124808e80530fcc1a140278afa06f200dc013048600da009c1ab027e0032008cccf000b0014009801b0c26004418c802704360da420083bf064e1b2436d86e317f60e041f38215004a045c776840f1836027a013c0050022004c065801a8023006c00280131eee09640088f4709ee086a008c0050026006c008808680370014009801b075a002c76d804d004e0c640e584eb06d211a41b28025013e0c9c2f382151a0e092c2898f4300b1009e00d80051e52004a00dc01b0132009c00d8eb8804f006c002832f2066072c01389af1372001419790330396009c4d482c300260c3c0438029008a0414365804f064a222c0fc89a6809f0fec0e3402785860014009874d00a206247b78505159e1774027871c80370014009801b04360a040028013061e009a00dc005061e006c00980278286139a00dc27d002500160028087003619340d4401b80ae07dc00d8469000a002c01283651db604841d682030bce009c125851304d20166463800880af009c810404b8f3e42c2013ce8d0009006e0028edb004e006c025824b061604cc090823b0406002c1b283ad04a6318407f83808097006c81040279e52001200dc031000b001400ad021013100460c48345171a0044039832c802319345fd800d0c5e2bfc28281f109161c5c7b886c3015a03b2002c087000a004400d801509cd006e043864d170e2fec00680d906fe0254706829900fe0c6c273864d202a325407780ad0d861c62008c005010e00442da84e8802b01c43268b87033500463268b8717f6003406c837f115e025480a862f172e0aec7068f490a0e01fc36182df156a0c4464a8130800b00440438005002a07dc10d811700360a741b48469004e1a9c025824b0b36144c2be8081027a1b24463868910a21264107404b8d4e3f34101837d03ee40ec2868089061640bc7e68d5b001a39a43448e4f096a2c7a013c20306fa07dc1b280250af6179c14688cf118e226458982d5038606bc32e823d188a0a242508555087a087c2ad401b802a026400a8203022e086c0028011010e139c095802703ea0d943538fcd03720ffc00d4027911620ac129812b122e01841858381159a190c60783df06ca006c3538fcd037100568108015053a00440138a7703ba27bc51883a7148618fc02b40279d6e) (ReplayFast.packedGroup 6 0x2844fa812f00d63b32016c02d03fa009c810805f23162bf445c88b710fe2324589916f0752010c050812f062a178c302858302d20d22021d16f15fa22e443f845d16ea01a2019c361004e0a740328873008600cc4b440438066010a02ac65500a900ce019902080870004021812f004e3f6c810859d00be11742f18afd0d9601d445c4043800a305c05a80370027010c00984b10f4d01b62ce856e80cb0a2c810404b800a0d5431b8adb12d1009e667802700fe001400083b5204206240148bcf019a06e2013c00500020d44116400189ce009c000804b0a96462c19989c280970004016802700bd00b60258004804f009c0328001005a325c794806c805b00040328027005a152c03b40658002019403d832300e2009a03dcccf01fe009a032c07b00ca44f203dc005004e2f1c5af8001061e101c73385c680cb0194013405b80b6001203bc9c3064227d2036c9b3066e273a013c027199d01ae2cc817a80c3001416186550e9a21e41e2850709ae44345fd816f0ba5016e66582a11d4230e40678b350121015e2d780048093001408e86e5091e16c45e9805700b603542538f0c804f009c024800100bf462c18e84d28093009c000830f009206145c8805d8a823cda025c2092041012681080050412139a017cd5b18fe1c72013c02706c1003600282bb058200bc01b800d1fd6174a01dc00500fa06245c6802f0bb2162401b83c5058201ba017c5a90489009e810800500020c3c0138007192e30640c4879900fe03c406681b905761144227838f078a0f7c02f8d7e804f000418780071f12008600281890e9a21e4010816f084a0f142838d351afd0086002867310f1001e32784e680030d84002873b000204bc010800709e2097404340078042001c139804b004d005e37182471be5001e00380170caa024c0179020804f00840008743007622e2010c0070266005a003c001025e001c27882a70e8622e44648083000204bc00382a709e20c342be8007054e000427887431172232445b887f084e009c097830d0af2408400282a7150a2c4c00b852d0b3a0124500833b004207b41d9805701ae035423c856e80af001419d8309164a14f42028be68043001419e83df0422016a003c001025e005c010829d0076212445c88d70e8609cc003803500ae139c2f190211c82037c80280330a96231c4b58a4313ea20d421784310672084c0648c4a807704bc43f88c9035a30d402e8397143e00ec512405d9422178407b4057800e0e5c01aca1f0c8a2892010c021006a4082006c00506a201bc0c482bb05820634225800d02d616ac07485d30166415201ac001006a005c02b84e680b73db41a0405784ee15f42bc859d1b0500ee2f08ab8806b001400b834f0caa0b0c01a805b00da20cc01e4035800a0b0c00b8655069e00d400283c509ce0624283910d0bb900ce32a8032806b21e45b782e3007a06047e8822a804f04bc72e8315035a04b450a8a110bc2429402b40079416191450840018002001c01a801700ba13c40304007a04200d4000800b053a001c13987431172232468c857d167e462a003c193002d000600380011b0d001e00084f1002e01743a188b9119200d403581ed000e00ec376862f0102009a01dc017000201ac0f6803b000f001419d83b3109e2c9400380d50dde4052035c01700020d4c1bc803b89e2005c01d805d81460a9a01dc743116e2abc5898669002e184c542807b142d00068108017001600d40008693007609cc01080768077001463f86db0caa38345c38c01202a00340588102800300d400b800b007609cc02e8d1910e60004273405d800a005c36d833b00fa34ac84886890d1609340cc88e7214500ee36d8c9e806b01741d682a709e21d0c45c88c9006a198401d8a17150a05cc2788a67054e28ac0c8806a807715e42ce856f1c5e174a01ac3ad00ba0a9c2788743116e22e44648669002e184c01d80350d2606b40de838f0af202240f68085000a0cec1d981c105de025c341809a81130eb402e82a709e21d0c45c88c9006a1a4c0de8579116e19a400b8613010a001419e8405018d00d61d6805d054e13c43a188b70cd2005c3098035010b285c5428aaf16260eb4153807b8112280201dc00500ba005c1d682a709e21d0c45b88b91192023c34981bd0af2136c0428d1900f607b45898a85011a0cec01d83070766035203dc3ad06a601ea047c017075a017401a8d19011b0a9c2788743116e01ee153807b150901768108005002e023404785c904e61d0c45c88c9116e2abc58986db075a19a4309859d018a01743498c7f035a1634170857301ea34646c2809480bb00142e48743116e2abc58988b911920eb400b86690c260554344868b0962346402e85730af2439c12a82e1012b0224518405d8432025402e90b30482044400640958432041c851810a81230014705880503e22d44057906a811f005c81086550db618b480a8e0d18023d8c26a80d2811b013c810408985a20fbc1828293053d00d6002833b006a055408c40878e8622e4464808384ba30a2040c73f16c901ee0468a00806b001419d81551ede182c87190f1000e37840f8800d006a05b407d40778afa0c32039c0f90afe0e540524017802e333a032c00503120d442038295175d01860848742802f0d84023896909ce01cc00b88b90e86012e3cf918a802f)) (q (ReplayFast.packedGroup 6 0x177c1308ecd11b2235c350869f110209ac464829705a60a6c00e85f704a618ec30040198002006c101859d00260d94012857b188a01d446b40158002006c0228003053a0da410182010bbe045c04f83e500460e0431e88d503a200d410a8015049600642cd892b1d821a1446c88dd0d3e160c44680bd0796121c23840198002005401183810006006410040158002006c011838100060da401a82150662080408b829d0406074404f83e5072e14b400a830b0966030c415882d119220dc42588d9167e312c026855905fd0056000801b008a00d410a8201022e080c001836900460e0446a863d013e0f941cb829d0bbe045400a857d04b60bd434288d10daa16843dd8176802b000400d820300060da404f801500460e0401a852d042a0cc41008117053a074431e83e5072e177c26c803b0d260d8c2bc82f5007a1a1201dc01b21d2390201ac0010036008c1c0809f00060a741b48201022e037c01a8033049614c400cc01b008a0004125850b040618f42ef829d022e04541b481d1013e0054334801905ea1a1459f86d50b4a233446788c7082a0ae4189885f05b2137402084a508ce116200cc00100360114101863d0bbe045c08a824b03a223542c383cb003216942d184708033011400d8001040618f42ef8117022a23542c3839b08ee092c28580150cd2358c46c88d70a46220444682b91a86121c16c8019094a073201ac01b00020da4101838103a20f941cb830b036612cc603882b105a1b5441b884b0f62312a019c02d1721008e000809f00060da410182010bbe045c01d821500460c2c0198c5b049500ce000801b000600ec01180e106160da404f8203040207f410a803f022e0f941cb829d0a5a167401982530c76085c01a857905ea00f618086d502ea155a01ac59d00da15cc727876e804700ec89e8001052200ec1018201000607f410a803f06d2027c00a81170a5a00f4011804b009e15e401b82f50d5a00d415f86c90daa1b5c11182190aae079c28e81450841013e2ce806d06c615cc25c810b18fd012e000801b0406080400181fd0076085401f8369013e005408b8ec10d0a1a4c094403f80360114000811706d2027c1f28397053a177c19a857d0a1a096c16c82d705ea1a1446688d10daa1b5c2d088650f7601cc21e847100821fd40938467026a14ac02e80e500a500ee00080990002006c0018369013e0e5c14e82030402177c08b852d04520c2c0f283350b3a094c31d82170066046c2bc82f5167e1b544638557106a054c62540338002006c1858369013e0e5c131868511ae15e441b80c0802b000400d8117004a15ec60d4003802a00041018201000600cc1c0863d022e094c01d8365004a1f54273887d004e050c4448c0f061500ee273804302ca02040138ee70a0a060a019c04300a2139a001c0010132000401983810006143404f82030402177c08b8007061607941f781d304ce0bcc415831f1b72085405b807f005100ce00080990066001c01084e68007000400d8045040608042ef81170076004c1b280250af600fc185804b070218f4607888b111e21fc44a829711b6459c4ad81af036a0694233822f000601ec42f83df0982081a025c001002615ec01283650086080410180510096092c75982528097000400d82030402177c12984d9007a18ec4ad887d11122bac4b381af0392126403b803700d900fe009804300ca00fa01dc001040608042ef811700760c2c0f2804b070218f40e9804f0496142c133888b0c421204129404f8002080c100863d009e0d940128c0f111621fc3ea82528097000408b809f00760c2c1f781e5040608042ef81fd00960d94012857b00ce092c15c850b112e236418b806305e206bc43e8231046a08cc2d184570fe6216c02e84550c05019e000801b008a045c025857b004a0d94019803b03ca0c2c10182010bbe00842ce825309b200f431d8eb100fa0a144ad847f08fa144443e888915d6259c62e81af0392125403b885d006e128c60186068097000401d80990066019c010859d230215ca01dc00100ca00ec091404580020df200dc00103ed004e009804b003500e602180391cd20112040c3fd049201ea000c4e70002333a002c11f0009019e0338004804706dc00240118022008a03ec163000901ee6e8800480df01bc00240799c16001200ec011003901de141800480e33d6c002406b878a0012034c33d0009019619d800480bf0f1c002405d802206c2025c3bd0009010e1da8004806b06ec0024033869e0012016c33f0009009e1a880048003009c03c8000802700dc0094027808e0d844398027053a00b41398043152a1d0c45b8b13117e223c45c88c9000200d42be82ed061a0c541c7869304ca00cc36d8039070e342c0eb9020806745bc43f8b75004e462c22e865d006500d61398027152a1d0c45c88c90002012c01a82ec809709cc0138a950e8622e443f80010af2004c097916f0bc6148c4a94043805a01944398027053a01fc0218005067e40840bf8805019e0a840254043800a0cfc5c88042809707c45f384c28087009c2be8e1300ba42c487a8173124e0c3417683ab117222fc45b8265111e2c4c32e814d21ed004e0098004806b0c541c7801b816a2d8c00d838a802702d4009403387560532016c3610066009c14e8873004e00b431b803512d2012c2be90210a96) (q (ReplayFast.packedGroup 5 0x94c29f901104950016000809900360004002800708d60a7408b800309ce0da418580090afa080412984d900163b340de8b810b3e168446686c9110220b400683650faa254c1c0863718020752006c001000613641298005000e0c2c10086130cd202840f18381036631d4324872b0bf9002e000801b000e001414e81170006139c1b4830b0012080434982c50d2a1b6c05081b30046167c2d081610002006c0038005053a0da418580090afa000c309809f03ca0bd459f81e3119a20b463a400580020264000801b000a001c004857d0a1a139c013803103121364005809d0a56219446681a7071e45e42258879057601fc80481b88017062401380f302fa01fc0dc874d07fa0082002c00104a60344273801b0002001c1628003031e1b6c349803903ca027c03f800b022e0c2c0048029000a03340e48c93214616b2003c00104a6034400d800104020024003801104a615f40018017022e0a740068c150702233444087d506ca003c27340118002001c00182c50022094c27380d1001f00040168079049e016a003c00104a6001c06840098012139a006c001000601c4034805701ae0d2c264400980020264000801b008a0eb4004829d06d2045c10080030516015412984d9061611ac0d9838104f2022c324847b091e12340668c951166066c314800d06ca00942908953022a2214443888310fe1eec4678275055a0a6c18a872d07b215e4015806d09321f22006c00317f60eb400990a31e8a1074106400989ce006c0008015049600241008003004e01841c0825300fe1924006806f0086017c03581e50a0e16242e985ab00b200bc290800e802b139c2ce802703123b9c2eb8507006e01ac160917880130004001806500920262001c0010132006c000801506d2000c1ac809f072e080c00583650bce00941d680090a1a231c00f8316802b000404c80310005001600d857d0a1a062400280150b32175c77385070651005600d804507de009c0c48029016e03346dc81b9105620b415d826708a20e3c0cb4003808e000404c84e70002011400d8003053a0da410182010bbe045c00e83810c7a23540e88115002a14342be8033061606cc2358c070d9215ec36a84d90032168423883cb05360eac466812506010066000801b0032045a011c01b0033098419588d6802b000400a8003053a080c10085df022e0a2c2358018803b000400a8003053a0da410182010bbe045c0fe8229061611ac00c801d0b42167c000801b0402177c12984d90c76085c21e84710fea008c8748efc8047011400d86a1024e0a6c1d588cd066a2204169805d15f5007600d80010afa1434114830b03fa) (ReplayFast.packedGroup 0 0x225008e000400180050dc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h42 h44 h56 h58 h59 h100 h106 h112 h122 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z955,(R Z4073 u56 56),Z955,Z955⟩,Z1564,(R Z2565 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3778,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4162 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,Z2726⟩,⟨⟨(R Z602 u5 5),Z3913,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1356,(R u71 Z2004 71),Z2858⟩,⟨⟨(R u112 Z775 112),(R Z3991 u100 100),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1462,Z2337,(R Z3232 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3566,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z996,Z4092,Z996,Z996⟩,Z1584,(R Z2618 u59 59)⟩,⟨⟨(R u42 Z431 42),Z3817,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u71 Z1153 71),Z1869,Z2771⟩,⟨⟨(R u6 Z641 6),Z3933,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,(R u42 Z2126 42),(R Z2911 u128 128)⟩,⟨⟨Z845,Z4017,Z845,Z845⟩,Z1491,Z2398,(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3602,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,(R Z4111 u100 100),Z1037,Z1037⟩,Z1625,Z2656⟩,⟨⟨Z490,Z3864,Z490,Z490⟩,Z1204,(R u6 Z1912 6),Z2800⟩,⟨⟨(R u70 Z677 70),Z3951,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,(R u44 (R u42 Z2226 42) 44),(R u44 Z3071 44)⟩,⟨⟨Z894,Z4035,Z894,Z894⟩,Z1516,Z2422,Z3373⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3707,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4139,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2694 u100 100)⟩,⟨⟨(R u44 Z534 44),Z3888,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1277,Z1958,Z2836⟩,⟨⟨(R u71 Z720 71),(R Z3971 u56 56),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2299,Z3173⟩,⟨⟨Z925,Z4054,Z925,Z925⟩,Z1535,(R u57 Z2493 57),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z4077,Z974,Z974⟩,Z1569,(R u122 Z2581 122)⟩,⟨⟨(R u1 Z370 1),Z3784,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z612,Z3919,Z612,Z612⟩,(R (R Z1372 u89 89) u123 123),(R Z2060 u100 100),Z2891⟩,⟨⟨(R u112 Z784 112),Z3997,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1478 u125 125),(R u112 Z2357 112),(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨Z1001,Z4097,Z1001,Z1001⟩,Z1589,Z2630⟩,⟨⟨(R u42 Z440 42),Z3833,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1163,Z1880,Z2781⟩,⟨⟨(R u6 Z650 6),Z3937,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R u42 Z2135 42),(R u57 Z2926 57)⟩,⟨⟨Z856,Z4022,Z856,Z856⟩,Z1496,(R u112 Z2409 112),Z3320⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3615,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z4126,Z1045,Z1045⟩,(R Z1635 u128 128),Z2663⟩,⟨⟨Z504,Z3874,Z504,Z504⟩,(R u57 Z1220 57),(R u6 Z1925 6),Z2806⟩,⟨⟨(R u7 Z691 7),(R Z3955 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,(R u44 Z2233 44),(R u57 Z3106 57)⟩,⟨⟨Z898,Z4041,Z898,Z898⟩,Z1520,Z2434,Z3380⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3713,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),Z4150,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2700⟩,⟨⟨Z574,Z3899,Z574,Z574⟩,(R Z1293 u58 58),(R u7 Z1976 7),Z2840⟩,⟨⟨(R u71 Z727 71),Z3975,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1425,Z2306,(R Z3181 u58 58)⟩,⟨⟨Z931,(R Z4059 u56 56),Z931,Z931⟩,Z1541,(R u57 Z2502 57),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z4083,Z983,Z983⟩,Z1573,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z385 1),Z3792,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1130 7),(R Z1794 u100 100),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z619,Z3925,Z619,Z619⟩,Z1376,(R u57 (R u42 Z2074 42) 57),Z2898⟩,⟨⟨(R u1 Z802 1),(R Z4007 u56 56),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1482,Z2365,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3579,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z4101,Z1013,Z1013⟩,Z1610,(R Z2643 u113 113)⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,(R Z1187 u56 56),Z1886,Z2786⟩,⟨⟨(R u70 Z661 70),Z3943,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R Z2196 u59 59),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z866,Z4027,Z866,Z866⟩,Z1502,(R u112 Z2413 112),Z3328⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4130,Z1057,Z1057⟩,(R Z1639 u128 128),Z2677⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,(R u57 Z1229 57),(R u70 Z1941 70),Z2820⟩,⟨⟨(R u7 Z700 7),Z3961,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,(R u44 Z2243 44),(R u57 Z3116 57)⟩,⟨⟨Z905,Z4045,Z905,Z905⟩,Z1526,(R u112 Z2476 112),Z3386⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3737,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),(R Z4154 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1741 u100 100) u106 106),Z2706⟩,⟨⟨(R Z578 u108 108),Z3904,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1322,(R u71 Z1991 71),Z2845⟩,⟨⟨Z735,Z3980,Z735,Z735⟩,Z1440,(R Z2324 u105 105),(R u122 Z3201 122)⟩,⟨⟨Z939,Z4063,Z939,Z939⟩,Z1549,Z2541,Z3488⟩⟩⟩,⟨⟨⟨⟨Z35,Z3550,Z35,Z35⟩,⟨Z987,Z4087,Z987,Z987⟩,Z1579,Z2607⟩,⟨⟨(R u65 Z405 65),Z3806,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1852,Z2760⟩,⟨⟨(R Z628 u69 69),Z3929,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,(R u44 (R u42 Z2118 42) 44),(R Z2907 u128 128)⟩,⟨⟨(R u65 Z821 65),Z4012,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2382,Z3265⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4107 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2649⟩,⟨⟨Z477,Z3859,Z477,Z477⟩,Z1196,Z1895,Z2791⟩,⟨⟨(R u70 Z670 70),Z3947,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1400,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z875,Z4031,Z875,Z875⟩,Z1510,(R u112 Z2418 112),Z3337⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3661,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4135,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1661,Z2684⟩,⟨⟨Z521,Z3883,Z521,Z521⟩,(R u57 Z1235 57),(R u70 Z1949 70),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z706 7),Z3967,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,Z2283,(R u57 Z3123 57)⟩,⟨⟨Z916,Z4049,Z916,Z916⟩,Z1531,(R (R u112 Z2485 112) u128 128),Z3422⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3757,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4158 u56 56),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1745 u100 100) u106 106),Z2713⟩,⟨⟨Z590,Z3909,Z590,Z590⟩,(R Z1346 u59 59),(R u71 Z1999 71),Z2850⟩,⟨⟨(R Z761 u48 48),Z3985,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1453,Z2329,Z3211⟩,⟨⟨Z949,Z4068,Z949,Z949⟩,Z1555,Z2554,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3510,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z958,Z4074,Z958,Z958⟩,Z1565,(R Z2566 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3780,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),(R Z4163 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1758,Z2729⟩,⟨⟨Z607,Z3914,Z607,Z607⟩,Z1365,Z2005,Z2886⟩,⟨⟨Z777,(R Z3992 u100 100),Z777,Z777⟩,Z1468,Z2339,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3568,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z4093,Z998,Z998⟩,Z1585,(R Z2619 u59 59)⟩,⟨⟨Z433,Z3823,Z433,Z433⟩,(R u71 Z1155 71),(R Z1874 u5 5),(R Z2776 u56 56)⟩,⟨⟨(R u6 Z642 6),Z3934,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u44 (R u42 Z2128 42) 44),(R u57 Z2923 57)⟩,⟨⟨Z847,Z4018,Z847,Z847⟩,Z1492,Z2399,Z3317⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3610,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,(R Z4112 u100 100),Z1039,Z1039⟩,Z1627,Z2657⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,Z1207,(R u6 Z1915 6),Z2801⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1406,(R u44 (R u42 Z2227 42) 44),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z895,(R Z4036 u100 100),Z895,Z895⟩,Z1517,Z2424,Z3375⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3708,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R Z2696 u100 100)⟩,⟨⟨(R u44 Z540 44),Z3896,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1283,(R u7 Z1971 7),Z2837⟩,⟨⟨(R u71 Z721 71),(R Z3972 u56 56),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1422,Z2301,Z3178⟩,⟨⟨Z926,Z4056,Z926,Z926⟩,Z1537,(R u57 Z2496 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,(R Z4078 u100 100),Z975,Z975⟩,Z1570,(R u122 Z2582 122)⟩,⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4167,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1784,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,(R Z1373 u123 123),(R u57 (R u42 Z2067 42) 57),Z2892⟩,⟨⟨Z786,Z4001,Z786,Z786⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2358 112),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,(R Z4098 u56 56),Z1002,Z1002⟩,Z1601,Z2639⟩,⟨⟨Z442,Z3835,Z442,Z442⟩,Z1168,Z1881,Z2782⟩,⟨⟨(R u6 Z651 6),Z3938,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R (R u42 Z2142 42) u58 58),(R u57 Z2927 57)⟩,⟨⟨Z858,Z4023,Z858,Z858⟩,Z1497,(R u112 Z2410 112),Z3321⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3616,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z4127,Z1048,Z1048⟩,(R Z1636 u128 128),Z2667⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z2817⟩,⟨⟨(R u7 Z694 7),(R Z3956 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1410,(R u44 (R u42 Z2237 42) 44),(R u57 Z3110 57)⟩,⟨⟨Z900,Z4042,Z900,Z900⟩,Z1522,(R u112 Z2463 112),Z3382⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3719,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4151,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u42 Z1707 42),Z2701⟩,⟨⟨(R Z575 u108 108),Z3901,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1294 u58 58),(R u7 Z1977 7),Z2841⟩,⟨⟨(R u71 Z729 71),Z3976,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,Z2311,Z3182⟩,⟨⟨Z933,Z4060,Z933,Z933⟩,Z1543,(R u57 Z2503 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4084,Z984,Z984⟩,Z1575,Z2594⟩,⟨⟨(R u1 Z386 1),Z3801,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1139 71),(R Z1795 u100 100),Z2753⟩,⟨⟨Z622,Z3926,Z622,Z622⟩,Z1377,(R u57 Z2076 57),Z2901⟩,⟨⟨(R u1 Z804 1),Z4009,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1483,(R u112 Z2369 112),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3581,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,(R Z4103 u100 100),Z1019,Z1019⟩,Z1612,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z459,Z3841,Z459,Z459⟩,Z1191,Z1889,Z2787⟩,⟨⟨(R u70 Z664 70),Z3944,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,Z2214,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z868,(R Z4028 u56 56),Z868,Z868⟩,Z1505,(R u112 Z2414 112),Z3331⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3623,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z4131,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1640,Z2678⟩,⟨⟨Z513,Z3880,Z513,Z513⟩,(R u57 Z1231 57),(R u70 Z1944 70),Z2821⟩,⟨⟨(R u7 Z701 7),Z3962,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,Z2276,(R u57 Z3117 57)⟩,⟨⟨Z907,Z4046,Z907,Z907⟩,Z1528,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3739,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4155,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1742 u100 100),Z2707⟩,⟨⟨(R Z579 u108 108),Z3906,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1336,(R u71 Z1993 71),Z2846⟩,⟨⟨Z739,Z3981,Z739,Z739⟩,Z1450,(R (R Z2325 u105 105) u125 125),(R u122 Z3202 122)⟩,⟨⟨Z942,Z4064,Z942,Z942⟩,Z1550,Z2545,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3559,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z991,Z4088,Z991,Z991⟩,Z1581,Z2613⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3810,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),Z1855,Z2761⟩,⟨⟨Z633,Z3930,Z633,Z633⟩,Z1381,(R u44 (R u42 Z2121 42) 44),Z2908⟩,⟨⟨(R u65 Z824 65),Z4013,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2394,Z3268⟩⟩,⟨⟨⟨Z161,Z3595,Z161,Z161⟩,⟨Z1032,(R Z4108 u100 100),Z1032,Z1032⟩,Z1618,Z2650⟩,⟨⟨Z480,Z3860,Z480,Z480⟩,Z1198,(R Z1900 u69 69),Z2792⟩,⟨⟨(R u70 Z673 70),Z3948,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1402,(R (R Z2221 u108 108) u123 123),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z882,Z4032,Z882,Z882⟩,Z1511,Z2419,Z3339⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3663,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),(R Z4136 u56 56),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2686⟩,⟨⟨Z522,Z3884,Z522,Z522⟩,Z1237,(R u70 Z1950 70),Z2833⟩,⟨⟨Z709,Z3968,Z709,Z709⟩,Z1418,Z2287,(R u57 Z3124 57)⟩,⟨⟨Z919,Z4050,Z919,Z919⟩,Z1532,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3425⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3763,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4159,Z1105,Z1105⟩,Z1746,Z2716⟩,⟨⟨Z596,Z3910,Z596,Z596⟩,(R Z1347 u59 59),(R u71 Z2000 71),Z2855⟩,⟨⟨(R u112 Z769 112),Z3986,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1454,(R u42 Z2334 42),Z3220⟩,⟨⟨Z950,Z4070,Z950,Z950⟩,Z1561,Z2560,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,Z4075,Z964,Z964⟩,Z1566,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3782,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),(R Z4164 u56 56),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,Z2736⟩,⟨⟨Z609,(R Z3915 u100 100),Z609,Z609⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2045 112),Z2888⟩,⟨⟨(R u112 Z778 112),Z3995,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2346 42),(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3569,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,Z4095,Z999,Z999⟩,Z1586,(R Z2620 u59 59)⟩,⟨⟨(R u42 Z434 42),Z3824,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1156 71),(R Z1876 u5 5),(R Z2777 u56 56)⟩,⟨⟨(R u6 Z644 6),Z3935,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R u44 (R u42 Z2130 42) 44),(R u57 Z2924 57)⟩,⟨⟨Z849,Z4019,Z849,Z849⟩,Z1493,Z2401,Z3318⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3613,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4123,Z1041,Z1041⟩,Z1630,Z2661⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,Z1210,(R u6 Z1923 6),Z2804⟩,⟨⟨Z686,Z3953,Z686,Z686⟩,Z1407,(R u44 Z2231 44),(R u122 Z3093 122)⟩,⟨⟨Z896,Z4038,Z896,Z896⟩,Z1518,Z2425,Z3376⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3710,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,(R Z2697 u100 100)⟩,⟨⟨(R u44 Z543 44),Z3897,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1291 u58 58),(R u7 Z1973 7),Z2838⟩,⟨⟨(R u71 Z723 71),Z3973,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1423,Z2302,(R Z3179 u58 58)⟩,⟨⟨Z928,Z4057,Z928,Z928⟩,Z1538,(R u57 Z2497 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z4080,Z977,Z977⟩,Z1571,Z2583⟩,⟨⟨(R u1 Z379 1),Z3787,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1786,(R Z2750 u125 125)⟩,⟨⟨Z616,Z3921,Z616,Z616⟩,(R (R Z1374 u89 89) u123 123),(R u57 (R u42 Z2070 42) 57),Z2895⟩,⟨⟨(R u1 Z795 1),Z4003,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2359 112),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z4099,Z1003,Z1003⟩,Z1608,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z448,Z3837,Z448,Z448⟩,Z1174,Z1883,Z2783⟩,⟨⟨(R u6 Z653 6),Z3939,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,Z2170,(R u57 Z2928 57)⟩,⟨⟨Z860,Z4025,Z860,Z860⟩,Z1499,(R u112 Z2411 112),Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3617,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),(R Z4128 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1637 u128 128),Z2674⟩,⟨⟨Z507,Z3876,Z507,Z507⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z2818⟩,⟨⟨(R u7 Z695 7),Z3959,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,(R u44 (R u42 Z2238 42) 44),(R u57 Z3111 57)⟩,⟨⟨Z902,Z4043,Z902,Z902⟩,Z1523,(R u112 Z2465 112),Z3384⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3733,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),Z4152,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u42 Z1710 42),Z2703⟩,⟨⟨(R Z576 u108 108),Z3902,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1295 u58 58),(R u7 Z1978 7),Z2843⟩,⟨⟨(R u71 Z730 71),Z3978,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2317,(R Z3183 u58 58)⟩,⟨⟨Z935,Z4061,Z935,Z935⟩,Z1544,(R u57 Z2505 57),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z4085,Z985,Z985⟩,Z1576,Z2595⟩,⟨⟨(R u65 Z396 65),Z3803,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R Z1797 u100 100),Z2758⟩,⟨⟨Z625,Z3927,Z625,Z625⟩,Z1378,(R u57 Z2081 57),Z2904⟩,⟨⟨(R u1 Z806 1),Z4010,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1484,(R u112 Z2371 112),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,(R Z4104 u100 100),Z1022,Z1022⟩,Z1613,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z472 u106 106),Z3854,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1193,Z1890,Z2788⟩,⟨⟨(R u70 Z667 70),Z3945,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z872,Z4029,Z872,Z872⟩,Z1508,(R u112 Z2415 112),Z3333⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3627,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1063 6),Z4133,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),Z2680⟩,⟨⟨Z516,Z3881,Z516,Z516⟩,(R u57 Z1232 57),(R u70 Z1946 70),Z2823⟩,⟨⟨(R u7 Z703 7),Z3965,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,Z2278,(R u57 Z3118 57)⟩,⟨⟨Z909,Z4047,Z909,Z909⟩,Z1529,(R u112 (R Z2483 u108 108) 112),Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3754,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4156,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1743 u100 100) u106 106),Z2710⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,(R Z1344 u59 59),(R u71 Z1994 71),Z2847⟩,⟨⟨Z745,Z3983,Z745,Z745⟩,Z1451,(R (R Z2327 u105 105) u125 125),(R u122 Z3203 122)⟩,⟨⟨Z945,(R Z4065 u100 100),Z945,Z945⟩,Z1552,Z2547,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3563,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z992,Z4089,Z992,Z992⟩,Z1582,(R Z2615 u59 59)⟩,⟨⟨Z421,Z3811,Z421,Z421⟩,(R u71 Z1150 71),Z1860,Z2762⟩,⟨⟨(R u6 Z635 6),(R Z3931 u56 56),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1382,(R u42 Z2122 42),(R Z2909 u128 128)⟩,⟨⟨(R u65 Z830 65),Z4015,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,Z2395,Z3271⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3596,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1034,(R (R Z4109 u56 56) u100 100),Z1034,Z1034⟩,Z1621,Z2651⟩,⟨⟨Z481,Z3861,Z481,Z481⟩,Z1200,(R Z1901 u69 69),Z2793⟩,⟨⟨(R u70 Z674 70),Z3949,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1403,(R (R Z2222 u105 105) u123 123),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z884,Z4033,Z884,Z884⟩,Z1512,Z2420,Z3341⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3665,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),Z4137,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2688⟩,⟨⟨Z526,Z3886,Z526,Z526⟩,Z1269,(R u70 Z1951 70),Z2834⟩,⟨⟨(R u71 Z714 71),Z3969,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,Z2289,Z3158⟩,⟨⟨Z921,(R Z4051 u100 100),Z921,Z921⟩,Z1533,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3427⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3775,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4160,Z1110,Z1110⟩,Z1749,Z2721⟩,⟨⟨Z599,Z3911,Z599,Z599⟩,(R Z1348 u59 59),(R u71 Z2002 71),Z2856⟩,⟨⟨Z771,Z3987,Z771,Z771⟩,Z1456,(R u42 Z2335 42),Z3221⟩,⟨⟨Z951,Z4071,Z951,Z951⟩,Z1562,(R Z2562 u58 58),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z4076,Z973,Z973⟩,Z1567,(R u122 Z2578 122)⟩,⟨⟨Z368,Z3783,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,Z2742⟩,⟨⟨Z610,(R Z3916 u100 100),Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2051 112),Z2889⟩,⟨⟨(R u112 Z781 112),Z3996,(R u112 Z781 112),(R u112 Z781 112)⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2348 42),(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3570,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z4096,Z1000,Z1000⟩,Z1587,Z2627⟩,⟨⟨(R u42 Z437 42),Z3830,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1158,Z1879,Z2780⟩,⟨⟨(R u6 Z648 6),Z3936,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R u44 (R u42 Z2132 42) 44),(R u57 Z2925 57)⟩,⟨⟨Z854,(R Z4020 u100 100),Z854,Z854⟩,Z1494,(R Z2404 u48 48),Z3319⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3614,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4125,Z1043,Z1043⟩,Z1634,Z2662⟩,⟨⟨Z503,Z3873,Z503,Z503⟩,Z1212,(R u6 Z1924 6),Z2805⟩,⟨⟨(R u7 Z688 7),Z3954,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1408,(R u44 Z2232 44),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z897,Z4039,Z897,Z897⟩,Z1519,Z2427,Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3712,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),(R Z4149 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u42 Z1701 42),(R Z2699 u100 100)⟩,⟨⟨Z559,Z3898,Z559,Z559⟩,(R Z1292 u58 58),(R u7 Z1974 7),Z2839⟩,⟨⟨(R u71 Z726 71),Z3974,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1424,Z2304,(R Z3180 u58 58)⟩,⟨⟨Z929,Z4058,Z929,Z929⟩,Z1539,(R u57 Z2499 57),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4081,Z982,Z982⟩,Z1572,(R u122 Z2585 122)⟩,⟨⟨(R u1 Z383 1),Z3789,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),Z1789,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,Z1375,(R u57 (R u42 Z2072 42) 57),Z2897⟩,⟨⟨(R u1 Z798 1),Z4005,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,Z2363,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3577,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4100,Z1004,Z1004⟩,Z1609,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z450,Z3839,Z450,Z450⟩,(R Z1186 u56 56),Z1884,Z2785⟩,⟨⟨Z656,Z3941,Z656,Z656⟩,Z1391,(R u44 Z2177 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z863,Z4026,Z863,Z863⟩,Z1500,(R u112 Z2412 112),Z3327⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3619,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4129,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1638 u128 128),Z2675⟩,⟨⟨Z510,Z3877,Z510,Z510⟩,(R u57 Z1226 57),(R u70 Z1940 70),Z2819⟩,⟨⟨(R u7 Z697 7),Z3960,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,(R u44 (R u42 Z2239 42) 44),(R u57 Z3112 57)⟩,⟨⟨Z903,(R Z4044 u56 56),Z903,Z903⟩,Z1525,(R u112 Z2470 112),Z3385⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3735,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4153,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2704⟩,⟨⟨(R Z577 u108 108),Z3903,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1316 u89 89),(R u71 Z1988 71),Z2844⟩,⟨⟨(R u71 Z732 71),Z3979,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1433,(R (R Z2323 u105 105) u125 125),(R Z3184 u58 58)⟩,⟨⟨Z937,Z4062,Z937,Z937⟩,Z1547,(R u57 Z2506 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3548,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z986,(R Z4086 u56 56),Z986,Z986⟩,Z1578,Z2601⟩,⟨⟨(R u65 Z399 65),Z3805,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R u44 Z1813 44),Z2759⟩,⟨⟨(R Z627 u69 69),Z3928,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,(R u57 Z2083 57),(R Z2906 u128 128)⟩,⟨⟨(R u1 Z811 1),Z4011,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R Z2380 u106 106),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4106 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2647⟩,⟨⟨Z474,Z3858,Z474,Z474⟩,Z1194,Z1892,Z2790⟩,⟨⟨(R u70 Z668 70),Z3946,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z873,Z4030,Z873,Z873⟩,Z1509,(R u112 Z2416 112),Z3335⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3629,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),Z4134,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1659 1),Z2682⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,(R u57 Z1234 57),(R u70 Z1947 70),Z2824⟩,⟨⟨(R u7 Z704 7),Z3966,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,Z2280,(R u57 Z3122 57)⟩,⟨⟨Z913,Z4048,Z913,Z913⟩,Z1530,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3412⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4157,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u106 106),Z2712⟩,⟨⟨Z586,Z3908,Z586,Z586⟩,(R Z1345 u59 59),(R u71 Z1997 71),Z2849⟩,⟨⟨Z751,Z3984,Z751,Z751⟩,Z1452,(R (R Z2328 u105 105) u125 125),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z947,Z4067,Z947,Z947⟩,Z1553,Z2548,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3564,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z995,(R Z4090 u100 100),Z995,Z995⟩,Z1583,(R Z2616 u59 59)⟩,⟨⟨Z424,Z3816,Z424,Z424⟩,(R u71 Z1152 71),Z1866,Z2770⟩,⟨⟨(R u6 Z638 6),(R Z3932 u56 56),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,(R u42 Z2124 42),(R Z2910 u128 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4016,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,Z2396,Z3277⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3598,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1035,(R Z4110 u100 100),Z1035,Z1035⟩,Z1624,Z2655⟩,⟨⟨Z484,Z3862,Z484,Z484⟩,Z1202,Z1905,Z2794⟩,⟨⟨(R u70 Z676 70),Z3950,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,(R u44 (R u42 Z2225 42) 44),Z3052⟩,⟨⟨Z892,Z4034,Z892,Z892⟩,Z1513,Z2421,Z3372⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3670,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4138,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2691⟩,⟨⟨Z527,Z3887,Z527,Z527⟩,Z1275,Z1952,Z2835⟩,⟨⟨(R u71 Z717 71),Z3970,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,Z2297,Z3172⟩,⟨⟨Z924,Z4053,Z924,Z924⟩,Z1534,(R u57 Z2490 57),Z3441⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3776,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z4161,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1752,Z2722⟩,⟨⟨(R Z601 u5 5),Z3912,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1353,(R u71 Z2003 71),Z2857⟩,⟨⟨(R u112 Z772 112),Z3989,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1457,(R u42 Z2336 42),Z3231⟩,⟨⟨Z952,Z4072,Z952,Z952⟩,Z1563,(R Z2563 u58 58),Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
