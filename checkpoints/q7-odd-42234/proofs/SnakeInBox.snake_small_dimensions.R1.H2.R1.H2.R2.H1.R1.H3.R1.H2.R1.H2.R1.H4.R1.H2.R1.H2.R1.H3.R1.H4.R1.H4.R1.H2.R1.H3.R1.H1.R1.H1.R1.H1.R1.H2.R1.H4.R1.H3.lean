import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2473542 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 508967238280806448) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 15704662122) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405495) (lf 53332287348809)) (node (node (lf 1302663) (lf 141304224751841) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 14631305280) (lf 4094009387) (lf 4094009387)) (lf 97926681115943859833552900) (lf 1826911)) (node (node (lf 14563860629) (lf 3227961) (lf 14563860629) (lf 14563860629)) (lf 3691405331) (lf 8560262142083443769540) (lf 59380406698020)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 12953526453) (lf 101553901283135817486237712) (lf 68727060930667))) (node (node (node (lf 73733) (lf 132506789224625) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 125355600674856) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292768064666468384) (lf 16711885015)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 1008928926708973726)) (node (node (lf 972878684649324680) (lf 3342675) (lf 972878684649324680) (lf 972878684649324680)) (lf 103915996881045) (lf 981897982156300482) (lf 60480052543526)) (node (node (lf 8265006124671624773776) (lf 12886007872) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 279255615845777434) (lf 5704933443) (lf 132507057873101))) (node (node (node (lf 1630343) (lf 8120893496) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 128654940913716) (lf 128104447402149) (lf 128104447402149)) (lf 106115557105825) (lf 14698504347)) (node (node (lf 10182981046450943836164) (lf 3211535) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 123710025179345)) (node (node (lf 4093878299) (lf 1187845) (lf 4093878299) (lf 4093878299)) (lf 101717107859607) (lf 14832771277) (lf 128108608659657)) (node (node (lf 29139809902627) (lf 15704580202) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 414377900465750036) (lf 8855504637150434525356))) (node (node (node (lf 1679493) (lf 1794235) (lf 1679493) (lf 1679493)) (node (lf 32438747504683) (lf 138550679928886) (lf 32438747504683) (lf 32438747504683)) (lf 6644359235) (lf 121510733455565)) (node (node (lf 47832447049751) (lf 3277089) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607919) (lf 126459138850916) (lf 132504104607919) (lf 132504104607919)) (lf 396360752573235208) (lf 9445746396616225063072)) (node (node (lf 14832607389) (lf 14228168788) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 13893198023) (lf 132506789159081)) (node (node (lf 99517413531813) (lf 12886089792) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 396364601467912214) (lf 7449927727)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 16644186232) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 66526963769429)) (node (node (lf 1695903) (lf 141304224555201) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 128655746220096) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 6510338127)) (node (node (lf 14564139159) (lf 3178821) (lf 14564139159) (lf 14564139159)) (lf 31339638579237) (lf 8560262142083443769480) (lf 130307766132933)) (node (node (lf 53330676293663) (lf 1187847) (lf 53330676293663) (lf 53330676293663)) (lf 16711622837) (lf 132505178595529) (lf 59930565189677))) (node (node (node (lf 1122437) (lf 9445818464107209818288) (lf 1122437) (lf 1122437)) (node (lf 31338833174565) (lf 136350717116456) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421873) (lf 136903762026697)) (node (node (lf 5570207763) (lf 3293443) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 123159530176596) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 1843297)) (node (node (lf 1270031589472165906) (lf 3318163) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103366241058964) (lf 5167996997) (lf 495452590436827174)) (node (node (lf 3422855203) (lf 14228185172) (lf 3422855203) (lf 3422855203)) (lf 35738222026797) (lf 12470386349580669698066) (lf 130307900350637))) (node (node (node (lf 7379454313395251101828) (lf 136904835801273) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 102266795671606) (lf 128104447402121) (lf 128104447402121)) (lf 141300197630113) (lf 68725987057749)) (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688749) (lf 15302606948) (lf 62125695688749) (lf 62125695688749)) (lf 7896134315035445444742) (lf 141302345490593)) (node (node (lf 6241394717) (lf 11275378728) (lf 6241394717) (lf 6241394717)) (lf 101167352037526) (lf 15906611405) (lf 132506789404841)) (node (node (lf 55528357437477) (lf 16644104312) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 121510330671253) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 8389492828) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 117660227125306) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 139103322218709)) (node (node (lf 14429642899) (lf 3211559) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607913) (lf 138553766936676) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147973) (lf 6778806307)) (node (node (lf 2214846487) (lf 1785989) (lf 2214846487) (lf 2214846487)) (lf 11511308769138242388008) (lf 16040714439) (lf 8855486620552901755048)) (node (node (lf 6641602578041397330052) (lf 14228267092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808193998979228) (lf 122610110881943) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 132507191877809) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (lf 864796144299327646) (lf 119311441764553)) (node (node (lf 139273) (lf 141303419248833) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 116561655005256) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 12416360585) (lf 3227975) (lf 12416360585) (lf 12416360585)) (lf 33538930286613) (lf 113813212455107) (lf 129757943210180)) (node (node (lf 10805829789) (lf 11275395112) (lf 10805829789) (lf 10805829789)) (lf 16711622825) (lf 132506252353741) (lf 62129722662989))) (node (node (node (lf 1105927) (lf 811059) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 105565196386356) (lf 31338833158153) (lf 31338833158153)) (lf 106115691389089) (lf 15101272265)) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 131955623329876) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 53332555735073)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (lf 31339772796951) (lf 7315529805) (lf 131407143297191)) (node (node (lf 6644097059) (lf 1785991) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 51132995625029) (lf 132507057823949))) (node (node (node (lf 368669) (lf 136904768684216) (lf 368669) (lf 368669)) (node (lf 128104984289417) (lf 117659958689846) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595480224) (lf 68725718556749)) (node (node (lf 14295474325) (lf 3211543) (lf 14295474325) (lf 14295474325)) (node (lf 35737416605737) (lf 16644784248) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 141302345474209)) (node (node (lf 10805813403) (lf 12214902838) (lf 10805813403) (lf 10805813403)) (lf 35737953558581) (lf 5436465223) (lf 136905372803301)) (node (node (lf 88255274378863047984037892) (lf 11275477032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 120960574849172) (lf 7584211047))) (node (node (node (lf 253959) (lf 68726725247036) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 126456320278586) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 100615985488019) (lf 3244331) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497287824) (lf 138553901154406) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 114912455614601) (lf 7181459523)) (node (node (lf 6375596055) (lf 15301910628) (lf 6375596055) (lf 6375596055)) (lf 136901614297269) (lf 53331750412361) (lf 1925227)) (node (node (lf 8412526040113757855876) (lf 1786001) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592315) (lf 122060287959190) (lf 1080995317913796814)))) (node (node (node (node (lf 1597587) (lf 141303419347121) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 116559507521576) (lf 127005875364007) (lf 127005875364007)) (lf 35738222010417) (lf 136904298930391)) (node (node (lf 1187977) (lf 1157563658807279808) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 125357748158536) (lf 15906250925) (lf 15906250925)) (lf 8412634141899923931268) (lf 123710025162911)) (node (node (lf 14564139169) (lf 3342667) (lf 14564139169) (lf 14564139169)) (lf 252230719546621972) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 12953329821) (lf 12214919222) (lf 12953329821) (lf 12953329821)) (lf 279256166205636650) (lf 8855446076609906966672) (lf 68726792429645))) (node (node (node (lf 581639) (lf 991320) (lf 581639) (lf 581639)) (node (lf 252227970163589128) (lf 14631206964) (lf 252227970163589128) (lf 252227970163589128)) (lf 141300197744801) (lf 14967087323)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 123159664394326) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 436900846807679008)) (node (node (lf 837756402579759250) (lf 57349) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913847318) (lf 14027432139) (lf 127558852591782)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 51133264076821) (lf 139104127590605))) (node (node (node (lf 1417361) (lf 2072795) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 126456051843126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 123709890978005)) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 128657893703776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933703852103) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 12885991488) (lf 12684894365) (lf 12684894365)) (lf 66524816023607) (lf 14027448523) (lf 136904835899561)) (node (node (lf 125905424130211) (lf 12215001142) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 48934106488855) (lf 7449960551))) (node (node (node (lf 9961593105864873607174) (lf 141304224653501) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944578930204834) (lf 138550948364346) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042054213) (lf 9298167940976811344028)) (node (node (lf 7896026205551422750854) (lf 3211569) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187619) (lf 136355548954736) (lf 3557187619) (lf 3557187619)) (lf 128107132035269) (lf 59930162520133)) (node (node (lf 14966595743) (lf 15704563818) (lf 14966595743) (lf 14966595743)) (lf 12416639145) (lf 62127843418185) (lf 16040960235)) (node (node (lf 30239724216359) (lf 15302008932) (lf 30239724216359) (lf 30239724216359)) (lf 4228341807) (lf 1777753) (lf 1076488969238724782))))) (node (node (node (node (node (lf 286739) (lf 62129789599792) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 16107044881) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405487) (lf 66526963769431)) (node (node (lf 1433735) (lf 141304224751809) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 123158187999296) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 53332690001999)) (node (node (lf 12416458903) (lf 3277113) (lf 12416458903) (lf 12416458903)) (lf 3959840803) (lf 7969930299079227113608) (lf 55531914428452)) (node (node (lf 14966841503) (lf 16912449541) (lf 14966841503) (lf 14966841503)) (lf 136902151184565) (lf 114912858317001) (lf 62129722712141))) (node (node (node (lf 172037) (lf 9445818464107210014928) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 126455112319016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064398032928) (lf 123709622493385)) (node (node (lf 1543675923) (lf 3227907) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 138551887888456) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 1008928926708908190)) (node (node (lf 972878685320429704) (lf 3195229) (lf 972878685320429704) (lf 972878685320429704)) (lf 103366442524836) (lf 1053955576194228418) (lf 495452590436827174)) (node (node (lf 1335331) (lf 13422362631) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 5704933395) (lf 132507057873069))) (node (node (node (lf 9740061023700435124228) (lf 141303956185305) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222823) (lf 131953475846196) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728433) (lf 999920078253801626)) (node (node (lf 10537312403) (lf 3244303) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 136353804124246) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 141302345490649)) (node (node (lf 6241361947) (lf 1089553) (lf 6241361947) (lf 6241361947)) (lf 105015642742935) (lf 15906513101) (lf 128108608659625)) (node (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 414379549934518292) (lf 9298240007368015970476))) (node (node (node (lf 1417373) (lf 138554170359994) (lf 1417373) (lf 1417373)) (node (lf 58827026554915) (lf 105565599039546) (lf 58827026554915) (lf 58827026554915)) (lf 5570650179) (lf 139103053766869)) (node (node (lf 10256632915856606773254) (lf 3227941) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751766697) (lf 128658162139236) (lf 106114751766697) (lf 106114751766697)) (lf 396360752573218824) (lf 6913040483)) (node (node (lf 8117414157133615939732) (lf 14362001413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023593) (lf 14966972619) (lf 136904835670185)) (node (node (lf 125905692598437) (lf 13422362641) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 423386749323493398) (lf 132507192090855)))) (node (node (node (node (lf 1204357) (lf 132507192107185) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 66526426865737)) (node (node (lf 1695919) (lf 141303956250849) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 131954281152576) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 6510338079)) (node (node (lf 10805747849) (lf 3227973) (lf 10805747849) (lf 10805747849)) (lf 33538661834773) (lf 8560262142083443753096) (lf 130307766132901)) (node (node (lf 53330676293661) (lf 1105937) (lf 53330676293661) (lf 53330676293661)) (lf 12953526441) (lf 132506252353743) (lf 68726792478797))) (node (node (node (lf 1220741) (lf 9445818464106941382832) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 138549740404776) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421857) (lf 14564368585)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 125358553464916) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 87421711769747) (lf 3162467) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 6241755211) (lf 131407277777095)) (node (node (lf 6644080675) (lf 14362001415) (lf 6644080675) (lf 6644080675)) (lf 35738222026781) (lf 1744981) (lf 139104127639757))) (node (node (node (lf 237585) (lf 140754200363224) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 105565330604086) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 53332555767837)) (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 15436824678) (lf 35737416622121) (lf 35737416622121)) (lf 8486430125394151096454) (lf 141302345474265)) (node (node (lf 4093878293) (lf 12080021509) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 55528894308389) (lf 16912449543) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 120960776315076) (lf 62129856929895))) (node (node (node (lf 253969) (lf 8389492796) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 14631256122) (lf 96218878664867) (lf 96218878664867)) (lf 111063963566275) (lf 123709890928797)) (node (node (lf 12282224791) (lf 3227943) (lf 12282224791) (lf 12282224791)) (node (lf 7084346957107568115856) (lf 128658296356966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 110514274869385) (lf 7181492323)) (node (node (lf 2080595991) (lf 15033171973) (lf 2080595991) (lf 2080595991)) (lf 106115288719541) (lf 16040845519) (lf 9150634525732254580904)) (node (node (lf 8412490009117514285188) (lf 14362001425) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 119311441649815) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 141303419347177) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 102265856147496) (lf 100617059360931) (lf 100617059360931)) (lf 864796144299262110) (lf 136903762043093)) (node (node (lf 270353) (lf 1157563659344281824) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 117661166649416) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 14563844233) (lf 3342663) (lf 14563844233) (lf 14563844233)) (lf 31339638464533) (lf 120410416455883) (lf 129757943210148)) (node (node (lf 12953329823) (lf 12080021511) (lf 12953329823) (lf 12953329823)) (lf 9150449853405433594024) (lf 132506252353737) (lf 62129722662957))) (node (node (node (lf 73735) (lf 679987) (lf 73735) (lf 73735)) (node (lf 2066251531580122365960) (lf 109963242962996) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197744825) (lf 16711950553)) (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 436900847076180048)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913945638) (lf 6241755205) (lf 130857454854342)) (node (node (lf 6644129827) (lf 15033171975) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 51132995624981) (lf 132507057823917))) (node (node (node (lf 630829) (lf 1153058409375531192) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 14631223350) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 68725718556701)) (node (node (lf 14295670933) (lf 3277079) (lf 14295670933) (lf 14295670933)) (node (lf 62125695672361) (lf 16913219708) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453701) (lf 141302345441489)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 31339772813353) (lf 6376005711) (lf 132506789388489)) (node (node (lf 88255274414894044026257412) (lf 12080021521) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557138605) (lf 990910679573102740) (lf 62129856897103))) (node (node (node (lf 385055) (lf 17249050845) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 118208171532435) (lf 3260715) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855301943827363070096) (lf 131957099724906) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906183) (lf 7181459491)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 106115288719529) (lf 62127843434569) (lf 59930565173291)) (node (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 118761685827734) (lf 1080995317913796782)))) (node (node (node (node (lf 1597603) (lf 132507057660081) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 117659019165736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35737953509409) (lf 15101272279)) (node (node (lf 1319057) (lf 3162371) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 126457259802696) (lf 12684992677) (lf 12684992677)) (lf 8412670170696942895236) (lf 122610245099727)) (node (node (lf 828750302433935496) (lf 3211601) (lf 828750302433935496) (lf 828750302433935496)) (lf 270245118056103956) (lf 120410416439491) (lf 1892455)) (node (node (lf 15100813469) (lf 12482723847) (lf 15100813469) (lf 15100813469)) (lf 279256166205636634) (lf 8855446076609906933904) (lf 68726792429613))) (node (node (node (lf 1122439) (lf 991288) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 123157382692916) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171377) (lf 14832853195)) (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 436899747296051232)) (node (node (lf 981871590655615122) (lf 1105925) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253416822489110) (lf 13758980293) (lf 130857387475110)) (node (node (lf 11476983971) (lf 15435874311) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 414379549934633028) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 2072763) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 128655075131446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 123709890977997)) (node (node (lf 30238650327059) (lf 3277083) (lf 30238650327059) (lf 30238650327059)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (lf 396360752573235268) (lf 9445746397716005191840)) (node (node (lf 14832378013) (lf 13422362629) (lf 14832378013) (lf 14832378013)) (lf 66524279136297) (lf 14027448519) (lf 128108474212521)) (node (node (lf 99517413499043) (lf 12482723857) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 47834326425623) (lf 7449960527))) (node (node (node (lf 1302673) (lf 1153060608667254972) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 109964048269376) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 9298167940976811278492)) (node (node (lf 10805764245) (lf 3244337) (lf 10805764245) (lf 10805764245)) (node (lf 3557187603) (lf 138554572243056) (lf 3557187603) (lf 3557187603)) (lf 128107668906181) (lf 59930162520101)) (node (node (lf 10671579287) (lf 16107044869) (lf 10671579287) (lf 10671579287)) (lf 136901614297257) (lf 62128917192781) (lf 1071986469458493610)) (node (node (lf 56628003282983) (lf 15435874321) (lf 56628003282983) (lf 56628003282983)) (lf 4228341791) (lf 53332287348821) (lf 1974385))))) (node (node (node (node (node (lf 548883) (lf 62129655382064) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 16107315312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 66526426882121)) (node (node (lf 1695879) (lf 141304224686305) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 125357211287616) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 6510338135)) (node (node (lf 14563942551) (lf 3309881) (lf 14563942551) (lf 14563942551)) (lf 3959840787) (lf 8560226109437932765320) (lf 486444291670442020)) (node (node (lf 8191210140627843104918) (lf 16912523388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416622761) (lf 123709085573325) (lf 68726792478821))) (node (node (node (lf 303109) (lf 9445818464107210014896) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (lf 292766964886405152) (lf 136904298930389)) (node (node (lf 1812111379) (lf 3260675) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 117661971955796) (lf 3288719403) (lf 3288719403)) (lf 56629748359235) (lf 1008928926440472734)) (node (node (lf 972878685320413320) (lf 3277149) (lf 972878685320413320) (lf 972878685320413320)) (lf 103366442524820) (lf 1053962173398221003) (lf 56631426072614)) (node (node (lf 2617548835) (lf 13422878792) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 5839151171) (lf 139104127639781))) (node (node (node (lf 9740205138888510980100) (lf 141303956185273) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104984289447) (lf 136351522422836) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728417) (lf 1810525)) (node (node (lf 12147925139) (lf 3260687) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 123710025179297)) (node (node (lf 2214830101) (lf 1187973) (lf 2214830101) (lf 2214830101)) (lf 104465954168998) (lf 14832738501) (lf 136905372803303)) (node (node (lf 55528894275619) (lf 16107233392) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 121510599237829) (lf 9298226494919463764140))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 10671546515) (lf 3309861) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833321) (lf 131956697071716) (lf 132503030833321) (lf 132503030833321)) (lf 114912455614661) (lf 7181475939)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 11511308769138242404404) (lf 16040714443) (lf 9150666052579048063176)) (node (node (lf 125906229469349) (lf 13422960712) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 423386199232135190) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 141303419363561) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 16912621692) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 66526963769417)) (node (node (lf 927837191354318982) (lf 141303956250817) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 136352327729216) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 6376054863)) (node (node (lf 12416458901) (lf 3342661) (lf 12416458901) (lf 12416458901)) (lf 29140480991253) (lf 1663051) (lf 128108474179749)) (node (node (lf 10625612834976808796176) (lf 1187975) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 136902151184553) (lf 123709085556937) (lf 68726792478765))) (node (node (node (lf 1351813) (lf 9445818463007429755056) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 100067638165556) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744829) (lf 16711885013)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 53332555800657)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 5436448837) (lf 131407277777063)) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 51133264076883) (lf 139104127639725))) (node (node (node (lf 368657) (lf 140754200363192) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 109963377180726) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545776) (lf 68725987057741)) (node (node (lf 117110136283283) (lf 3227925) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 15705260138) (lf 62125695688745) (lf 62125695688745)) (lf 8486466154191170060422) (lf 123709890961569)) (node (node (lf 6241361941) (lf 12080685108) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 1695823) (lf 136904835915945)) (node (node (lf 55528894341157) (lf 16912539772) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 120960776315028) (lf 7584211051))) (node (node (node (lf 385041) (lf 8389361724) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 123157785346106) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 139103322218701)) (node (node (lf 14429708439) (lf 3162411) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 131956831289446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013063) (lf 6913024067)) (node (node (lf 4228112411) (lf 15033475168) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 8781650092566125297862) (lf 9150666052579047833768)) (node (node (lf 8412526037914533249156) (lf 14362484822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244535) (lf 122609976533143) (lf 131407411994831)))) (node (node (node (node (lf 1597575) (lf 132507057856721) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 105564391079976) (lf 127005338427555) (lf 127005338427555)) (lf 860289795624386718) (lf 14564384981)) (node (node (lf 401425) (lf 1157563659344281792) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 14631370824) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 14564139157) (lf 3162443) (lf 14564139157) (lf 14564139157)) (lf 270246767524986916) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 15100813471) (lf 12080701492) (lf 15100813471) (lf 15100813471)) (lf 1531963) (lf 8265082710607389065360) (lf 68727060930637))) (node (node (node (lf 188423) (lf 6577340466) (lf 188423) (lf 188423)) (node (lf 252227970163589156) (lf 116560312827956) (lf 252227970163589156) (lf 252227970163589156)) (lf 106115691323553) (lf 16711885001)) (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 436900847076180000)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945622) (lf 7315497029) (lf 130857454854310)) (node (node (lf 3615787041520735256611) (lf 15033491552) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860077) (lf 46734814781461) (lf 139104396091597))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 123157516910646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 12839366271999003951132)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 125359358771296) (lf 62126769446957) (lf 62126769446957)) (lf 48933166964805) (lf 141302345441441)) (node (node (lf 12684861595) (lf 12483338298) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 5302214727) (lf 132506789388457)) (node (node (lf 95119098552483) (lf 12080783412) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 1761367) (lf 7584211023))) (node (node (node (lf 647199) (lf 16980353213) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 131953878499386) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412161093) (lf 9298167940976811344076)) (node (node (lf 118209782145171) (lf 3309867) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 136355146301546) (lf 3691421747) (lf 3691421747)) (lf 128106595147913) (lf 106993846205060452603936802)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 12953526455) (lf 62128917192783) (lf 495455339820105802)) (node (node (lf 30239321546787) (lf 15033573472) (lf 30239321546787) (lf 30239321546787)) (lf 4362592311) (lf 999917878962077846) (lf 1080995317913600174)))) (node (node (node (node (lf 873787397950718084) (lf 141303419314385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 14631108648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292768064666533936) (lf 136903762043081)) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 128656283091016) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 972865490509791368) (lf 3342673) (lf 972865490509791368) (lf 972865490509791368)) (lf 270246767524872212) (lf 129207314800843) (lf 56631493189671)) (node (node (lf 123708011454621) (lf 12483354682) (lf 123708011454621) (lf 123708011454621)) (lf 279256166205571098) (lf 8855446076609772716176) (lf 110016382146554406048989228))) (node (node (node (lf 1237127) (lf 8120893496) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 125356405981236) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171361) (lf 14967070923)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 123710025212113)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 105015777091751) (lf 15906480331) (lf 132506789404901)) (node (node (lf 93469629776035) (lf 15436144742) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311917) (lf 414379549934632980) (lf 9298240007368016167116))) (node (node (node (lf 1286277) (lf 1925339) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 139103322218715)) (node (node (lf 47830836371475) (lf 3178785) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (lf 360328107062231048) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 13422862408) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 14966989007) (lf 136905372803273)) (node (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 423386749323591750) (lf 7449960495))) (node (node (node (lf 1433745) (lf 7449862207) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 9298154428528259072156)) (node (node (lf 10134659209) (lf 3326257) (lf 10134659209) (lf 10134659209)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (lf 119310502109321) (lf 59930162274341)) (node (node (lf 12819095707) (lf 16107217008) (lf 12819095707) (lf 12819095707)) (lf 16711622839) (lf 62128917192777) (lf 1941613)) (node (node (lf 56628540153895) (lf 15436226662) (lf 56628540153895) (lf 56628540153895)) (lf 4228309039) (lf 48934106603593) (lf 62129789829200))))) (node (node (node (node (node (lf 548899) (lf 141303419363565) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 16643981329) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 53332287332425)) (node (node (lf 1433759) (lf 141304224686273) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 126456722931776) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 53332690001951)) (node (node (lf 14563860617) (lf 3350935) (lf 14563860617) (lf 14563860617)) (lf 1482805) (lf 8560262138234951729288) (lf 59380406452260)) (node (node (lf 1318945) (lf 139271) (lf 1318945) (lf 1318945)) (lf 136901614280873) (lf 123709085573321) (lf 59930565189709))) (node (node (node (lf 565253) (lf 8892402629997261095088) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421881) (lf 15101272277)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 14631469140) (lf 3288719399) (lf 3288719399)) (lf 47834058006599) (lf 1004422578034032798)) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (lf 101167217803412) (lf 1679437) (lf 60480052314150)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 5839151123) (lf 130307900350669))) (node (node (node (lf 13490266249) (lf 141303956054201) (lf 13490266249) (lf 13490266249)) (node (lf 128105521160359) (lf 138550545711156) (lf 128105521160359) (lf 128105521160359)) (lf 141300197695649) (lf 53332555767885)) (node (node (lf 14295408787) (lf 3326223) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 15034171488) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 123710025113761)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 104465954168982) (lf 15906480325) (lf 132506789404873)) (node (node (lf 29140078370853) (lf 16643981319) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 119311307415701) (lf 9298240007367613317292))) (node (node (node (lf 1679533) (lf 68726792364093) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 116560715481146) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 123709890928845)) (node (node (lf 12282159251) (lf 3162407) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607917) (lf 136354743648356) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125765) (lf 6778806339)) (node (node (lf 2214846491) (lf 1785861) (lf 2214846491) (lf 2214846491)) (lf 11511308769138242404392) (lf 14966972615) (lf 9150666052579048063144)) (node (node (lf 125906229502117) (lf 14227767313) (lf 125906229502117) (lf 125906229502117)) (lf 9298010295745849426076) (lf 122610110881991) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 141303419363537) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 98967321215016) (lf 127005338443943) (lf 127005338443943)) (lf 864796144299327662) (lf 123709622509781)) (node (node (lf 1187857) (lf 141303956119745) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 138551351017536) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 6376054815)) (node (node (lf 14563942549) (lf 3162439) (lf 14563942549) (lf 14563942549)) (lf 33538930286629) (lf 1486230763086635074) (lf 130307497435301)) (node (node (lf 10625756950164884652048) (lf 11274616839) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16711688377) (lf 132505178579145) (lf 68727060930661))) (node (node (node (lf 1613957) (lf 811091) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 102266661453876) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389105) (lf 136904298930377)) (node (node (lf 3025491222364862709779) (lf 3211529) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4058562945784431853606) (lf 128657088397396) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 56630687948871) (lf 53332555800609)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 31339772796967) (lf 6241787981) (lf 128108608413863)) (node (node (lf 3422871587) (lf 1785863) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 48933972369477) (lf 139104396091621))) (node (node (node (lf 630801) (lf 140754200232120) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545760) (lf 68725987057693)) (node (node (lf 12147990677) (lf 3277077) (lf 12147990677) (lf 12147990677)) (node (lf 62126769446959) (lf 16107913328) (lf 62126769446959) (lf 62126769446959)) (lf 8486466157489704943750) (lf 123709890896033)) (node (node (lf 6241624093) (lf 12214255621) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 5436465227) (lf 128108608430249)) (node (node (lf 88253503491431971867082756) (lf 11274616849) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 118761551593620) (lf 62129856929871))) (node (node (node (lf 647185) (lf 68726725247036) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 14429905047) (lf 3195179) (lf 14429905047) (lf 14429905047)) (node (lf 8855301943827497320592) (lf 136354877866086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107132035271) (lf 6913024035)) (node (node (lf 6375596059) (lf 15301640197) (lf 6375596059) (lf 6375596059)) (lf 12416639157) (lf 1712209) (lf 9150666052578913616040)) (node (node (lf 8412526040113556504708) (lf 1785873) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 122060287959238) (lf 131407411994799)))) (node (node (node (node (lf 1335443) (lf 141303419347153) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 109962437656616) (lf 127005875298467) (lf 127005875298467)) (lf 1581121) (lf 123709622509769)) (node (node (lf 663569) (lf 1157563659344150720) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 123158724870216) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 123710025162959)) (node (node (lf 12416458889) (lf 3244363) (lf 12416458889) (lf 12416458889)) (lf 270246767524986900) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 123708011454623) (lf 12214255623) (lf 123708011454623) (lf 123708011454623)) (lf 33539064487979) (lf 8855378520966094717072) (lf 68727060930605))) (node (node (node (lf 319495) (lf 2039929) (lf 319495) (lf 319495)) (node (lf 216195324652584968) (lf 117659824472116) (lf 216195324652584968) (lf 216195324652584968)) (lf 141300197744817) (lf 9150593986187843240136)) (node (node (lf 84672462880915) (lf 3244301) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040468655) (lf 14631485526) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 436900847076114464)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 252231819058266134) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 51133264076869) (lf 139104396091565))) (node (node (node (lf 1286289) (lf 2072811) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 125356540198966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 12839492372788570325020)) (node (node (lf 7822230220957683957892) (lf 3195163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 126458870415456) (lf 62126769446953) (lf 62126769446953)) (lf 40136939708425) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 12885426181) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 7449862223) (lf 136904835899593)) (node (node (lf 99517145063587) (lf 12214255633) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 48934106587207) (lf 7584210991))) (node (node (node (lf 647215) (lf 141304224653533) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 136351925076026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505183301) (lf 8265136760400524181660)) (node (node (lf 118209782210711) (lf 3178801) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 138554169589866) (lf 3959857203) (lf 3959857203)) (lf 119311039013061) (lf 1876069)) (node (node (lf 12819112095) (lf 15704342533) (lf 12819112095) (lf 12819112095)) (lf 136902151184567) (lf 53331750395977) (lf 495455339820105770)) (node (node (lf 56627600613411) (lf 15301640209) (lf 56627600613411) (lf 56627600613411)) (lf 4228341815) (lf 122060220711062) (lf 1080995317645164718)))) (node (node (node (node (lf 1089541) (lf 141303419314353) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 123156577386536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 292768064666533920) (lf 14564384969)) (node (node (lf 1712273) (lf 3195139) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 131954818023496) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 1008928926708973774)) (node (node (lf 972878685320429716) (lf 3277139) (lf 972878685320429716) (lf 972878685320429716)) (lf 103916265447589) (lf 129207314768067) (lf 60480052543558)) (node (node (lf 15101075617) (lf 12885426183) (lf 15101075617) (lf 15101075617)) (lf 270248416591036442) (lf 5839167571) (lf 132507057873125))) (node (node (node (lf 1368199) (lf 8120893496) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 126455917625396) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728441) (lf 14967070875)) (node (node (lf 10182836931262867980292) (lf 3162383) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 141302345490653)) (node (node (lf 2214830107) (lf 139269) (lf 2214830107) (lf 2214830107)) (lf 105015777091735) (lf 14027432133) (lf 136904835916005)) (node (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 396363501956268052) (lf 9298240007368016167084))) (node (node (node (lf 1417349) (lf 1925307) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 123709890977949)) (node (node (lf 47832446984211) (lf 3211553) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849705) (lf 138553498501216) (lf 132503030849705) (lf 132503030849705)) (lf 396356904081195016) (lf 9445746397715736690848)) (node (node (lf 14832345237) (lf 14227767301) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 16040730831) (lf 136905372803241)) (node (node (lf 125906229436579) (lf 12885426193) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 423386749323591702) (lf 7449927759))) (node (node (node (lf 1695889) (lf 141304224751857) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 117660629778496) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 9298167940976408625308)) (node (node (lf 12416376981) (lf 3211577) (lf 12416376981) (lf 12416376981)) (lf 3691405347) (lf 128106595131529) (lf 59380406698052)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 106115288703145) (lf 101553310987325458780586000) (lf 62129722712165)) (node (node (lf 30239724199971) (lf 15704342545) (lf 30239724199971) (lf 30239724199971)) (lf 4228309023) (lf 66526426882133) (lf 62129789829168))))))
set_option maxRecDepth 524288 in
private def p2473542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b943c28c6118e9023e37289e90b3e06fc2fc808f0b7616f437e80b9064e0ca464a83a510de2832047c6e50b3e17e44c48941011e19243258a0d00aa22cc44e889b192a3274191847307a200244ee83051069325608a836f065232544ec4ca594021b944f68ca50f0a32c66548a0c995f27d4656c64910d132ae442887a995321644f84ca783fa1c92652c61f0c2a2794651cc6113d132863258c998b42168c59747878dca1e1c23d86fe992f28043728c99192d327e3a2887f1099325e37f877d0f0a1dfc5068c97140932762cf85bf01720c9a64dc78510d5326664c863513c9326623c862d13d1325e04f809d00fe01f443f882d10521d143fc4c9587a22774649c2fd10691c8e0df809d01321c8c4fe8c6b14121d341c8825c99230fd41994c8f869e32362fc883c99171b94644c77f0dfd227e49b889e990f15f4642c7cd0ff9320e0698636916b22d403c4c758c622792391ca010dca1c8c502877f0f9606fc2fc86ff18fa11b438d8c7513ca11e44f4862513ea32062be87fc98eb027c04e809900fe01f44c6861d0ec6095c12e850506f631d263fc2f506691c8e0df85f90e4631fc4238c7c98ff17e404e809904ba210c63ec839141131ee1c3825c8e471c6c04f809d00fe01f4391877d0ff220a2391c1bf14021b9404e80990dfe1c8c1a7825303e61c843ec8a0098f31f6439047238bf2280437281bf08da1c8c4f2847913d218b441f8a0898ef0e9c20f4723813e027404c87611056095c28287c903e612843914c758446006c2674c7383e61c82638c35f05ee0e9c18a4c6f91660152636c35513b131ae2fc8838966722745994c698d2227c2633c4ab0bb931961dd886c98c71e044344c6188f21bfa62fc0ef1181245649a891487c7119c29d849c87c30f8c03183e098bb06dc1a0832698b71b8c3728aef0fc62bd25f5c59117d531661b98c578422096a5c9c3db172531562a1853f0e21314e3f582150e6931461b983449843131c6104c4f825a190a626c545092d312e2628c4b0e6617dc3f587e901ee0232625c01b098a1ccc39c87eb0435312656a86191575311e2a2849c988b21645684c438716067c0914c418c621b7a61fc3d7064930f625e8732987718542f94c39892630de3158b16986b12fc2f94c3385d21132618c35f107930be41682b7104530b60eb8c2b840e0962614c61f097617ca613c2090691309634b8c23897617d2610c7e90e65307e3be8710983b124c2e94c1b83e60cca60cc445064930466088122982f1f446024c1587122132609c62110a1304636485f0981f1a142ee4c0d8712213a605c38910a12fee3a2875117f530260f287550e25301e3758c0589561c7a601c3ad0735300616e844a9763009c0118bb097ff0f1419148c786fe0ba422548ad80f222b44634bfd87660e6a5fdc97317de25ba5fcc34f109d2e2e013802117152fde23284ca97eb0dc44284bf38f6201a25f8c183057e104a5f7c027004a2dfa5f6c4930e212fae3d8882c97a31ed45e84be98fa22f9e371871e97cb1b8c3e8872097c710041a34be184221cd25efc4bf0e652f761088b9097b70afc0464bd98e8a212a5ebc371109d2f561c1884e97a71a442f84bd18f6e01a25e7c75d10951ca63ec8728979b123c2e548d5926a23525e5c7631711235e49b88d697930ba42294bc789562f1637187249787009c0118bbc978307943ad8712977f12540344bbd8b3e16fa5ddc371068d2ee61d6886c976f1eec0344bb58e9a2ece1c6884c976319242e14baf837209d25d6c4c50bed2eae30c8ba9911e212a5d3c37b17452e96309884e974708441a44ba18e7e21425cfc38310992e7630e884a97370dac1a34b998d3a17da5cbc37b06912e5630c8b6097270f640344b9186da0d225c7c883109d2e3625085f2971715f42714b89870e21425c3c7af0e252e1633485ca97070dfc1e28b8183ca0c8a5bfc6e30e0523ae49988ea96fb0ddc4264b7b804a008c18c4b7986ee213a5bbc4bf16d12dd6249850a96e71cfc4254b71913a23540944b6f8c52212a5b6c38316d722344264911926624425b4c6110be52d9e1eb845496cb0dc41a44b638e8a2d86445884a96bf236c479c93111e52d7617b83b306292d6e17a835306312d6623c870296af1b8c3804b55819a17325a9c4950b8e0ca41ea8b5187a601a25a7c6130be12d3648a893512112d2e38a87130a8e1ecc0344b498e2a1c4c2a38496968715a45a14b478dca1dfc3bb4b458dca1e143ba4b43858602325a0c7cb15ad2cfe41d8adc967b038406f8b3b8402080c591cb2300112ce605c85bc966f07f41994b2d8012073459648c18c3e17ca45ac8c11143015445088b4966b1f2c3904b3391360022598c0bd165f0024596c055113624d445947ab8f5a1eac0344b2b8f1e2ca61dd886a964f12fc2f74b2588f22a5a28dc51b08d52c8e03c889f126e2302590c8c100f12c7e1bc8122963b03bc2f94b1b84221ce258cc04704b12c5e06985ce962b079438a4b07960e2c12587c35f14952c1e5838b0f03ca2c4e5258b1186c62842587cb0706b60d640f28a14961b17e457f85cb09262c2e5858ab90c1a2a4a585c6030c0a2a5a584ca4d0c0a2942583c34f06462c165818a4b06be28b2581c35506b228c2580cabb0c062b5257fcaff16022a943018aa8960318242ff8ab895ff2acc56185fb15b9) (q (ReplayFast.packedGroup 6 0xbc38a4d8f8a8616526c6c2fd07da0cca6c5c75f196d36260ec871297b700fc5ed4d8788f22a526c2c02b005e173a5e7c61d179d360e4d8808c9b030bdc17a8a489aff184c2e64d7d939202326bdc6e30dca2baa45fc935117d35e623385229aef2b443148a949adb00ac01785d09a73180c41c4d2585ee0c52365c9f110b21b2a68cc47909b532560df8b568d9734e43168d25140a19144f88d0b0d9634e432c89f5192a1d444fe85d51ac627942558601141a026c04c86851a321c442e485e301b2047264ac5d51ac627944fe809f013a01f402c807f00b627e4371885d14021f143fc8c95104d358e3ae8d429a9b1e144344d2593e21b2c4fe8d4d1a49353e16b88049a4b1b2c4fe8d0b1a4a27942558d4f13e1349668586cb13fa283469c8d63198e27e4371878f1ada34946bac46d0dfd35b63658be713f9349604f8099094212ac6924d638c5a34e65068cd7013e026c02b805b0cfe34e431986de9a9f358c38f4d4d8f96353269cc88b140a27c43228d4e8d9727c442e86ca998f18a469c4ca38f1e21a2365c9f114021b2c39f87450e9627e450289e50dca1dfc66386631945331e3bf8d1b14191b2e365805700b619146638a0d109635b4445888d0cfe27846328d029adb28043658cc7141a28143c08d1b8c8a21a2663cd0b13e2027c04c86450cba198c4fa89e91096167c2fd887f140a1a142ee8ce90942331a365cd751952015c02d8d1b0d9618b433f4d1b9952346c02d805919521f0c03e805700fe1fd43998d770cfe17146b64d779a1617544c6807f0c5e13242328d6d8e2235b268dca0d0c8a346a6bac73f1adb325c4fc4d0b93e221646b68d0b141227b402b805b0c26186433f4d6d941a27c43228d6d13aa218468989dc9ae722345ec4d6d9ada342c6b8cd21141135be4468bd49adb335c6858a09141a027c04d805700b6191433f86df1116223c50289e118c62ee46b5ca011ad3217c4ee4d678ea221426b1c6eb1a99342e4f68ca91a16358c41c4d658c222c9a6b1ccd71a3935864fa865913d1357e06983249abb21844f84d1d8bf23522685c83b1a16276466b809f0136015c02d8d1d0cfe186c36f4d5b8c1620f26acc6eb0fb233b2685c9d9141a27c43228d0b13c22ee46a3c86113b9342e6a38a0500ae016c4488d0b0cfd355e07789d89aab07941294d5385ee0e9c6724d4798d6351a6a8c6e30f1e31826a3ccd71a8e352607785f09a8f335c4ec8d4713fa17bc25f89e5107220ec3058d1d13d1351e6a38cd70bde35244ec4d4f98c6353642e8a009a970e2c2254d498fa2128404e8099128a263441c883b069e34741ad835513d227444ea860b01d2279425b801d03ae094c0f987269a8f335c2f84d4583960c626a1c09f0132263403f85090a1612142674ce98c0233a2681cd2113a93326448888b13c228241af8d031991350604f809d0efa1e1441387e31401337668e8cdd13b134fe21683229a7b0fac1a24d3b8e7e1cd269cc75716e934de1a781249a6b02d42f84b75813e02645ba4d33895634c62be84da999333244ea4d2f83ca1d0c38a4d2d89562f9a5b3c09d01360e0c5b34d2b8ea620b2694c335167a0cca461c8c300f1349e39e87109a4b140c4f24d238e221cac2354d21813602641c4862d1a2d345604d80990bf2034c1c081249a270ecc4364cf386be20ea664c35919aa276407380d31991339e302883899c719644f84cd799ae339c6898cf319c62e945044ce399c627646738d0b9a3a20ea679cd131a1628346738645069e34546794d1b813e027468d4d158c260e3c6068d149a2701fc03d8d129a3b026c04c834f06aa275430a8d1781a60492671cd0b141a339c3228d17141234741a78d0313c2347c67188389a3f027404d8cd108a9347668b8cf29a3720b468cc77d10d1338e2fc8d171a161afc67188969a2f339c03f807b0c26345c4278d138d7e344a68bcd0b141a19141bb83711a2b278463289d49a2718e43514d1190be2802687c09b013203bc686c37d0245342e673807f00f6198c33486a29a131f2c375871e971b03645c64d0785ea0c5267fc0b919fd341606683289a07026c04c834f06b227640778615024534060778c3a8727034c1c94cff88da173a67ec1cb16ad339e02d805719ce18e433b4cfb8c42303267cc77d0dfd33de30e885099eb182441c4cf390762822678c7570ec627e44e88cef8dc633b60fe872099d7181c674c57d0d65339e6348cd699cb072c18a4ce381360264670c0ef19bf0dd40914cdd813602641a78cdb81de048a66cc59f18cd335e03f807b0c721a9a66ac09b01320d3c0914cd38bfe20e2668c3a510d9333e0e58b7e999b1cfc3a889fd140a07f4665c2d70471332604d809900f6263407c836f0249331e28489e4998b0b5c3ff4cc388f216ea660c7850e0132fe2cf85ba997b027404c837b18ad32ee3728cb98efe1c0265bc387109932d62cf85bc992b1d1464a89fc9967085c39d4ca5842e1ce264ec6e50e0132562558c758fb21c7a4c4c59f0c9216f24a0c2fd066922ce11387fe914f0dc4191489d8afa2012047cc971412323c047489b8666089c20e486f88ee1bfa3c3c5a516651c8e02a88b9114e249432b46fd90b628321e8c3ed0669023e0df872313a2072c4ea808f01a60c9a047ca010e4627440e481c30396275465289e90f0e023c65889f513d2) (ReplayFast.packedGroup 6 0x12cc00489129cd30bdc5698ab70b3e20d43728e6790ae2b32732c2f7106a0c6469286e70dd202f405d83af166631bc731c64708f616ea730c8d71641397e72f836306be283a72fca1506c228c272ec83b1cb7396c1ad83611459396e5078355142126961d389a49cb32b1c3428ab69caf0bf41994e558aba159c2844e5387da0eb420e4e518af615d445a4e4f89ee13ec4134e4d81aa0f541924e4b94b61e1452b4e49943e183450b4e478f7e01a424a87169c8b0af416081bc9c87085439d4e4195ce326c57a4e3f8e8e1cca71ec5670ac611aa71dc041007a17ca71cc567099d31e63758c789c6f0fc41fb8a4a9c6b1f2c3ba4e339af638c63c286fe9c5f1b9437f4e259c4a2bcc3c28ae49b2300b46c84e2d810e1a92350c02d00560c9a34fc6a101121a7a715c08501021a92714c48f0a052d065a08ad89c4f02640244e258f021e3c5714e1d9c3a1e3c5644e239c3a29aa710c5cf02be172a70fc0f5068d387643583b31471386e49d860312c926d600b89b49c33344c434878f1479273651d8a370c0629124e4c06502712716020803f0e7526560dc899493830df451649bd83962d724dcc37d14ad26d606689b1864e0c9414d81ea935b18a44d4c74b10a1269617b835d19c926861f683570839267631489998eae21424cac29103d1264617e83ed06ae2cda4c6c5fb131125f62fe8cd8803b25f400e496592ca26724c5c961133126164ac899492f325444c84945930a263249dc96d131524de4c0893a926b25e449b493392ba24d2498c94d126524ae4ba8930925325c44954923929224a2490c9551245247e4b48920920f251448f49019286241a01dc029007500c649e8030811b007c480404980520122022c0910089010e0488042808b00cc02240438066010a00ac0150119004e009808c80230044046401d938a00724cec9ad003926664d4801c932b268400e4991933200724c6c9cd0039262e4da801c9277272400e49379382007249ac9a5003924ce4ca801c926326f400e492b93720072494c9910039248e4ce801c924326c400e491f931a0072483c98b0039020e041801c8103020400e40418082007201fc03f003900ee01d801c806300c400e490192760072042c085003900f601e801c80ab241c02a4009920e002247ec90711f922a649488a880f324c403c48ab926222aa452c9311149228e49988a291df24cc48048e39266238a466c933119922c649988b091db24dc49148e7926e23ba465c93711951bd649a86f4918b24d447648bd926a239a37ac92b0de916a648f85a8917324842d44079918a01e202ac8bd00a922de45b8054915722e402a400991560022454c8a90011229645280089147228c0044b53805e2d4a666c3571999312e00a8c4a967b00d459e4b3b806e2cea6d4c0411b512c3641b8b0c9ac718a46b14e178f96301a394c6eb0e51378e1c88de297671d645d94ddb8722376a6cac3751b2930c63018c30831b024c0c6418f8126063a060c02301810b6604a82d883a700940e941cf804a073a0e8c02503a1038e01a80e2840b00dc10244b1807212c2259c039096511fe013847e88fb009c23e4481804e12022bfc0970afd01160108044808700840214581812e160205fc023017d33de3ab8cf696cf220c5b34d8f813e363a687c6211a1d2fde0208bf6989b00bc6264cbd8e9a32f2623c02f188d166e04f859a899f010426744c980821322266c0410999132e02084ca893700bc24d4049807601222cec09f0b39165604f85948b33027c2cc4597813e165a06bc02b01ad0bb604e82ec85d7027417542f1813a0bc2179c09d05e52d0e0208b42844300fc110421b807e086a07cc03d01f1125e017849685df027417741f1805a07c20d0c09b0341087e01f821e844700fc111421d807e087224ec02f093912660178498893f00bc24f41ef805a07ba0f5c02d03d507b601681ec83d300b40f44ddf8056377a6bcc53b1af10f8e01783e29c2b1d6442843e980ce0fa2709c047024538462c185029c1f131c39d4e0d833e1b72705c19908a938263068a909c0f15ac2ae882a9c0b20942af882c9c07011c2844e0190ba2a9a6ffc047024937f60f187129bf705442274df989221c626fbc5910db937d63d087a300d122fe45f80789be7193c1e1886c9be3053418b48bb80aa24a445d4def82be1b626f6c78110d537ae4128543105537a60ce8450913f227c004490b9266242a6f3c0b9062d37963bf8aae9bc71d8c6f0c63510a5377e059815301ad3776023811a9bb7011c31a81229bb318d44284dd784021bbc3904dd58b1a1b626e9c7630c3a214a6e8c7ff0e420b1c0f9825a9b9f1a042f74dcd86aa28d26e5c75f109937263ac884c9b8f1e3c4354dc58f1e1ffa6e1c76319ed37063b188529b7f1d8c4284dbd9122164c4154dbb90c22a9a6dcc4910e212fce1e2844a8f7f1ecc5f947bd8f7a019c3df490f926a243a6dbc7010e0e1b9c23e4db584220d126d9c2fd07ee0e6a6d8c217069910460bf8183169d103e2088087081d36be418871e9b5b287c56d8a6d1b570b5c1f8841c9b5313242ad8569104d369e339867100d13696336866f00d11a0e34186b91b4715442ee4da1887e10b41a24d9f89ea17ca6cec1830825366e2be87cb1b331e043fe4d978bf632fa6cac40901d60d1a6c9ca73075a2a225a4cb491b23))) (q (q (ReplayFast.packedGroup 6 0x2df454b8ab91cd21d4439f859f15b62b5c2558d130ca2194c7ac88bf18de3d6e3cb82d30ffd3d6634685dc9eaf3d5c2a68a1e9eaf3a6c2a6c6491a2511c645f847116410b462a682d11eab21645234f5394861f4451f4f5194821f345214f4f8e8e2f7a7a6c6e316b111c66378471113d3d2e37486e7113d3d1e3428f2885a31534168885915bd04fe09f88bf11ba063a782cadb0f9a2b62168cf051e8e0b427a4c5a10b46227a75ec73f1d7e2bc244dc1bb04e50b4651582d1069e0d4c1b0835d15fa2a3c44d8a6105ee3bd44278b7d158a17e431a86850b3e2a8c75e8ae903960c6c05e80bb08f2260c50589cb106a3cf438386e90dc61b9c3238af111461d1445b879315f5226e51582d106c22bf41a98a6106ba2a3c1a783111dea213c5be8ac50bf218d4342859f15463af457484790b7d0b465158efb15fa226c54783f11e4e0b4244dca2b1df62bf41c7889b03962ba477a8ac50d0a17ec2cf8ebd1099226e6928a2b1df62bf41d783b11306282c4e582f71dea2b1434285fb0b3e3d2441a889b0bbe1774574852d08c23af43238b7d18de298419981f501be2cca7a4cef5158a167c2fd86851306282c4e583f714c22df475e889b15d13d1e42c854c9e8b18d475c4f4381de30d27a0cf3f042e17dc34d8f1e986b187c61a4f3f842e131c78f4f3d88f216ec4178b5888e3168423885ba9e772764687cd0f13d93ce623c870696bf04a45af82689e6f2b943e68ae29e6b2a243e68a8a9d2f191c2d98c6f1d2e20d2799c6211d053cc631a8e789e5f1ffc3fe82cd1ca10b4679182f716f60fc41d389a5083a349418b839b07320b5c16582d1044e070405d81291cae236446d88f304d23cac4518997136e270c796c37d0ea22132795c5a10de220d2794c59f0bbd3c9e1d38189083d3c962cf88349e470bdc1d880bd062d398617b83f1074e0e6c1cc8317083a029409482a51cc13c162a68f051e3b216478e4f2182f2114278fc015002200fa78ecafd1e373a345154f1991ae239c134839f1e2f02940944f158e7a1c4a789ce8d15f93c4642e8af69e1f1e442bd87fc9e1b063435b4f0b83963492783c1cb0e0d3c162a68859156a28ac7838f049e132bec3e88af09e0b2ad47828eb185ee0fc47584f0786a63a145304f059cfe2a3a2a6ca390a9a2b1a781c7e30e653c06310884b109e1cfc1c7837d15ae3bf6541899114a939a639f875115ae1f4456d4e6588da16fa44dc1cb1cc915362a68e69143a3bf444d4eff8c96191c4504ecd85ee3b3277eca1d06c22a9c77dc60910790c6618c85b5905e16d4381489b95a2188444d4ef98b42168c5994ef78c8e3b7244dc89b109d3bd63108e749de7212c4278e83071e3bc47608a4a9de32a1439f8a869ddf03bc08f454d8a9a28e2776c363107515362a68e6715a515362a68a1c9dcf1dfc643454d8a9a3b9c7344eeb8c26212a774c9fb137622d2773ce8d15922694773834f06a62e945468a5f0c2a03bc74885f30ace36543514ee783961b9417b86151dc53b960e58ee38e0633fc18c4ee18172173a748c6151a9115362a68e909dbf18542e54edd8aee1aca76dc85715113b660df87129daf1c54388829d03d13b563e68ace9da731542ca4ed185ae1072767c0ef068d3b361d781c7062915367348ad30c26212c3ab873f0ea2213c2a68a0f1476290c51f8a330fa215f440182d71462215c1bb8a411ab228b22a6c61310961cfc3a8884f1d9a0bdc309884f069e212c5bd88571d9e3b443ec8ea70dd631e438f8037094217bc2f981810d46153476983f1074e0c5c6928399073610740d282a5083e0254054845f02ce2c8a769c84f1da63b04741838f14953b4e73f8a149da32894760837d14b53b3e39f875115da288c74a8aeb0f9a200c1c782d7150d3b361a78395143e2b5c7608a5506ee2a0c1d38dac9d972bcc2be8a9c9d6724546374e958e7e1d4475a857d15d939a67348e951d6514b62fd859f0a5a20d2759ca391d662bfc50e8e9315a13b2641c8ad09d672adc72c8eb314722874426889b869e0bdc1be838f14a62a0471b83a711363492763c21b1d8b006c0db8b489d671d5c7598ec39d862aa42fe8a969d8717ec3008a909d671d5c39f8aa7152a33645654e959d663a52760c3f706a63afe0fe8e569d7b1cfc3ab8af11d77319c5514eb39d6628e275cc75710953ade16b835d08393ad639f875715353ace17b85ab143a39fc54083f106ba3ac61d383170736107c09f80a502ce3abe09480c1119a2362756c3f706693aae2558a949d530d4418b4ea78dd620d2752c56909913a8e1c788549d43215c5794e9f8e7e1cca74aca391d2a2b0c74ece8d14353a6e7468adc9d33180c41e4e97918a2ccc37882689d2b28745638ad10c063a4e1b0883c9cd339a45644e89859a200a734c3951cd23a24748ca39143a3a345684e8f87f60fe445a4e8d86c220ea744ca1d147226947444e8b818222944674e899cfe2a02743c74510993a163168e8386fa213a740c0d9068d39fe3168e749cfb233445b4e7b8afa138273cc74b109539c604b80930d71360e4f88d828a5b177429686b288ff11fc004890c8a5b11842a885bd0b7602ec269852d1ce139de17b88349ceb0e3c4274e699cd229aa739c37d109939a651c8aa71cd22b22738c47f1212243c59986ef096539be0c68e6d91562382735c0390aaa) (ReplayFast.packedGroup 6 0xcb4436886917720ed41db8a3106ca3ef445088fe9f7333d451d485394763ee44298a449f7f27540088015002624c2429c649177228c41c78fbf0bf217ec3038a37146633dc4298e190eba290a7dfc64910da0edc1da8bb910d2274c4a58fbf146e1a142cf8d970bbe1ad429a88ab11c205a40c64fbf97723bd45184fbd8f321e5451e8f8314853ee677d8a3a9f6f395c5164faf90ba29020b7c16f143a05bc5638fb906a605bc1688faf1f6e3ee41b0816f15a13eee3248aa69f7305bc50e816f158e05bc1688fb910762b447d785ab1f353ee67d78fb107ee3ede7428a529f6b056c0924fb394ae2aec54c8f4315c13ec641d8ad09f5f153455348d182d602ac094468382da39a20b7c16f05a21a0c50f8aa911a23eb41b0835d15ba39fc5414fad93e625ac17b83b31a2621ac29b8ecd1f573e847d4c1430735234655483f1150623441b08e7f15b93e8632a88ab124923461d989f312d60bdc689886b1be214dc32a89271d9a0152341c16f05a21a0c4688a191f420d3c7d38f9f14513e9e1a78a1913a2397c72d88390c06286c7488ecf0d3a1a6c203801500223e9600989229f43251c4e782f7076637cc69283171a260e6c1cc827f034e029432688b7117622ac47188f511b607440948c9b1f3b01cc13448d185ee0ecc4688f9d069e0d4c1b0835d1f420e6c1cc82f70766344c6f9886b0c8a19341418f9f1afb297c4bf89c7140e2a3445b88ab119a236c6be8ac31f2e17e43008aa11ed62b9c0e5831b014a03026beca091d223b3c34e869b080e35f27d1c013126d3e867bb8f9f8c5a213a7bbcf7714bd3e764688df31dba3e6e6f982f70766344c322864d1d9a3e545bd8317073602e405285cd0bf239c473e4f959a26191417b83b30d0a2dec7c389eb1bce35fa7c5ce9113d53e1e6f98f949edf3a444d54edd85ee0ecc68986450c9a3b347b78b7b062e0e6c45580a5119e0302468c2f70766257c4f389a711a23b741a9835d149e29f477a8aa50d0a344c6f9886b073619347c58c6f115622dc46a88cf1f0e3e5e7b280c102520c6c0b581c10bc6177c22f88a29dbb3b745278df313ce257c17b83b3066a344c1cd816b0c9a39a276ecedd0bf23ac45bc8a7c9f2b1a2c17b83b31a261934734839a9dbb279c4af82f707663b743428ecd062e344c6f98f7d0c9a39f673e80c09dbb2a9477a8eb114f923467468ab28d0705bc16883f111a2286450a86831cfe28a2720c64d1db91a0e1fb8a1107d63e541a78e4107ee0fc41fc83fb07d628645088f97131e251c4e782f70766344c6f9886b0c9a3b3c50d8683119622841468f929f3321745124f978d021a147488a1a9f2b0fdc50883f107d628541ba883d1c83180c7678a1a91a305bc1688e4111a23a1473f8e369f270c6c7be80c091a30fc41fb8a7d1dea2a944688f878bf23e1a7bec0a30b4e177a468c68507e229f41fb8a4f13ce257c7be83f907f60ecc6898df310d619347c588a10d07234446f8b21031a1ae434185510b4e038c2f14f8b8f361e5c5558ab11f071d445be4e4185a205bc7c18361069e39047c54f718bf2297c7678ac30c022a847b58f7115cd3e46173882c9f1f18e47484f8d8fb22bba720c5f915660fdc52f83eb0766344c3228ecf158618045508f6b10ba39027c5c2d102de08c47c14f7183960c6c05c85cc84630d8455983f714be3ddc1f883f907f60fac17b83b31a2637cc43586450c9a0d8450389c712fe2acc118862b15423e2446588a11ee2071e0e3831a9f13237c590818d1eeb15c435c423186c2281c4e3897f069e3b3c561823103961e6c18d88a11156237c59088cf031a03042d3868284630d845598a07138e25fc5738f751ed602e42e58aa1063611b40e382311142138c2b88b209f073e0c7b94f879d06293a7c2c0b91afd3e0e1f88f8313be39fc4f34f83876634940e082f7062e3b345bd83f907f6344c6f9886b0c9a39a463788ab118a233c06080a9106a0e7c7c0c77304d13dfe42e8aae9efb267c73f89a69ef7124c38c4f7981de04827bbc6810d0a3a445614f7385ee0ecc6898df30c8a193418b80b91ee617e441d8f758b9a2aca7b9cf6f05ee2dec76688ab119e0ecc18b80b911420fe41fd883d1566271c59086890b9a3dc655980c10152028c30a85df15853dbe1d98a0713ce3c2c4fb883d0bf218347b589e29edb138c4f14f6b8926172a7b2c5a70156177a780c3751d9d3a6e24685ca9cd30bdc76683171156029446d81288b53217457a40078006001c2d4416f85ee0b441d98e690a9a25ac4f98a1f1d363d940398f6b05ee0ecc0b78317137a344c1cd85b30b722b540b585df1e022ae20b7c2f7076605bc1cd4f659d36287c17b83b31eca0d745418ef51572167c41a886b07321dcc7b44f6593e625ac7b24f6b86ba2a0c77a8ab90b3e20d4689886b07321944329877303660a0c45d88f504d13d9617b83b31e463b34689839b0ca23d9446a8c6e9d373a6c50f4b3f86c22cfa7b4c85d15b13d9e3108d489ecb0bdc7918317017604a27abc5a3017616f2734c2d107f60fdc1fc83f11eae153450f8a5515060ddc77a8f5f1572167c5418a55076639a456a8d130ca2194c7b2468d8d1a177a7b2cab913e625ac4d9886b0f3631bc45f8e830c6a2a5c7b1c4a71eb13d8631a874b10a53d7e2fc884e9ebb1d744294e6993e625ac4d98f451e02)) (q (ReplayFast.packedGroup 6 0x200c3ea87d108e13b3604b8e509d2f0bdc4bd8a030c5a0e3c2e680b9038e0c5c18d88bb0452072c4968ae50f3a31e4428873f15d934361cf81c104d1244e322864d0b9a12cc05c81c71141232e2be8e951f6522b631688510766344c6f9886b0c9a1e5c3c784b31dd21cfc52b8ecf157512ce4a78ecf12c511c623888ad1be612ca456c9e30c0239c2259c85108e20fe41fd85ab07660bdc7e088ad1196244c68686011d6a2a640e5878f06361c0441784b29a1b16ac68681cb1f2534366868e6190ba2b8a686c8510e7e2cfe42e8aea8caf25bc39f897288e30fe41fd8629135a25cc4fd88bf13320b2c57042d390ba2bca165c3b31a2637cc435864d0f3631ba028c05100a73f445154051846205bc0288d0d1396282c55a8053151e22641ae82cb0d161a247918e6085970d741f883a71306282c4e582f7134a2ba43a88ecd1e46349418b839b073210740e080a50596089c74b8e570a5a2984562837d1825014e569888d15f6260c50589cb00a61a043428ac505a62a8c303865714c20d4c23842d3911a2bec30e85ef094212fc57887d117d21c9c57481fd167e33da029c4171306282c4e582f7071e014c7b98e271546181c2be8ceb1dee200c35c864b059a0b4c0c388a11f120fec0b48f29158a188409180ef19d229827b9c38f05ee18d478c8af11d8229844cc8ae917d21b8c25088350b3e2c745624f19871e26a2771c5fb1dbb167c2ee4ebd8e962f7a75bcf1f01e20d1a686c88310fe216456786b7150133a61a98334964f03bc3108122935318d44d448dd81de1884686487d8afa200a1d8c61d164d01460288ad3046205bc43f8acf07621ade1f88577874e3ada1d8c883150105262ad859880a308c42d582f702de014442c8fdf151e2234316838f029229841a98335066603640fe8af1135a21447138ebd02423f9457441498c5a2bec4c18a0b0b560bdc32b88dd10fa15dc0a48ce91c4e2a8c2be86b70ffa3f6c1d88fa899d3260c4e585ab09a226b44ce8af115d21b8c5f48f0f17ca20d43818459045607dc23e8803121215d44878b330b4e12c246ec6570c5a2bec4c18a0b0b560bdc76688dd10fa389c551857d0d6e1ff46f88fda8d6f15f467486b7158a061c66d48ed894217bc56248dd935a26745788ee315d121f657d80538f9a3c42028c23102de0fac1fd83f707f20fc446e834f10b22a3c530888d15f6014402986578d021a1476e4053829218b41a782f700a60ec418d80b9029a05142e786b708da15f455189ad133a2bc45bf8ae882930d3c11781cb1ee6200a029c34f0aee18b44c18a0b13960bdc02981488aef0b4c40187ff0afa1e4c551899d15d105263168a8f1306282c4e5834f1ca23f5c40186b711be0b1c11781871142112c78783a515d20c6c4ce80b91c4e0492029c5ab0c8a15dc2e680b9038d01461fb8a611306282c4e583eb0b5621f43ea87d102923f04578805100a623b476789ad0cae2b146748aa2838f0bdc1d781c691bb05bc11883f107ee21645478a61111a2cfc57d88dd0d021a147488ac491bb0fc45478a0b13963b3417b8b7b07f20fec1f585ab0292237478c83b1062e34940a281cb0d6e3dce574857d1ee53c6676682f716f639447eb8f2f10061adc46f82c7030e22842258783074a0c5c69281c11e31237676682f716f637c42bbcfdb1e5d05261fb8a611416272c1f883f907f60fac3ea87d11f8222fc57888dd1d9e26b45628aa30c0205242bb4f73933a2a8a7b8c6291ed53b767b38ac4967f0ddc4418a6084633c7459f82311566153456e4231967e08c45684d7d8f3e1c42118cb3f14523c740b78865112e3b741a98add1eee16ac1a7841707660bdc6898df30c8a19341188fc91afa0e6a118cb3f1e3a28a476e8353069e344c3228add076616ac17b83eb1ee208c276ecadd1dba15345594edd95ba3b745144b3f9ee62cfc50f4f739e3a20ec1b08f731f4f153450c4f7390760d8450e85ab06c23e9a76ecdf30b563dcc76e44718d121a2c7918ecd05ee0fdc19981f503f22c8477f8f5708e13f8e468839a9e3b3c747f18ad0970f1cf45c34fe98c2a0dd40778ecf0872048a7f3caf50dca2b9a736c6b50d6605a40c6857b1cd93f9605c8d449fc73c747f0ce8d14393f7e1ae8eb09fbb18040a4c57d19d2052435c4fdb8a6e1c8a7ecc5790f061ff2259c0c1000a028c25985e49faf39447864ee383961b8c7714079831a01e44704fd584321cea7e9c213068915de450818d0aee1ae273dc039006639ec4d14fd190b228726f8c2f71be13f3e52e8e9115813f3656f8fcb90b22b1a7e3c74117bd37c61d88df09f87063472886b89d5b216451548e79642239c134485390b22ad2168c85915f905be0b782d114710d962b38fbe85a305bc1688365146a28ec4298ead1f8628b417e83f71f9218b47e34fc9876a21ac14183989f8f0fdc327864d13a6252c63788d5109e0bf41a7838f066a28c44688c029f8b23446d94fc39d0a28d2744c7d71d113f061fd83f916413ab65dc8eac9f7b0ddc5164ead9cfe28c247fc2fd1d59214e0b782d106ca28d45228a0f1dda20e441d8a31139a0d3c72d85351d22101c204869b1f7d14d676789cc86cb3ee45228853147619244e9894b141e0d945168357146221b443483b5076e3bd451b86850bf6167c6cb85df0d6a14d40708e6e86cb291432489d31296) (ReplayFast.packedGroup 6 0x294a750cf1d008a3fc47508afb0d6e2a3a750c6331f2a3a827f9c6db0dc215742cb4f959102213c1a78f951f013a864408a8b07e20e9c1ae89a515ca349420e82270c66212c39f8aed18f23a827f8cf1d1fda01127f7c5fd0bbd3fb63198e75911e39d27f5c1cb19753fa63198b789d73223c3178eb89fcb1a6434b8f1e9fbf02e42df4471812e11c25dbc7b9176d3f6e23c8c8a9faf067c7e7c375089d335e7e7809b013e335c3704fd1833e186c6704fcf8136027c36f4fc390b225a27dec859156d3ede42c89ae9f6721644f74f9390b22a9a789c6231f2531167898e8d18893eb602a891c9f5311ec3c88f069f4f2bec7cec859159d3e6e30d8d489f3320ec5464f9587e23e527cbc36106ba2a327cac3a71da13e4e3348f6a9f1726945644f8190b22a027b8ce8d15f13b3657b8eb790ba2b4a358c62306cb19647b5416f9cbe20ea022c16f00a23b341b28045111a28c41f883ad1476283c5dc86450c9228d451c8f71146618b42e5846d1f021ac47bf8a3f10a21d4475b8a3c9f1318047c3c4ab0e3e20bc2ee4f818c8a18b42e5846d14660fc451d8a0f0d623dfc51f87d91f5d3dfe3a288508d630d3c4e0841f083a395c35886af045a138a7b8c88d14622ee451c8649146a19141d68f71147a326c7d74eb78dc62dfc390822704521072022c3651d9a219402889d31326252c51d8a0f02de226452180450d021a2c3448685146e3adc519857d1d123dde45f8f5b88c23cbc637864d0f2a21a2797c64f1d7b0edc4364eb78c3a17bc25084bf147e1f445f48727147a07f47de8cf6808b05bc76688651132014452183651476283c022857d1d6e1ff43c08e509d6f290c3e68e519482217451c4461876a074e3cb886a808b274c4c9894b1466394475e8f5b1eee28b417e8f2f147e07dc0fe88b30e4e1c8475b833b147a118467b8a3701c2037c25788a9113e23944578b2103a6011416682369e5f0e3c7974f779ca23af41bb8f2f147e22cc6868a3c91672f943c788b316ad3cbe3a589ad146a19244348e190efa33dc3888a3708da365a75ec7c90fa228fc3a58ebd0e6a1ccc51b81f309423adc4d68ee314693ade1a783771f6d39464e9899312960fac1fd83f707f228b41bb8eb71eb6394432786491e5e28d43c7899d147939464368e19076e266472885f90d653ade4ea894d0f921f4451f874b0e6a1ccc10b8219097212f475b803e86cb3b34432805102de225c5228a3b107633d441c834f1cb60d9451a4f73876a21aa7b7c60d10713d963a98bec9e471cfc3894ecd80a23ac674b8a4683ef1bbc0fb87208a6b119c29d849886cb273429a8e9101de1024203836518753a5e42c8a38964f2c9c21c8ece9cd312ac26d48b1916222da711c4a30d5536b624989398c22172a118c6150b9901460b78231000225ac4f98a1f00a22b7c49c888d15060fc46d68aa906ba0ecc17b8f231a260e6c20f865102ce39a26d6c35d07e236b270ec1b31f0136b62d58fac9a1b18d44cc42cb917623d41d982f7059533a643587811ed124e6118816f0002014456d8adf076621ac3c08ad910ba2b1a028ca1f072a220c43f8a83074e0d746d6400180a200047d3800100a208c40b78913144e223450a8a1d0b560ecc758834f0c5a21443a88a2119363e62489ca1d076621ac3c08f9880030144118816f0002244c446854d1fbe29f2489c3b31a2621ac3248fbb15621e047bf48cb8e261c5c3ab84968d0722ec73488f51f390b2e5ae86831a1900060288865046205bc00088990b560ecc17b82cb1fbe344c31686451f3617341a780b90636072c428875115090b2e1fd83f907e238dc4ab89df133e18b41be88510ea21d143ae8a85150e29ec37188ad117e0b2a456c7df09521c7a355c5a50bb9120642e8a88800308c4028816f0902000232bc353062d120644688ad122612041a98f9489030e3c2408d12838f000c05281c704d11206342862d0d02232c24086890d160ecc17b86450c9a193c35585cd0172195c18b831b045e200a32bc3b30fae1f44590885110d61e5c3c786571141244e342868112f6280c7e783531f0d22b6342862d0d020fdc1c788cb115a344a488c85d157d242e01180250635232e7b78996915b0fdc1f586850c9e1a04240868912263f02240cf8b13ad11c604a88028003105c02883b304620bdc0b78395000211c41c78d131be6388c70e864d0f2e259c4f78c6f11aa12041cd88d1115a33a452948ad8c5a26744288e27152a1cfc7f48acb156e12ac30085e2890319344f789671142237c4d783eb07f60fdc1fc8fc314a63b3c4ce8ab70c022a52238c16f046200044468ace800308c40b7888d0b5601441d98d131be621ac322864d1d2e1e5c3c7838f08e200e449c8987000200cc4db88b70c5a3dac48589a3090215f426e4471876621ac3c787970f02344c32686451be616ac17b84711f360e6c1cc83530c5a173405c831b004a08a411781c1115a1f44393872110061bb404b85750afa1ab445b891111463d9425848ad8c8a173405c831b038200942d58851115a200c04b86ad116e22ac46688db1f2e232a456c7d704d223d445d84b390ba27fa238c3b310d61e5c3c08d130c8a37cc17b83eb07f60fdc1fc84710c5a12cc2e68ecd01720c5c18d822f10061f543e888ac88e30fe41fd83b305ee18b42e680b9062e0c6c012822f1d9a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c006800b126e3db44b085ff12a233944ac8351107931de1a883ed18ed416e01780290ec2416a7b6c00f001a002c313905f1ed9421e015802900160484092908582ea03e2841c74d10a140e630c85f09e4f18cc7935033871e003c006800b0c6a3c9c7ae801d206622cc81c4f5d911a3d72840c75f20ad41fe10d873a99cb3394007800d0016218448f41d38782074a83ec38b1fad35b66b6896ca0f7216c4a24c33910e30ca83bc5ff107941ae2fc8d8499cb0034005800f19ca3f0c4a24f27871e3f5a672c95512a241dc672894d206e3c9c4c0503792a241ac41d4ce585fa003c006800b076641ec6728937107a0c5c68985f9001e003400586450b723db44c54ce58c66223c83d830705fa003c006800b206e0e34491800520f60bf45d483b319c940de1d9885519ca0c1c007800d001640dc00e4fd7805600a47eb507b805600a41a78355130241e63198fd6a0ef2554007800d001625b483b89311ada344a83bc02b005a0e0419342a9855222fa83ac327084e0ca2839c3551df541c622d850ea0df03842ef4f27805600b4793506d86b620ea835c34f06aa41a6350894c9e4f0e0c19343ef87de3c9a833c423028e1072832c14f029632d27a4c1c51e91418e10782dd058941861068407069535b6007800d001619143248d6d13151be643488350df216ea82fc659123d41760cf8452a0af00a40169056a0b7164c2855059a082259282bc2e904b9415630c9053911e2f5281fc73312871ce43f5821a927b03b40d0401f8396250c49e801f1f5240fc5ac50518dce1ba4599504f80be00a4016904d84b2097415982eea097003c006800b0e8a1d7c4958ccf1245412631090478722213a822c00f001a002c447888b12b22cac00e50438fa21ffa820c02b00523de281fc6e70dd22cba81ec6dd10861b62672c75119ca25c281bd037045d40ee16b89a0a0731d2c4ba50378eb21d344b888b3125540d6092812102ea0682819c02f005201840a4c5070292142a818c78f00393396007800d00161d7c6728922a05f11ec2398b2ea05b216448f502b82f20682814c60f0b9932760e68c9ca04f1ea43d38068a04b0e246af50238eba142a591c4ad095e2c8a1efc3dd07be01a2810c5930a11407e23284ce84cf0aa40d68266a03b0794389501b87760d7480cc1cb2029405e2978fa0a02b1c04809c831062911f6294847c927727d4009801112752cb60e28b2ca0230f043cd886aa01f1ba417c883491f30dc41a248b38fa21b8c3c78b570dfe2fbc5f288b310d221ac23887ff0516069429982a7029e228445d88f911ca0b6459481cea01b184c2f7500b87022ffa804c335055a0cda803c21106f609627c1c88d1f052efe2e685cf02c22efa5a8ce4d16a140163ad9003808e141a59ac6eb16693e4e385870d0a95070624789388093070411780451f2601241ca886507c222441fb83eb200626045048a5f0c62067c1ba8e2708a60a5c17083e702c2057408d80eb01ce2b447f8858b0d2638327f8c013002a00f2024c22f008a0e540e088651f260f844488cd707ee0fac746804914bd3f5e0cf81249e170d847854f998fc61cd27c9c3f11f263e5c7cc4f93845e011444883f707d63e4c41d8fd714bd3e4e1a7819f089d3db6015802f0ba53bce42e8d790c853b062f98c458ace2fda0e0c3f107ee08bc0228c4503822984547863311162de2750c46d0b95070631983f107ee21640e04e8f892a349a4b4c65d13e225a25fcc09701223db24b4c9691b4901260cf837508a60a5c1f3816102ba1b8409285930091244e2c886e09217067c37046f59f66282a35bc2e710511a0e7c98ab4845f3a84002822e84ff069c13f8268859718cc7ff41ab83560742117c913144d00167508045000a3dc20e3c7d108e107065408fff14a506ce4478e7e80ef244455b4075911e3a12002c63307660bdc35490050d6e08bc4858d1310d611841cc839b0f2a1e3c3c081430d0622ac45d88a118de0b2c46d88f512360d4c8038bf900ea01dc1348ef900e61f5c15488350252001405d86f50e4e3fc42bf84d309b216fa03bc1c103660c6c2d9883480eb01d403b81c702512fe635b81430d06239e3548fa08d0701ac036806f13be402c4fb888f1d822dcc77442cb85ee0ecc5ae81c10286242c341422fa00a1adc1fb83b310d61e3c8059009200e1e043ca84611a260b2c1fc83fb11ce194c74788ab1176236c47a87d50d6e0bdc77981f704d20e7c09480bb063608a411787270aa2200a473c6b72016402480382f70d523e840a681431de61f4418d81f7073e2fe44734ef3869e40347794bf9845e08a41a786b70faa200c2a8872717f24036428888f1de10b2e1fb86b70596402e4ef8fff13ad0b2e1d9886b0f021e5468984610d6e0fdc80483f91be20b2a804c94f1ffe255a803c99f1ffe265a802c3b305ee1aa44e1897b1406401c689886b1f920e6c804835d06a64012804c1430a6e22ec49688b707660bdc4de8b5d062e1e740e080a511463cac7d0500787ee0fc4802ca5d15163ffe4478b789ee33a847b88e8d07663ffa801c5f91d253bbe0cf8eeea003389c7e84fff90d61e047ff4e8f8ca619447474fff95ea21745684eef86ea3bba750cea100a53ff60cf86da9ff7167c50c4ff98ab2165a7fbc88f1de93fd6274846509313fc67448b209f2b19642e64f1d90b2) (ReplayFast.packedGroup 6 0x1a2840c74d171141f6434886d0f2a0edc637507b8586105404487f4a0d7184c2e550698a920584034505b8c8621840b98151027141668098702a0af164c31186d6a09f1d24437c20f0e6915c63cc886e828f390435986b50ae2051c45a504b93b2004c008801512f1411644382e9105940ce2c988910dc1409e01380250e0d401e39a87330972085c02048fb91f60bfc451492f80aa24bc3ce4ff18df6404a7f2c2f506a20cca2bdc57b0c8e070a7ebc18b0c961ad25a8c4fb18990b5616a88b48d571164355400180022d421efc00107bd3d060008fe49e7f00047f84bb780022eda793c001204d2efe0008bbe9e3f000479f4e4780023c7a71dc0011e8138ae0008e46810700040414df5800238aa040c001010100f6000803c810b0004042403f800200fa6d3c0011c7501060008040938b00044e24da58002369a3dfc0010f7d36160008da49aab00046fa4bd180022f425c9c00117252d2e0008b4a80d3000403447ab80021eaa672c54709312cb6315811c93030a5c177497182aa04e24b6c27b054109ce1488272929300044a4496182ae11424acc85b082925461aa883a929b0dfc6aa49498f921f444e2892a88e70c94194838703d5070e34286b280bb11ec2398b2c805f07240e18b2e805b0dcc2008db480570dcc1a540298eba339200fc62f1cf1003e3178f5c801b03dc1a3400b8ebe2152000c951000225341b79069000300042fc800f001a002c00f834f0052260402e896112e200b4499896d1fae25641ae894920b61d8c8274029869e17e44a8802b0052003c006800b06be0d844c289491ef241f200fc00f001a002c00f883b126d007e00f8001005a00bc4b6402d92a2003c006800b0bf625941be802c805f00042fc8d85005d25c62fc8951001e003400585fd20b100be0178971001e0034005884f110241144a24d8586fa254200fc001001e0034005906b131500064a8800f001a002c000801f06fa424a6b6c8090db935463a48be09a8b2204672c62f109525d634e85f092bb03bc6a485f70c3e132a498c8b30039007e01789711262007c6728001001e00340059033212524c6007800d00162514672801f1b0a26044418635109d1a86159845280bf113c225881f1125007e007800d00163c9c02f895d19ca0004007800d0016007c02e898a803f0034005800f0d4224c44ba8923005e25c423c800f001a002c82589551e0e007405e80bb0f26007a4bac02f12e211e4006800b001e401c840892b003a1b8c6a890a692ab072c6a2883116b1017e6728d8513022dac005800d001e3394855894512a21a84498802f12e2415c4918001003a26f44908be30802017c4aa8975068a0864176907b111e35b4651507b90aa04142295057801e00340059007210224ac00e895592aa213279ec58b10453396000800f001a002c849800f001a002c672896d1e7a251444090409e7b33944b6800d0016003c350893112b2415c4458f3d0039415e672896d208318cc4274f3d805e2cac4b84ce5801600340078ce5001a002c00786a112623cf44b08fc312b13cf602e800f00160034793c9371b0b2104000c00f001a002c000898b00ba20e449b4955805e25c4007800d0016220c459894480bb18b46c2402d92a218848204001801a002c007834f10722604350893112a201740158029005a00044aa895906ba252485482590686046c09081770c6606824aac001001a002c007834f107226043508931005e25c44a8840112aa3c9c4a283b3193624d442e891e9e4f0034005800f069e1a844988883109a42a4793805080030034005800f069e20e44c086a1126200bc4b8905712460d740e589851e4e25b4000892120f63c9c4b6802f12e240cc3248f3d12b9415e4a8883913020d3c0178971001e00340058db5215224ac82b801d209e22cc4a290ab9106213282bc34f20ae2564007800d00161a844268931111621fc4b68fc3128942a60178971001e002c006900712561b8c3af8763003a25746a88479214f251437f877f10ae24d2803c951005200b43a69006a14b0ad4177509f86ea42660778be2a12f03bc6c8c61b17a5018615f821c805f0034005800f213e260484b8931005e00b484c8d910eb2248c002892100c21c5a84cd09f21322602030c05f00c2217c42d87c2a1430dd40cf844aa13f003c006800b213e248c41d834f06c241a284fc00f001a002c84f8985214220e2851c1970db142864a883730bf2410483ec5f9001e0034005907d1c35427e006800b001e427c6798930a13f2544015802d213b0db419342ad855a42720d7c1af034a0c5284ec2a7083923ee18085a3106923ae47588faa06f0e141934951801e00340058951206e24da84dc0a3165d4266017802d0ea21c524a8c951129a425e015802d07120c9a84ac87f17b1424e41e8936a1230bd41a88c1aa11f12ac0fe87d10e4d423616b887c87730ee418a908b850a1072843c6150b9d3f0e3248c6492a3002c006800f12a23396816894492a333944ac8951077635b443648b19162010a7b6c8e303a125466728959001600340078fc3128a0eec7b689650c36254417a8351005600a41fa833501b204740c3841e9edb003c006800b1eda175431990870722248c4a88ce512b23f0c4a2908987760fd417a8351062a0ccc113905f877610721f9c2f506a20fcc07083349edb)) (q (ReplayFast.packedGroup 6 0x27d404e809900fa01ec03f860d107a0d3c12e825b03ca08446368fbea1ff079487ec37f064542f63168c6896eb023c4fc862b16e934561fa8fe499ab42f450489d11d1a275441c8cd51a2a278285ec9d1011e27e403e807b00fe34843168fbf217a28143a890d116522782868c88d1d4542f6316808f13f2331c4f2836513ea15f46a789e1071e214439f89fd1d431f443fe4d698dc631826b1c62101f1351e31585cc9a8707ac1944d4181a61742678cb291f7d27c61b289f50bf218244f890c113d1337600b80d692830fb44a04c97870a18ac0698dfe98fb0bd419b4bb58dd20694380455786ca27d441c8cf5107617e430189e919ba27b2047c07b00fa01fc6c1885d1952283450087850dca155c4f48bb50c8a1c0437f808f1d412ed66548a0d1a9a4344500455786ca27d42ab8a090c12155c63e46cb8702357a2abc6cb13ca2ed44f48d4713c20d944fa8cf10aae39fc441888d192e28345028d4119021f34500807f00fa01ec7df8365071e21443a680511ad1325e5da90ee8aaf01f403d807f0aae325a678c9fd1a8e27845da89e91cfe351c4f08883111a42f2365cbb513d21b2c6a389e10c5243f44fe8d63140a22cc3e88a0d11062de44ec8cf11dd635fc835884f01fe13a45b44cf193fa18a46788d429ac722345e78d62a1fb2ed44f48d4713c232e61c789ac976b0d944fa8cb913fa2ed45068d4119592ed665c89fd1a8e27844418bb5218b1d1468fc38f10992ed665c89fd1a8e27844418bb500fe01f403d8b671f7e027404d838f08aa0f2c11789dc9973351c4f0838f218a281403e807b1a8e278468f8a0d11061b8c04e809b08a611541e5841516f2215c65c50c580fe01f403d8d4713c2347c5068b671f7e220c87e86e3013a026c862845308aa0f2c20a884d21661d744e889e503962d62862c37713b243148794d1f9a8e27841b289f511661924502888d071e347a87ec6e31a8e278404f809d0f921f44502888d105220ac3be875d18c2279287dc649194543e63168f7ea1ef1a1476e50f586de0c8a7bac6891ee943ce3718720a1e3175479d4cd586ca27d441d88390bf2180c66a50ef9a4227a26a0c78f140a1d146a04f478bf63d1a876c7850dca326c38090eb874a43a60df8322a1cf0c8c1a290e5836e07aa871c79318dd351e654807d00f601fc5068d470f0a431e2ab8a009a8f283403e807b00fe360c6a3886a9d531f346624de784ba096c0db81ee9a1f11a42654d038c922ee2671c359107522be77f88ae99af18a465ec76318d30e44428436599c60d9450490e310750d966548a0d19c635744ee83ad18d20d944f48cbd13da35fc66b8de713b201f403d807f01a60d447df4cd79a1e32f66ae89dd19c6335c1f8836513d2222c5028ea9197a27442bb8d02997b335c4458a0506ca27a43128cbd06f627f470a90c69d5335744ee8ce3013631a404f836513d2189436c8ca9141a01fc03d85d50d4e3e5405c83ad00fa276417e8d211d523efa871c36513d2026c04c834f06be2754870c6271a2d431e86389f89bcf01fc03e807b06ca27a46908fbf18d227b479d8d7f05ea379a6abc3bb05ea0c5a671ccd718d201f403d807f13c2223c5048ce30bf2355a671ccd713c2223c63e4cd786ca27a43138cd698d30d9467189e886cb43841b2863318f90d9663489e100fa01ec03f8cd7111e0d9450450e198d2278403e807b00fe17e466b888f141227c46ab43bf877e3fbe329886c98d33fbc2fc8c6918f911d632884750b753fbe6348a0900fa01ec03f836586ca342c6ab4c69813618cc04c8ca9141a16ac365809f0db21a0487083890246036466b888b140a31a44f6859f1fde177c4fe85fd218e27944cc89f8a1c301f403d807f1f7e437c1be839113b242244e850df8136026402b8125024602c406b50dd86fa21427f7c59f013602641c489a90246279406c8fee98d3026c365809f0c6631a436c42d586b20ce2167c2cf05a9436e3888717049e1db286cc73f1099351e1d68d46a1af0dcc6da4c1f983e16ea6abcd571b0543564ee88611b05434e1d6886aa1a301f403d807f0aaf21746c145538aa6155c3fe50cf8e862c6a6abc09f01361b64348836513d933561ac8cd51aae27b220dc41b113935861a68247068d27c64f88d0b0c0617fc6b04fad813a026c04c807d069e046c07389d904460d6c1ac835513a227844a689d48b033eb42c050cd8f1e1bfa865c60518cd32e6500808f197143263248c62a18f22044598a0ca18b027404c81f303fa27441c6875f04b52dd63a08b74a17f13243994cc9824a048c05880f8983f11b460f886886cb0d9485f89fc86cb20e42ff86030c0a27a44fa89e5199227e41b289f0a18721646c150c181a6173285fc5d5013a026c04c807d00f601fc41d8839069e17fc30289e913ca049409180d3018e3efc07c835f06c227844e8874f18b1407e284901f0a1542f650688b31409332604d809900fa01ec03f883b10720d3c30189f519ae332450288b3141a222409289e101a60d7c7df4bf3813a026c5f94baf88020dac03190bb02a6055c1d1844b10be0ac45d78322a1770dac19250b9875a292285bc2e9104942d61ed87aaa1671d7c1bd884ca1631dfc3ba50af9492356453950ad869201841a35093864e0c8c0ae9092a1530f341e78068a14f0c9c19187130e2a05742a39093853e) (ReplayFast.packedGroup 6 0x1cf439a5119856a209a88bcc8b148144563ec8a40a2271d845b351118bf2291451b89cd0c0a067c519910f808e3322886ca3d1166291a747c1831d1d42de44890b691f7067c36f41b191f60ccc19a8835014606c4599510b8ec220b2884c2e708a9441e0c186dc9b0b015c412882305ce16446c28b9310f544163be856f10451606324868512fa17ec2cf8cbf196a1774434886d038611ec0a584af0f361602878c3911bfd43be1fb82fd0675437e0728080a1ab011451750c79166290a858c0570d8e06746aa8828a0c30834628504f841609627ddc6190bdd3eb610c87349ee317ec87b4f3b8ace01f277bc4ab1dd31f645f34e8f8d263efa736c7d919dd39ae3728e309c8f0e3c7ae4e33945e0bf451643d186a20f4270eca6f0396284a6b8c35106ba28426b5c0630cfd34c653a878f14dd348605a81389a2311e43038d309a1f015c0088f3e9a171b8c37f4d079f762b1a598c5a1038a2cc2666c5410cfd331e2ac85390b3132c607685f0995308341a24c9d8342055c023812098f7015c00980150022251263ac4cf187b141c284853f09392fce6cd8ae297db05fc5a14bdb808e09725b3c04704b52c8e160807a8fe703dc2f8407b80ae01ea024c30700910016112800480a30c1c02847f18ee238ca3c4c789193919e63f8808b0fe519d633a80650cf128367388e6c91f720c447d4049844a0122017c025005d0176012805c941300e4591422f860e08ba03cc09300f128164b98ee893f31b9485849f58f623a3a4f8c6071ded27a622e8e6a93cb1bac63a49e18fd6413a23ec37320c1116e22d847c93bb0a0c70e489b8572226a4ecc5611a1d09ce0dc827293a3141c2ad850a930b015c0098011002a24aa483c0570026004400a89848dfb30f41b2c0570022005400989c4811f28a41088aee80ff031c05b407d80ae2f6a03dc0131c8d016e324886c80b32ad47a38ac480af023c4fc805713ca01643ab8753140a1d6c4e8807f00fa01ec02d8fbf1ee21bf202cccb1120e1df44ec89e906ca27d4324807f00fa01ec02d8fbf18ca01622abc37d1a1901662ab8a0913c20e3c4ee808f13f2015c4f2855714121d5c4f089f100b242ac506405980b6023c4fc805713ca331c3ab8059120e1df438981e9002e31ea4f8c9e10aae282404789f900ae27944e8807f00fa01ec02d8fbf0eae3e0c5be8a05110600144f88a0c93bb023c4fc805713ca155c50489e1071a34324ecc05713ca023c5f689f88dfb277437e8ccd1a21016e4ec8a0900b620e2500c3f71cad27c66668d6a93db19246cb49d9811e27e402b89e513ab0e24686405b80ae279404789f906ca27d44f88a09198e27a42fd89ed071233da02bc08f13f2437c504805713b22d9c3a8805b13aa0dc442885f9195228341b289f51e763484500405ba1be282402b8ca9141a2d9c04789f90ea20d944fa805b069e214479d85f90c5a28064f4822d8c9202662cf8c1e80b7016c4f08ca9141a0eec86f8a0916ce026404789f90ea21c4c0df807d00f601fc69290d480af437c5048b670132023c4fc87510e2606fc6548a0d00b6278403e807b00fe015c7df83bb013d015e1b289f5140227a4303822d00ad280686f8d70845b437c504836513ea32a4506864921dd027e1a88d0680af437c5048ca9141a016c4f08c6513aa21b41d2805708da34841c489e9064a027605c85c280b70d944fa805b0efa02645f98a05140215f4116405b80b6023c4fc809f013a2d9c3a8888d10592d9e03e807b00fe2d9c5024ccd8f02241a5b3cca9141a3eb4483405b86ca27d47b78a0880af023c4fc80570e22026402c805b17e632a43e149fd8c42302a116cc851409015e5b38a0900ae27b404789f90e7e27f43a88a050eb22744255836513ea15f430087d110061384116872697e7023c4fc877d0f4a431a5b3c36513ea015c4f686011071135e34285e280af023c4fc8057140a1d443aa873d1412274404c84d7069e0d841ad89d513b203bc04d8717036e42b204dc0ef06de0d2204cc08f13f21df43d790c680af0d944fa85d51a16437c504906b13d2181c04789f90e7e27f43ac89d10136026402b84d7069e43c40fe835713c22d9c3108a0d024a19243e880b90e4220bc2de44d7a1be282404789f90eb21cfc2ea8d0b20d6015c79d85d51a1641ac4f4808f13f21d644e8873f13fa07f41b289f50c0e026c04c83890c42049409180b901b20cdc19c883110660bf41f587250b7e277426b8bf3199a278202bc9fd13a21754268809b013201f403d805700fe3efc8828f3b05ea07f419b80d90c42047406b85f30032132a882c3531e75437e1b28f6f13e9431e4838a0c9f5b1e048634ea1803204e26b1c6210bdd33c63a88b6c995f0ecc4384907920e27a41b28cae99ab0eb481d4c7b80ae035c04d809900f6437c6b1811a920f241c5048cd5011e27e45bac7592179241e66a8cf1011e27e463d8cd51d4207644838b75018e3eb404d8099191a0492750cb7513fa0d944fa8cd5011e27e404e8099220609743aa875b140a27942be8ea0a2070d3c41d4cf18716278403f807d00f633c466a808f13f244060f28d5d81a640da63dc08f13f2123463d85d51a163b7a63dc36513ea34e44f64b7599aa023c4fc8743013a02646ae89dd16ea282463689d503ca31ea636c3b310d52dd65ba89e519aa023c4fc874306ca))) (q (q (ReplayFast.packedGroup 6 0x20e457752618e06497e41c8ae6a4bb0bac44b8828a4b72b5c5778cf51559496692c924ca2df0e1c8b7524d9546493457d52599af6495e71292570dfe2b8c55d8ae11c2e2a6292bcaed15e62b9456092451dd14956562868515bd48d691a8abaa4a72b5c3428abca4a32b043428adaa49f12ac55f524d958a2bdc70b8af0a4971cfc56b8e950d71492692285dca48f2bb463c8af2a48b2bb42558a9ea4872bec57b8c8915d135ee6bd8ae30dd62b82864d0c915f148be57f922f248320e457e522f95fe48bc41c90c995ea2acc8648adca47f2b0c3428adca47b2c04573523b95e638bc572523991662b5a91bcaf719762ba291ac68515a948ce3248ad4a4630e14191522f90722be2916cafb15ee322c574522b95562abc6458ab0a4532aec5608c8b157d489e55c8aa51582432455f5225947e28dc52192239482385c5195221949a297452d8a591b36295290fca3b148e290c52090c91469487639781bca43729145168b031075486627b92178a7e125a90ac03d007e020c04280811f7e20ec1a783550692412a909c2871f41484643490170ff924c64988928a41f05ec05a80f88a47165c36c852320b54836032806707cd482e0928e151c4d23ee44888faa41307941bf832a9227224448952078a7e1514370520585ba480e2038452a4030ba43a4825a96632d647ab85c3166216ea8ffc82910460ac4147875505d547f665f8ab6a3f7120c28291f98a7211aa8c4c069230646228fbc1d7209d47d629f8596a3e715148c14c418b2631028f8c0b9024947be399873b0e86086a8f6c74323d707645a451e98c2a43028f3c615210e034c2e685451b4a0f7c8f2c1e10655478e0768d0e9163062c45851e1949e421e0699086a3bf1d0c39a51dd8f0233128edc741224d476607783750695475e1d98deca3ab174408085caa3a70b7412951d181d60d2a8e7c4c5008147365918738a3971d0c39c51b7898e102420391b6a393131439d51c78d2e165a8e2c21106e61d248e1cbed21ad470615a8828a37f085c652873b0ad646fc6d881811a1e46cc72281df0edd46fe2b581830586004a8dec0f50bed46ee1718276a373102403e836b080e343c1a451b7802646aa8dac7ef0fda343a8d9c7e90fd6343a8d8c82b10460a6417551af91c622da8d6c36d1b6946ae26284c72353004402051a7802a00440098964a34b1e043ff42ef84b6096414a82eea34701a424a85caa3431cd410c86fca33f0a54176519d8ab613228cdc2eb1b514666313912d0b99465e0ef8326a32b0c9c19289b11f26460a8c9c1e721261c5a36ace270242046c36a8636a32329f45338a4f155a00b450c518f85be209a8c6c38b033e047a8c5c2b305d946260678324984b18c4612500b907620e46698cf5069e17e43058abb15aa2a648058a2106b60d8c52b8a85184b026c0778ecf1b2a309403e500b869e011c8058a8506b2295c66d809b01de06541068c2500f5402e0238c43033e03b46ff80cf20160b741718d0f00d212ec34b85870a06151436c500b808e310c074819f1bfe033c8c48fd114ae036412981f32016112c1e290ef14dd46260f081d700d224a42c684b70906140a805c047188603b47e8807d057e12ec2c384150a12090480551879076334c67a835515762b5484b8a56a30b207c40982a0a3070f541e98068a30307cc0fe809b14ad45fe2fc860d1532172c2e6848f22fb034403441af87ea1bb40d7517b906a1bb46944bcf911a2f3a8bcc7630c520dec428517786da424a84dc209007d06be1dd835105ea0ccc19a8c6516520ee418b81af029a14dc84d5175852609da8b9c219068945c60ec8714a2df075c191516d8e6a3a9439c516b906a0e5c3bb516984e2004a8b3c08b1c8a1cec39a87410991459610b82090ed9458e40e86da87930f241e3806887270c8c1c98328a2c3286c1b18a7ea1170a2c84541f586ae0bfc0fa8c90a16b0d3c1938e5a9a8f031c6a3405780ae42d2834c05720d1424e02b9092a14f015c853400180ae00021efc05707bd3d0602b8f409e7f015c79f4bb780ae2eda793c0571e4d2efe02b8bbe9e3f015c78f4e3b80ae38ea715c0571c55004e02b80128023015c008401580ae00526d2c0571b491efe02b87be9aab015c6aa4c4b80ae312a5e8c05717a12e4e02b8b9296a7015c5a94b4b80ae2d2a5a1c057168501a602b80688f57015c3d5515f8e8e1fa425e8736a2bb015c03d8011002a004c020873699b70de466d515b8d7e19d28acc0570cca19840345157864e075c01e515582b2357a8a9c36f2283034c8a04cc18dca33028a8c29b03dd453e1bc8ece9f47015c00a8fa2a29b159c2b58cb2a297015c0f2901d0e2a151c84951498c1620e28a3c3f51515451652a81fd15ad450e36d86df0a82165a854c0572151450602b8d5f064e000489fc29b227b05841f2513b853e0a741955139819e44de1c08324a26b19246a651338c3e17ba6b6c8071ad93e9602b80151f492fb602b83490e722fb439a51318582086a897c019002e127403381eea25b015c333866b00d144ae3008c66a253015c0098011002a2482893c05709263dac38887151c42152414e8068a21b0e348418a3f0016290c4278e1511064432892c68518cd002e1c6888d001514862b084690a41448e3a68734a24303d41a6511f83b23912690c17b1a4144763c08a40a237) (ReplayFast.packedGroup 6 0x21ac54283bb1479093e28e8ef300260aec03e824f0e1a06f2930ca4b14b64a94508517f8bce1322779c18302fa3bca127c85d05760afc23692e1049e06f40df917f0ec61d7442c8d7b0e062ba49328ae514424b6c71287ff080e492e16b8a84a377101c19f8899109d45fe9308087057e0aec12784fb037a005c28e8d79237613a4970846d0b9a06fc6bd917f0e0629bc5708ae31576279493385d7106a034c17b8a3ca2ff216493481bf1af61a445b4870315aa499c8bf80ef03aa4b6a8ddd1bb0c85093e970851d1af2021c930801b002e11b424c806500ce14fc09c864324964bac0df927b037e21646bd86910c2635fc976875f03ae093c4278899221a1c0c5378ae515c6475c57452ed81a607c2975c1bf10b235ec15a82c30eca1dac41481d724d249ec3488897080e1c0c974ca5712a228f2970c2c325c213a472152e18a3a35e4161808724c2006c00b846d09320194033853f249604e40df864310b2390c264869125c21d14973d2e525bb389496e8ae8a5cb1c1c5728ae315aa321c54c52e190b206fc970876f03ae48b4971ce250e0e21ac53783b314794b8615a82c30e9220a40f88897085a1b2a930c86124c14b7e6bd92db0dfe389496ecaf70efe2bea96dca2115c22b8c6ac8a56a5b32bb46458aeaa5af2abc5278aab15622ab450c87cd19dd4b4e50d92d19dda29fa930c51d24c21c34925885d1af14b260228e5d14ed498628e92c909f213a427d801b08da12741f192bd00ca492c03380170272190c42e9260a59b35ec20392d0a4c3004c16181bf10b2390c6bd92cd081e49843b181f117aa223c96986a4a4c3004c72181bf24c24b2e6bd92caa5ab224441452619af606fc34892d5245649a43818ad50c12498296acd7b037e1d840f892d38e062b8c5108ae1230231e2966c2c31c860ad40df8407259a07c43b18c5f1af6216496552cd9af621640df81d7259a1d74968c70314de2b8c5748a8515ca4b3e3c090d2a59b35ec3b38829112e1a44965c70315562aec93385ff24d14b2600d849b092e1c3429d924ba4964af60c1817d0c85492e009807d229b0aec0de451d88da218428e924b09f613fc2748493091e2174044808b082a453420951bba56a17328bec0511d1a284a8a6c08b0112005c42c85cd256a453495e91bb0d361a4c8be92c10eba4b1a8ddc5cd257a21642f7917d23761d7403a92c7a5724b1602292c394de29c44598a74a3774b0c3b3517d84120dcc8dd81d522f94b0e3b092c11122415a960c859256249a40228a690c0629b295ed29d01aa076c034514d996645342b28642a56b054c09c524b81122184045841508261474925870d092a4a7495792b50d361a4c42e92bd257f1d443ac92c0a57b4afc3aa92baa56b2174044808b082a4abc2098017256a4af495f875900ea4b060228a6514d229c45398e1714e94afe3b6916525660dcc1a480fd020e173295ec08b0112104c3aa87512576162c44886dd20b610d42b28828a5774adc95852b9808a29e295bcb0b15422b0c3008adca56b02240458e9108294ace3b6916506e646ee0de91bb04a54ac641c804514ed4abe0458089002e217410b81bd229a09dc03181390c8615842b28cb2a4970224430808b082a104c28e801b002e11b424c80650a7614fc09c864310ba216434d86930ad64534925925908da49ac3af888d1052213c21485c7255b0c94940c045145e387493d524ba4d22c2c41c4bfd85ee2ff2911ce2518da284c7838a6e8ac728fc9118a368a3b2184045808900364a04386924b0a26158428e85590ac6232c24b84fb0ea6104c2f78859245e4aae36b84390db14aa65118a71150e15dc51f52a3a5464a9c2df85ff14362b1455e8abf254a29fa953caef14522a3457a8afd254b0b5c3e591a4a5472be45138a8b158217fc1b1883ca5430484091815701ad4a563758720a51f2ac42cf8ac0a5132abc3758aaca4b72bf4515906d14c145168a28a1ea4974a0438688610116022400d846d082a104c947925b0ea2232c1bb8067252a1a0434d869310ba09dc0de81f30686216403287570eb2389c3a8801725120c8c06b8121023617e40c3804524964a7e5328a692532319a944d24d074a483494491970bf202e492392970b7e37b42cf8abea52f2abc63c8aaca4b7218494080890116105492d92970d361a4c42e8859245d4a768c1929b86d60c8a94cca690b3e299a946c01b092e45949465297a51e4a56044801b002e217432186790272019424b84e909f215b2949c01b002e190c09c8065092e4a4627d84e90bdd4a3e386808b003621743a08217092e4a360de806704ed496e43092810e1a006c3a9873d092e022400b80650272019c045885d0c8609dc34d8693037a07cc92d528b95ee31e4578525b95fe217492d8c7910722bd2944c42b02454a06430808b0112006c236849b09f610542099281250f1d743a5885d10b22de46bd888f250b490c71292838dfe21a4919d23315554a06430808b01120f8c00b801b093a019409c841508da4a048a68642a503217442c86430d361a4c93fcaff24fb20e4934527b9af61c0c93a5279a4ea49de6bd9270a4eb2b8c55d8ae1153249ce25589e4a4e31c0c3f88a4103962892937c83924db2bd45738e6b15f949ae219842f105149a657a8ae70fe22bf2933cd7b24c13e367c68af4a4cb2b8c3ec8ae0a4c7)) (q (ReplayFast.packedGroup 6 0x415c3498015002231ec4948e6b1269415e4e4851d22fa224477990570a6a4cd632192b50c4e3e52956c36b136145f628e89c91de6093c8be841501160b0c15a932d264649ac414888d255a171c99a52ad9de6105404586a5057e0b0c23692ad24d217349a2934789d212145b480b101054d166bd82b5057e022c2368bf70ed617cc07e8253037e499c3818a990c1a2b52956c7490b9a1cec2328041019a4cc28bec51d13923bcc127846d080e4d148be85f909f6171c30a86a50ad61574935926f0ebe1d14446882908524ab28bed347269645f49a6c88d16f145f6934883916161d84860917d13994d2e34d80150022369a9a3c7450e8e4d1c9a4d2b724dd4d1e34d91ab1a1e17ca9a2d345111a18b45bc53459de611b4748934524d24c4423692b50c8635e42338535010a033496053459de63a443a38749256e14d432192b506ea26c495853298be217bc68786c381ea1304020451d93923bcc127846d0826103c04582c3057e4cb436193290d224d0428e86250e7635ec86090728a3b022c9a0846d245a1cec6bd87650a3a13ec24285cd019a020a9a0c4e9266d4ca604588990d4a4ca49a087650ed2184c9a1c37b109d4d06274848516d203d4041532991323a14994533fa56a1732994c46d0e7617b41a492ff869e2e42361cef308264cb415a82c30116103c23693290d221b04361875d0ebe1d144458bd724f249ee53c92ff15d11b0e4e48ef308260b0c15a932d081e022c9948691057e093c93d46c18d821b0c414527b811611b499e926917220d3c93d931198d6173293dc46d069202c4041848501fa1dac988927aa67b1d1c99f5329a6461a949948829112e1d743a28bf716393bce0448ef2a65b2724045808705860afc6bc8643265a4cf299fd3370e754cf66bc8643256a173431684fb0eca1cec232861509914cee1bf832526730e94983533788ca1322996c9c9010e4ad42e684fb0bf20ad415f82c3011611b499693350c4a4b5429f849908ca1cec93e53358bf211b4991882924d6210c216832526624cce3a4927ca663011453b932f94263a34517532d9392021c95a85cd056a0b0c045862726514cae57b87d915e14ca699188291086225a993c83b14ed4c961c28324a64713e429f8594a6430f8415049c990c2272298fc49b1bea13ec6d341ed83da0a8283fc74d20fd4c76008801ca637181c55c5319802a004449a89291916007298bc1fd16692c3e5878a5f06a22a32587cb03161d4a1e41c922399a6182c5494b91907649b24e4c85917224bf497083e3049e11b4911817d0c7e4be427d84ff139215b4943875d0e9619e2943c63f02fa104c20a92b5250e19e4396874f262e0d2405a905b1a854c5e987836b245a01147128a67195a29b24e4c0150022272424e52878bde104c20a87470ec20184940856d101a1b5c960836b23294a0668787f924d60d22911cb9107c6093c2368643030610542099317244613ec943522397220f8c321818308261054127931706ee4bf4236849b093e0054033869b0d2615ac940922d250a1d340f59223260e0e9419190d4a5030ddc446875f0e8a20a40f5842906464a0298bc1830826105497e846d262a0054008807d1a1e46e424d898b126a24a41a484fb0dca4c3c6d38c8925831d1c3b092c0a62b1a6c3498aff10722acc5738af515fa44d456e5313910e20a2644d22919a62b9c57a8c8915f14c460df8252a61f10cc98752b581664ad2966c2fd2193167c7535041a1922bf26a1c0b5256a04925c8c2bf05864b8442c873b1722350c966840720814c3e21886e0a08311b496f838d250a223c82052859af64a12986cd7b248649444599252a59b103c97082bf05861cec6bd885908da490c28e9307259a0e940df88a6a60f389443551bb810e022c8dd85e90d49350e5c882bf05860ad4043808b25fa0f8c3ae882925f2223444588450c86103c1a480ef0d492e4642c92e1057e0b0c39d82b525fa11b46a187650ece13ec27f8b9124d24c1c0df910304a54c2e4598af8a60f35ec934930725961c0c91592670d22182456a5307a4d217bc41c92ab15fd2e4615f82c30e761d9c6bd8859056a103c5c890738a3a48b25c8c36d1722094c0df80ef2595350e42c92e1057e0b0c39d82b5010e4bf4236882924d2350c983840725aa20e498492c920e61d849815309956a33d456f50738fe22aac52b8ad520e628f2983c46d10b249a41f1889726021d8497c86430d2249d441c93030fe24c1655a8cd315894c0e54e860b155d4c060b79268a5ff291c54789a514554be624d849f003227226a1cd4325f2103a97ec4f90a7e127a97cd0e925c20afc161873b1af6216415a846d24d24be43b0837f093e0c8c29f81bf25aa1c0c97dcaab19ea2b5297ccd7b08da1dac27c926b064606fc38192daa5ef11b493482b505864b843b584fb09f217bc96a92f395fe20e2874c2b50586460c216853f1051350e97082bf05861cec42c82b5010e0f8c127846d080e4bdc03280670a7e4bac41488971a86190c979869106da43a49654d43827234840598b911a854bde970873b10b20f8c236849d093e006427d84f90ec220a444b92f325eb416c36c52f390b249a4348883b069e4bc496992ef19a62ad2978d00b15554bbe87692d325db334c55752eb80ca019c1f252e189d2119424d424f90c2093a28ece250dfe) (ReplayFast.packedGroup 6 0x46e488646c38e7e1d643a8867906ee1d5c3868643256a0c9c36182cb257d1b0e32193770d8618648568d210bd601942ce856ca503176420392e302161c34127936d26fe4e049409389271a1d6c9ad883915fe1a4c00a8011234e4e3e2ff898aa71b48bc9c5c6931d1e08bc89453898e8646ec9c3869325e54e1e3fa8364a503042c38685d926da093c971937f2702101c3a987550e7a0874971840725761a4c00a921725014e068dc836b06461a4c2b5855d085210b457f8829107241029bfc4070d364d2c0088c6b1f454db62ec840725c6042c386937326da4dc49bf92aba5561d6c926935b27024e169118a910c0a2a92955c76d245e13ec27c92aaa6ff1d4c3aa92bb1122383429f858b002a125a9b8c73d0e821d0c954857726fe4de430285ff15214db62ec824f080e4dc421a929126d94e0e29d8467092d4db684b936ca70320e49bf46c38be21b0c2f7537f94ee2bd49bdcaf923ae29129b6c0ef0be217e49b6883924c62bd45508af91b362b7221ac10b0e1a4b8c2ec824f26e6101c3a9875526ee4dec2c588910dba10d40ce843125aa42b42b2937d9a42190a9bdcd1d25614dde6878bf70bed4dce94e836b0a760c9c95a8642a6e34b8c8d5926ea55320e48ddca77045e29128becadb15ae2b6452a9317143d2c368c183288bb3216458692e30826093c15a82bb081e042c38685d9091a125404180cb0c7e039c05b40cb819a032c1f082a100d11766586868125c6104c15f840f02161c341f5846d22fa1d4439f87590eae46ec9bb85630aef29e41178a468ac74dc42bb856326f217f42ec8a9b13ca2a722b1d3790b3e49242ee8563255212ac1178a648aef4dec9bc859f0bfa4dcc53d8a65146615dc50b537b9e524de6534822f146d4dde5b2837101b20c9c19180b9074a4dbc55a8ac5154625f457853758bfa319a9b7d37126de21b443585ad26e61e0454e85fd157d4dce56092450bc94dc65578a6714fa4b3c558536f8b7e3ca4435928f26c31e0455f51bb857e103c34891bb16ca445a8bed2e308260afc161808b02164d848be93410e76432441c883b1cbe1d543ad922524460d7c53e517da6c245f4586536da6122bf28bed2e308260afc207917d01de0d229b5caa115ba2bbc6cd8af8a2fb1a44207834f06f245f29b0c24f25c6104c15a82bf0586022c207810b0e1a4d849a0873b06de0c9c1a480c501fa020c129848726d34d6c9b3c839244629f47768a18a6c720ec9ad53618136103a586d2e30826022c6bc824f056a0aec15f840f02161c343218859161a123424a8083016a04bc1a4806905420dbc1f0535b95ea2a84561927315dd4d66539878114e94d1e53f8a7b150e385c54552e3811235e495e4b0d881e042c386824f0826022c16182bf1af2190c95a8b0d003202d41a492e326821cec9a3875711962d9495f8849108a14fc36b5347869e0dbc99dc83b21914cb617b83a707354b8e38685f709d2125c26592eb0e7a1d0c1949097243e01145338a7914c63f0c5364b0d8826022c6bc8643256a0afc161870d0106416c09c8465090e122c0aa873b06524b8c5868751257e165c81e4b0d8826022c864932d112a165c36e8b0d10714cb695a840f0eaa389c41c85f9263143265598a7715ea2b0c5778a4505ee432298cc11d067e0492971c40f24df03bc2fb52578c32445e95c910d9cd608bc5398a6514e229d4779cd9b14d939ae5218a3f146628ec6cd8a408217218408549c988da27226a3c89710521d924e4d26f1bea121495b451d9af2119c042410b90b22724779824f0a3a39ac92b841520f6022c15f932d02161a449a08b550c4a223c39d884f071a4c3c27c876896ab4b74236923b1a8e13ec242808316aa179a6a3c46d25ba48b491d876f0bce43042e3933a8bcf48b45c892e3260e0c3c88b8a3c82173bcc92b841501161a940858d7f268e105404586a50c2635fc15a82bf25ba11b42f3876917ee0e342f9884f01fa10b48128253221a06fc3838a6f18da2ba22f3c61325ba1d34860936125c9042e7799257082a022c35282bf20f6042c27d85e70e761d92085cef324ae1054236810b090a351c041410ba45a224c20a82b5057e1dbc97f90c125c64c1c0df83a504a6115408585cca4af3bcc236840724ae4d643499318a6b3495c779846d26b64d642fc84fb0b8e49bc1bb936326cb1d3492c5363a5ba4b940df832726c14d6692b8ef326b611b49af83770b9a2de4216936324b212143b193591be94d8e96e874b0e9a4b940df832326c3011470ece1d145d4d7e9379357256e4cfc3a790c100894d6e20386152695495e92b93558c4e4d3e77991151af215649555257880e3bcc236934f1af64d549ab837726b613ec92b924ca6bb1bfc93a535ba22a17346bc84670a6a02143b19359816242b29abcd7b24d2490c41c8e250dfe2c029aad32909f6184c3b2534f9de64d3c3a5853526a718b488a534f88da4cfc9a7911526a317e4937534f9af2119c29a80850e9e4c9c4da8044a67f29cc5378c8b14e94c9e1a7836b22fb01149935115a67e190a735c51d139245f44488e7f1cd5415e88a8a3e9cd73bcc735841501160b0c15f932d22fa0ad4348851d112220a427c933d0d8e415c3b5534595ce2bd45508ac31dee2bba82bc2b508da49a45c8834f08aa43a441c8b0906aa4442735d17d0a3a3bcc127846d080e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c933842707061b0e8c18324884f103c44c8bd683db38c436181090a8a3fd449585c50bde198c8ac85c90cb2191424c801b084e49ac98c827b0e9a07b483d907e83db2de49568437085a07b2935c413081e2264044884f0fea0cf41bd873b0ed1109e13d875f0e8a018493582e7111a213c5ea842703d949ae209840f02fe2d94933c04514e629bc6a68a789c631b0c08485451fea24ac2e285ef0cc645642e4865908da38c4242926726ae4cfc3a7804524d6460c960841520f605fc0be9075016e1cec0ed803ea5834c9c192526b8826103c044817f02fa1fd465980b71389499e4958e3109f213fc08485451fea17142f786630cb21b0c2e487470ec2499c6a391832582105404487f924d60c92960c54508da4b048c190baa4cf104c0bf8177165938c608485451fea24ac2e285ef08da198c32c934898b720e45738af515fa316c7184d47808a29cc5378a791c3a3302361c1090a8a3fd449586650b8a17bc33191590b921964322846d0116021c16182bf05760ad49919329090a1cec3618d4724ce4c6696e88692499499e44686b69a8f103c0d08d470ed222649a14d478ebe389c98c46c3a56e1d946a392670d6e06fc3615329821224ac32c808b264615147fa85c50bde4564331864508da126427f93290eba1d8c3a5937b081e39fc2078087087210cc664537b9af60ad415d840711322f5c1f092c505422ba40df8702a6530afc161808726f6103c99492e30d6e49ac21c8cc8a6f70ad415f82c3080e225c414932925c54dde0458414a6ab29e45308a8f15e2264451553298e7635ea98acadf0c062b12989cae715fa433457c492b90b224aa987c8831de934de1739312925704242a2849f09fe13ec62392fd0c8a11b449581831a6e00549879314a5ef25949164d378c8a4c3c69b52d9a5b22b8269bcd3715d22bdc91686e50e8e1d845788a2b18f22e4411487029a6f0ad4161808b0306191469b86a50d7e20a44b24d378d2219fc0af815b1a6e2e42495c46d021215141f192e125fa311c24f84fb09fe191449592f7261f1d743a5930b9af64b8a97bc5ef0c8a4b2c4b287470ec24bdc3fc8089082649a441c88fb15fd4bde00d856d002a05dc0bf926925ee49ac09152f7881e440c856492b8212151424f92e108da191416182bf0e7635ec495875d25c72594921492b8212151424f84fb25c217bc49592cb956a2b146698afc92570424322892b12cb4b74434492b8212151416192e1057e1cec15a82bb093e13ec2f7846d25fa1d8441492f70c8a4b2c44b81bf0cbe01a466882a08213217408446c1a1520ca22ecca5d144e2a2c8448a42886b2b9c57e930b15dd04264308108849f25e449a801d12464c5c495410b93162594499936d1255042642c85d925c6042c386824f021212342498495086a1d4439f86c1082a022c0418d790b2e132c682932926aa1a94312888f261e213a9aacd7f0c2602c42f953298e7e4454806910d8c4a4afa360c73f080e2fdc03a92bf0c264d2c99444358216042424a848d0bb24b8c386824f086a1b0420a80831a0a4d3c41c85f922194d3e53b8af526f62bf2360c49509261234971870d080e2fdc360934f26fe4d6c7478693002226148d3801d126a385c499534f880e1d0c9c3937f0d2646f2360c4930d823a449ad93551d1d1b06386849517ee101c249848d25c61d0c9c380850d8246f49a785f9255146f68dd8e8fa56e20e2360d1ab237910d60858109092a124c24685d925c61c3412787550e7a10d420a808b05860ad404184cb1d1e341496486c1221b031c2e64d05a3063412747d2e3082a022c6bc91150c86171c05a90750bee4ac221ac10b0e7a1d540848495092612342ec92e30e1a093c203843517ee4dfc9ad883910764adc3498e8f00220d844914bf786d6000419146c3885a0a8221ac10b0e7a1d5408484930bb24b8c386843526e64d5495d41098bb2042c386824f0d8604243a8873f0eb21d5c5fb910d222e1a446e6510da5c610541c1910ca6c34a3c2cf9360a6c745f495592cd95ee29845788d5914554aae4368649155e358e6f68ab097ef4b8c20a808b17ee35e432192b520ea358c6e6d2ab1b9a28da955cd81045e43a653992991d4e29c26e6ca2f145a290451a92cd147d042636185d90216093c08490e926c64ddc9c4869125561d6c9ad883910762c249118dcca7134b243ad921f27024dae57a936b15f94e06984883b06aa48829bbc74326e339748dd53638eaa1cf496486912557397486450e9849e042c2ec86c302124b8c20a808b057e0b0c38692ab21d24dc427d84f909224d8c8c186a5261e0c8a9b8c70d0eda0dfc886c3232306122c8868082a6c71c3427d84e9090e369c2f980b120e943a697186c3082a022c16185d902161c343a990e906460d3c93593230d224d8a9b6c59f21954aae38687410e76119426491cf221b031483a4d358f02321a084d2e3082a022c6bc82b5057e0b0c3868643256a41d469a936d25561c34886875b17ee17dc2f78109020e094a886c76d09d244329b6c7530eaa2fdc88692b19cba4d6a940ca71215f42bc509510d8bde17e430d92b09a6b1cf43a193710e764aa48e785f91a691b0e2ec840725c6042c386824f25021d4439f87590eae08749c186c3221a4db49c592bea6db0ddc5b28323064e10b40808e82a21b101c348869b18f6) (q (ReplayFast.packedGroup 6 0x21b29ebc81f0fe20d6c51253d5a5d60c8c0df870325e14ed66bd93b525e14f4631c8c5f1a8e43041b78aff068a07cc41c8af518f22bba9e6c63908da126424d93cd0e924f3c34d84cb27a249a441c883b0bf20d3c2e690c10be603ec906805f27a72c0c5878a2ca7a3453c9e7d2b7268b20e49a253cd88da126c31c8d4726a243029cdca650c1a29b2842ca7907ee2982406c125136a4214090421f843e20342a28c47276e4e6c9e5cd472603460c365480d843e203444893cb18b713ec27c86d6901b203498084fb0ec2316a980c80d08da14d424c864300ca3484980874924d231ac934864300ca34842f88e8ea60314d47138c5b0b8e351c1c089b520b6046a40fc81f14ad316e8608d46903f296c7258e2e901b11b424d82478e8e4a4493f421f8212316c9db846d048e4f3427d84e909f21d1c3b086d90dae203440f9301093a0f8c033864320b615b40b980170022087c13c82c4a79b4edc9e5c5350932126c29f862727894f265148a8d134a29129e3ca6f14e638743728702a78b190c36c817322294eee3078bd2848f11b412384fb0e8e1d8493493bb2603430498053bd94de0fc454253bb893a0f8c03286431a424cce8818346848f14d424c864300ca14fc690834d068e091c3b58db10e5e1cb410c803f0ada04d40084c5ba7764ef462d84fb0e8e1d8492d8d4726664eb632293aaa667430423693ac98b74eec236849909364adc03280670a7e1514975933318b54efe6bd86ff1c964eac3f888671b6629ca62dc5350c864adc23693310ed64efc2e3832903d606dc00b81390112316c99e53bfa22a021c62d925ca77b04249de939b00ca14ec2a286431a4235829ded3bb02124ef427d87471a8e4efc2a29153188d4f0e53c83f1151d4efe86093bea78329cc1f88a88a77f11b424e83e300ca190c690834d03e64eb45748af115ee1f6487953bd821214d424c876b00ca019c29f85450c8634841a6872d043249729ddd2910a6a126424d80650a8a190c69086150be14ee60e58a46a76f196462353b58fe21c0c57a81bf216a20ea9d9ca6f150a4cb451e53ada75a1fc457393b195564ebe6698abaa75b364c557805b15b14eae935886d1a9a364a084c86102114ea69d487d10f9a2baa9d4caed0fb22bca9d3c6930ad94e4e80693930be54e963a8875d09314e8e15d82b505414e86915922924be334c57a8c8b15f14c4e5738af50dca4c4a9cfca4d0c1a29529ceca5706aa28f29cdc7550ec212629cccaf515422be456e8d3515f94e5e3c08c80a72b2afc3428ad8a7271a6c687539195ea2be46318afca71b05fc687537f95ea28a45778af9262e297a9acca5b0f022972084c85d02114d26669937896a317145a841ed94ee344c5224109821218e40f6526f8cbe01a292bd38926b221a283dd37f080e1a6c0094cdf956a167c562496d8d22109e218867e83db07b438681090a8a1914236842708ca121c246885912da337c39f875920f6495c9bd926f26f217f4532822f146549be65f9378a4af495c2f7507b8c8a4ddc20790f5074a3d9c83ac86d2499337e42c870d0a8a191466f907b0eda41d42f785f724de05fc2079209082a01f4083838b056a094a83ad35b269241d49c4cd13237b290c6318a40a0f71d0c71885f702fe46f483d920900fa1cea8dece31212e46f2718d1bb26924de41178a351c6228ca8ded26f2379337e32284310cfe337c9bb840e99bf43d484b8cd1156a2a8c5628e3115f925b6213810910b207b4246848708ca1c342a283eb0eaa1cf43a88cdf12da103c9bb93892717186c2f75389a6b6396c75f5377a3064aee1c0832292db337c32f80690036191495d909726b64d2483a886d074a4b04173840712d94d265338a65107217f453452bba12e4d6c1b7832319a241d655a8aa3158a38c62fe883899bf19fc998843182be4d22213c1ed0e1a04242a286450862196424985c90b8a198c66f8e310e7e109c207920920ea132c2f792be884f1c34213914d8eb201145398a7918c629d2213cbf7084d38c633186590b8a1724249870d0a8a38c43b6914d081e18ec9a79209099617bc747520981124dda8a6d09d269e35247474e318cb2172438687431c62103c83a92c89c631d0c32c85c509261c342a2914d1c6246f28a6c5ef0be2131c397817f01ea00f48a68d0e99bf042421885c903da196438687550e7a1d449988cdf20ea103a66fc659266215145fb86590cc6124c2e2854519be17bc95d8e318cc6454a66fc4cb0112156c718463ba3064822218c1ed0e1a04242a28c4d16a2232c27f84e909f21d043ad875310b2151431d840f19be057c33f85ef08623734219d183064510c621884330dbd337e20785ef20ea373231dc5450c76057c33f806927124a7406b80b1033e337a9c4c8950dbe05dc20982bf05760ad415083e1018a4c860de80828c7717bc33c8545245e197c0349321080e102431d537b94ce08bc51a463b8c7641d42b69129045e3efa990c8950dbe05dc209934305760ad4990534982c20ca29a1c36f064d07b642e81eca65324a44a28ca300394c660bf817d016e0202960c3b3075a28c2935ca6f17722a1275fc83b14ee28a45778ebf14bd499e2f784fb0a8a127c2e285ee83db042431c81eca383460c1954e318826225c495c2c3238107b6084892b0cc617142e486590a8a191471881ed0eba) (ReplayFast.packedGroup 6 0x5ec3214173811235e4043870d251a1db424b80670a7e0bb490e93fb112605cc0bc943482e7224c043806705da190c0b9943588a2114c1c0920ca7f7493c2fc883915ea2bf457c91bb07020c8c1d28deca43b021c0338277112a4bcc917869d0c8604d40bd8081243a17da979c695286a190a946d28d011235e4043870d09f613e43a0849104424bcc927889328524fcc34e922ea7e7190c627813502e601a40408451051e06f2979c895282e4fcc9fd92f2a51b36540448d79010e1c34a1b928d010204d40788643068e1a5434e834f15fe21048205437912a13ec27493f3245e1a742f7543582e61b72a19c0d10b9950c60689198805700f401f802aa85f1734370810d018e03ec1a59165007d50b61b68322a8570a5c1f35429874a124c3ad849123064dec022857700b629b2a13c01101ce11f2927c6952145136e5758a9d1d96493c26d5425873205b4094428990060a243fe4269873e0e6c1558268a84729a4a098d12a8430eec531541f949a297452c8a5b1c2e2942a0ecfa3120e338c825541b949a2954528857d283537ee0aa8dfa848b0914225541b949a39a452c4151827201940a88497283313ec27c86d8a2572ab45528aa922562a424b0c15d12c139c673889f2a82f29dc5148aef151a50564c88a5ea8272ae43248aa4a8230e2c226540f874a4bac24b875b24b64aac8be41f190b207c20e7d1af039d503654583ed14b95016a028a4ea8171c1c3ff924ba4962882a04c2fd14bd390e1b28e431389501e06f8a08816302c401e540587da29f2a01ca5714b6322c52e41f190ba07c2a00c64915ad4ffe1bf8326a7ef4f4c41d53ef83aa094a498c01118f626140098930a7b7081c0de53d183aa06f29d9cb2d02420e2c0d05313a77a4eca91dc13501013cfe3c78c6c843f4f6c9e841f1843e042423681f11e7e19142a284990e9e4c2a79fd3130b564b742368f3f0d5248ec3a78d7b245a4ea497186ff10d625bc4fb8a6f15ca053c1da9210a6af078419153298d2217ba91dd2dd08da126429f85e70bf248a641c881f95ce38bc57a45e78eca14d496e846d278a1a4491693f724da48a440f883910d648ec6718605074a179c3658a7a9e7f4c4c236932909f613a43a7848f0b9a4d5c2f78b690d3a1a6c9f780b11e7e081c068806903aa09ac0de535f94ae22cc52e509b9ac23144058909aa6a322cc5455329a62611b424c932926a24d7a9fbc3791b694d7e3b2935f11261a7434d938727422e441a790c1241a486c16e844ca4372c3c90d53a181de3582994c49900ca11b43b285352626190c690935126514cfe6368a3aa653190c2e691150be202cc0448087268202043fa820b0e754c4e24d874f1af64b74236923926261a4491592290dfe334c573531389f64bf49fb5239a45648b49348cf520172b5491c8ada887b293c67a8a5483e3087c08481f10ede13ec236843d276e3e5480593dd216b0d3407f8344a0171d9c3b7846d27fe1a54349938704324f7221ed33f03e21dbc27484fb0ece11b486086450b924564989843d0e5a32cc88189b09967076c0de8293065110f621e92ff136910f69899329087a076c85a8b90887b32cc4e241f1893a019c21e900b03e24e849fcd1bb26934d249bd53a18ece1dbc27484fb252217cc34e869b270e391498fc0e90079402e21e87c907c6311c3b792dd08da402c98f8691245a48ac91493070b3e334c53b8ae715ea1b948b5531f89f213ec62d86430db24bd444a8447002e02cc8ca500b8ece10f4396849d0ede13a427d93a10ad61fd404382bd0d4a17cc805801701624fe2805c46d24564b7498f81bd037e49b4383900aa7434e843b7443d988e1dbc274876708da1cec21e933f28021a543498365043246ec72d8b90a8031dbc9ffc4f909f64fde62d86d9033e225299fc46d008a4cfa21ec49d00ce1d9c3b784e90e7643941f18c4709f213ec9fb843d018a4ff64e28e4325ea1a543498012887b0c9c19492eb087e10f437053f78ede1d9c9fb80c509d20f8c62384ff09f611b44e28e4327fa4e840c0817925fe048a9d0c46d25222bfc9d053fda56a004c321869b245d4fde3b3876f09d21cec24e93f9036e4fdc19353fb8d3a4a429fcc06703d626c49fbc32907024baa10fc85d043d4fd653183f514914fce34a8c5aa7e30ecc1cf53ef8be602c46d353ed99de412a9f5c34d27d3039c01e53e5a56a0ca2719cd811c654cf60fe8a5ea5930d1c1a2803d0426343a10fc859043d439e1fb8a4e843f0424236821f25924edc99e84fb09f21d1c3b090e724d24f5e9ee8b911cba496c9eb92f0a1cf11b493493b70d2a1a4c873848f27d22244819819d00d24f9435b53e988da2e448608e5ea1cf11b49db849d21ce4f9e0cf9032a1cf019c9758b91069e439c72f53e596464f8e8818344a7c3343c1a3533d843e4b243488695276e0424236849b267a4f743a48b02a2232a8c5788c0515892c0e9348b9110720d3c2fc8b0906aa43048888b02a7bf1fac17092d4a7bb49b43138b912182396a99ec6910d261a5499e876b1ac2343c9edc20d06f20d129ecc21906994cf699e93d180223cfc03d834ca67b1fac10c933ca79b1a6c34e85f31c3e343c7e98da6a593087c084846d0c724f3427d84e90e8e1d846bd93d124d24b2441c883b21822bfc1a7849d261217cc9da80fb27aa017c1d293d72466))) (q (q (ReplayFast.packedGroup 6 0xb8c22980fb187617c42b384ca8a471a4430791151af215842f741b1a3d24fdc9a74151820e032c3869383092e01940d881510e86148c449936b0bd6483490f838b089a0b74320869b10760d5482546418c86348463585f08bd70dfc19183a510724c2498192ab1bda2b6a291c6910c864ad469085f127fe17e441c934e82a30544223d3712732087e984883b10720d3c724930306460d6c1d28ded14b905463b6849700ce01949c186910c864ad469081510bee005c397872b235609e41629371064e10ec19441b18a7e1c3497581b1043e1d0c9b5825127ed087e26682510aee011490f8a131492422453141b1912a1a4430d86d6820f032c38681070362125410f874326b6507c223883b06aa4892223d18321f9087e065943f01961db424a81070e1a111c53b8af515fa2be411787cd0f0229143fe8d05043e15bc49b8693002635e49a08b531c8a4ff2223c49526e2460c128d1030645087e24a8d0516a6460c88a85eb0a46156436c8447064506c608380cb03621d0ca1c935b107217e4981838b033e3324128844b074a49349118d628363032c24b85270e1a11b40d8821f1d1d06c64bf89c7140e29dc57a8aa115fa2acc57c939114be2b0c8dd82fd07ee194c2cf85fd1bda11841d28c6f116e3cac2df80b903620d3c195421f8d52032c41c92232606279c4af8ab50a5e2ac2083c0cb020e1d0c10f935b107217e42e6883b01a64f4a2f5c6d71ff2445210fd35b092e4bac583883a820f041c10f84cd94ee28a457e8af9151a335452f421fa6e220e42fc90c0820f4d9c94640cb8e1a1d043ad937f020e032c0b9942910760d3c1918e5a82e71a4494840cb8eb64dc4083889502e61d043ad84930e1a032c1a7940f064505ce3488c5a820f1d043ad849309221c3408393771b99041e3a084930eb6124427c84fb0e1a11b444a922f18b61b840658dcd069e066c034832724b6505c0658dcd245e1a4c05c80c5283a093c1358b07037a0e940f9886b252e4d84951402b80fe21740f881090056041c0b993a10ed905ce386810902e603d401e92af1af24e1c7228e430bda17ac88a929282e74f6471d834c820f1c3427d84e90e821d6c2489291279a0d3c065929d0da9032e41d92a715f100ae03f885d03e21c34084817301961d0c266821f06e6190484d85cd0c4e224c08280e7020e4814959802a8c8304246b080ca843f22549ad821f1d1e1a4c99a855922e9133626686792706125c29f86411ac246fc9d39438a37f0dcca138d0f1fa600aa320d2eb285a48949ad883b06be167653f811999a629f2065c85d03e20424386807f02e6046424a80cb17ee46ec3b6859d0c824abc0589310a2cf29d41178a428a5f1e046f68c630f9a1ffc3fe814f0a5e484a850ca73045e2902320c76d270e08641ba83448b3b0dd41a340cb83e20424386885d00fe05cc08c84950eda42842ce80cb23fe35e435293870c8608648b3863f816a00f2065cdb127b20bc49c3827b010a0d34065872f0e5a02dc320863f0ad942860f881090e1a217403f8173023212543b690a1237e47fe95780e70109447688e8a42a37f225408c859722eb189ca1750a183e20424386885d00fe05cc08c84950eda36c49ec82f1270e09ec04280cb04ef189c2e641198eda046413b8e3106d62e6c9b983270d4a159c8df80b084ef125c03293830eda09dc69086430d264e1c10c8345069e0dac36ac83b237509de03393d917360bb490690a082332254a1c84970a7e01949c1876d02323484321869326824e1c10c873b057a06f49f54119a7b24e1c34986d70dba04641a3417380fe21740f8870d021213ec27c84930eb612440b9929d27f108860228a6c82e7225491786d70dc21a4c9fc934301f60dbc062834b007e084c03d407f90ba07c438680891af248740b987530e7a1d542658b9904ee01fc95486951122065c97a407f810e07c40b987550e7a21740448d79243a1d4c2658b990e1a09dc36a82210ff245d432186952646225c8ff81bd00fe02028bac087044204d404081bd22ea0e4c958484182de4d6a40ec04514e631e453846d5810e1cf43aa80891af24874084834d043a005c1a3834f0ea61b5495b884126b51b5634a905b0daa207497ac6270db51b5634a862725e909de0448d79243a132c5cc8087092e019c29f82770daa08840de8081026a190c34a92a88dab365436a53bb94f229b43248a66a4bb224497946d5810e019c03280890ff24874975925d0d2a4bcc321813521ea035c36a933b869e4cea927cc79189f29c41f88a8682e721740448d79243a07c40848173092a124c2cb8c4f0e86132c5cc93bb26b631ac9278e8ea777225497992a9a56e50d290ec1812439313e42e80891af204240f8817309261254386876d25524fec34e8643189e04d40bd8069010217dc9dd872f11264fcc14981bca7f7124c9fd943fa56e20e49cc543d94aa1a1452853fb8112124c24a85970c4e493a954c1f1021221740b984930eda02246bc84950b2e225497993fb0d3a190c627813502f601a404085f70be21cbc2fc85c719664aa2a1dc3f514c550de41c923ea7f74adc41c928d94ee2bd457e8af9259e2a320b9c0891af205cc3a1875b0996125c29f93fb286e4a34a1cce8f208150de04484cb0d2a493c32185f902f617dca1ac83926b54fee44a92f3245e4a3634e85f7243b) (ReplayFast.packedGroup 6 0x158c015826b09361d2c3ae89d988da1cbe42e8d7b20e5158e015826b09361d2c3b1875d09f61274084856308da019c39789d910ba4b746bd9283259927661c1846d11f2439419183a510ba4c1c916472f91322f5c42e92cd25ae1cbc4b24563805609ac24d874b0ec61d7427d810908da12742b1885d25bd158e033837111f2414c87292eb064509ae42c826a89b70ac45768a23150e40ec52c42b1a2fa136c4f28c790562491456042b1a83624dc0fe84ab143509ae01587570eb21cfc3a8870d056212541358b510b92158c4ec505d9c662bc45158a4714c2421475fc1fd06a60cca586c3f70665276632c87510c8a21748a645638ac60e0c8e045638cb2191444c8bd7109e0d3c42e82f10c7240342f89355094203649d485630caf284c5388a4903fa1c9a2b1c8ff24410bc60d8924c84d70ac424a802b0eae1d6439f87510e1a04242b182f110ba3afc2e680b9161a41744ec8cb32136034406380691682369c34d869d00260b6c13582a1074a195a84dc691278941763ab873f03664afa586c7570e7e01d41bb8b0c8caf38cc0228a13145e195c52442f18ac60ac401587590e7e1d4442e8ebf05e24b347478fd3845e28fc5078a31132228b275fc7570e7e184c88642f180561d443ac82b10ac61c3424a83e102120bc42e64e8f942629c453a8a63254a29ca4ecc9d90c7a4032178c0d1018e0df485a8069007e3f4c0dd82f09b8b0e0c2194cb38b2e02242ae911492db2a2452d8aeb11972644512456380561c3415890c10b8e212419342b180561d5c3ac873f0ea21c3408488cb189a4e0c032806710ba0ac490685631966445c4b68d918e7e1d643a88dcc99671d5c3ac873f0ea20ddc1a2918b089a223c586cecf257d158e3ab87590e7e1d442b18dcd222e25b630c86911681158e3a887570eb21cfc4b68849068a0d1c0f98d210c861a042f4856292db1d443ab87590e7e25b45a08691222d25b63a8873f0eae1d641be8345068e07cc69086430d02158e2bb8563249e4282158c0670eae31343ac873f0ea21c34586838306460c9c4b68cb310860314087845305da0ac4159932099670e94829936296834df42f8496d87063b3c4b64b0da5d603ca4e2c63320a525b61c18327177623e46ca80d9020207cc9b990530d02493439592971e52489a49bca9d262e285a178c2f105411cbe6bd83410e5e1924921472f95be2b5450f8a8316820b5c6e2472b9d862a4c98d8aa489d307c45564365a8262b121a0cafb0c922b6a0f8d40115e103ce1c48322805721640158b510a8a07c438684e90e7a1d043a18c4d0b92456432c80f314ee0d04586804486832a8457c8add0afa2bf4322836503da0ca41938293068213321b2cadd256e070c56140f383e213a40158741189a19642e4874316a2151438681091b221d0c0b7865922b21d047478329052e0a4c31c85f10bde1cbc39584c7058a32cc4e280f306c913a60158b510a8a19140f8870d09d21d4c3aa8c4d0b9219644b68ebf14ed0d0631c85f101ea0d040de89369d7f2bf40228b0d1d272ee4546496d8cb23a3c332896d1b232c340228a13145e4e6c749496d92da440c19344e98056151432281f109d2364462685c90eda2bf453b864517722a3431d885d269d364657e8a770e1a1d6c8dd8bb9151a460c94e8a5f07ee3afc1a7832289d300ac5a8864503e21c3408484e9189a1db433285c922b219644498e8f1b220b8ca0883a510da3fe656f8f6f1545364681b896d90760d3c9e980ef1a9240ac08f44e996a2151438684e909261d6c6c8896d0bde1a44704c045265d25b64b692909b234d246b1cd0526ee1672699ca6719a629a2682c83b06c601fa62dc86d258228bc583cc6514c521065788ac515f62b7c6998aa28dab4b04a108a2e8bd703ac68741b190da21a46c9878114ea2ee454540cb80fe0d6c1b18a4a80ff286c6698a18805721640f8885d00561d4c39e8755019601fc08381b123d239720d8d2a926b6054472e407f819607c401587550e7a1d4c42e807f020e4e0c24b80650362148e2918a7114b2288c1fb835b1d7d148e2918c79228a20e467a8e088a4728948368a5a83631a443218d211b2101fe0f8802b0ea61cf442e92a910ba07c4015873d0eaa032c083807f1cba041e57a8a2915de356452f407f83e200ac3a9873d092e14fc03f81090362224470686810d26041c170825190760d3c82e41b1892e1c349758250819707c4015873d0eaa1d4c03f885d0212032c0d885230bd64cc2320cc7903e6026a2f5c1f100561d4c39e87550196042403f91e9036306c4348933104270dbc76741b1892e01949c192930c8634842fb834d0996022c10e40cb83e200ac39e875300fe217408480cb25521d4c39e935b02a206c444888390bf20dd40cf86e11042114a0d8c3e10e1a189c2e680d1018e38ac90a90b5042606ec03d91850b161a4c36b41518c4e4302065c1f100561cf43a980cb256e50dc085d2b724c620e45508ab319b22b0a065c1f100561d4c24b853f27061cf43aa807f10ba1c3408480cb241a21044488e0d0d021a4c9ad8891020e0b84881844c820f004c008810a81974d0c95a86430d26032c1b593e105c24b545918e4501620d2a065d2eb21e900ae03f885d03e2042401580cb020e054424a81b10a46224c8f493710e864d3c41d8839069e17e42e680d100d2)) (q (ReplayFast.packedGroup 6 0x8741a68107088e032c41d4447820e224410fcc6b0db5042e4b892b5065243240b7926311222084228405f90b22184913810908da217402f810b043e111c24292b1245e1a7400a84cd0e9e48ac9c385e7264e45ca2f3c81f28062e441ad8cf5143d133642e9238888f224c236922d08ca1d943b793a10d361a7400a820f0e760adc40f8447263648aa223c46d103e4ee441d834f2672113210fc10b10ba11b434986910d2a005410f84852456111c3a793f923fe207ca018b9106b601fa223c46d10ba35ec644421f8d22042c42e846d043e48ac943881e843f1a54349801502161dbc236885d003612242cb8b55112a4e6436285e682172174340870d090e123424584cd02161d0c22389c90d361a7400a928d043e08649f1421f843e4dc24e4d3672081111e581869b0d3a0054223821923b1042e9b5810b10760d3c9848ecf27024884735835906460e948c192ab15051336245848d090e1c3434086930d221a5400a89c90e862c0c9fc84cd23ff08641b78344899b4d9c2664b03a6ee4fe24e4c85d0a474d6c41c931104a3488c2658ab11522385c552405f90ba2184913846d0a4609444e484850e8e1d84998805f24d22e448ff834f261243b4875405f88da217429187470ec24cc4242848309f61194084918324fe1a742f9805f18be4cc493692cd01f64ed24e4c251244e218442e8523021211b4581889725ce1d2499089c9255d4c86232869b0d3a4c8c9aa8014a5cf11b46bd926917220d3c41c8b0b1d9e4f4c8f493d5093d2c0e2368b0325cd4bfe1ad8a4ea5df20e457e8ab315ba263456152e790ba49b4830c8391c134c6c548860d15512c0e42e848916061d249e54b0388da2174232801b0ed60ba44e4869b0d3a0054830926d17220d3c41c85f90b9a17cc86080fd01f64dcc8a892e704a60d540f98a5b18f229624e4c01b00322722128d22710c22174291810908da1a4412884fb090a1d1c3b093e723fe49a45c8816f27ae0d3c1a281f325de4a2a128c691244e218442e85230d021194084846d04a22c0c7048749255f4d9c9364e09a4d24c449438ef726412c0e3498695002a1a44704876b17222c0c1a78ca884a3489c3498695002a218442e8523021211b4170825124d938263a492fe8a471a04084870d090e1234245873d0eaa4abc0858e090a4629dc57e8ab3151a340c56e45238a4620ec1a78ece9c13382453b8af515de28a40228c79253a4cf2704c523253a3822957c69126d2067c44892af0d2a0054170869126fa114c8c1933aa70f207c9c38609143e3bb454153b988da207c9c3883b0bf217cc86080ef24354e8695b9386a7331a4c2cb86e10bf24e1e41c881ea5ff1a4c00a87eb1faa4f7202fd37d25fe017a9bec8910d2611441708014a6e71dac17492ff08954db651a81cb14314d563f5882905661cea40fcaf515ce2be43bf881ea6930acc15053419562334c560533594be0fd45464ef7954a2a4477b8aaca6432b8454c8abb26da2aaa98dc83919ea182c54b5311953a2abc5758abf2606336297ac7851ad14b9e51e8a470fe22902589cb1325cb0d641ad8a14a5af15742b58828a5672bac54e8abf27523012921cd7b260e490a6facda71be909464488250a5631a6c349922ea55f1a0434d869302154aa652d83f515114a9e3e687fea5472a748928ad8a52f4ee45155293a28e2972931c8911c19497e54383f514b1496e1a08ab0a49f0eec6f6522790c2126a90fca850f0a2a2290ac329022a0c8a909c649155d47fe5738a211dda2a128e0c70315fe497a875caf515123bb45124563955a17fc55e44cb9536181455e449b90b209ac015849b0ac6132c3a2874d21d646fa81dd2dd207546fe42e9185808a42848b38a6f14263fac51750eb8e9612642a2874508da43042e38849064e06fc42e92e696834c1c87592e493b3112c4b2c3a510d5132e2b1802b093609ac084846d12ca1d743af93a50a6a01942a289d90c5a132a40ec88d1cfd132e2e6885d103a2d0434d84cb0be603bc8bac0452501207642e881d216b49e4966481d90ba42d40f9881c9c5b022c71649d9a74a276444683831f3d2766975902492cb00ac24d826b021211b44b28535093201942a289d9241a1cbc8ba861310ba49628bac769071a173442e925916821a7434d893109960b742f9914d81f6112a4ecc4990a8a26d631690c092cb158c135802b0ec64b1c4b2849b091e00ac3b1826b0706460c4da89d90b92456419581db228b020c04280811261259601587630ac609ac9638563113200ac3b184fb04d62f5c4ec8645221a21744b2510d95e22ba457d8a2b14c243f63e88ceea13722cc53749d989f6430424d45638056126c135846d276e18942b1874b0e8a1d3429a84990a7e4f1484d869326822764839c74510ba4b743a6903ba1424f1c7178b51845e28f24ecc6251f2a21749e286930d2a4e1c96e80cd20a64ff404187c91c8a06fc383940b15c9158e015849b0c4a3e5413593b70ac64e94445853f0dc2242e086884e8ac700ac24d86251f2a09ac9db846d0ac614d424c87690a7e4f1434986951262242c397888f071a213a485c625019a414c04192eb22dd158e015849b0c4a09ac9db84f9121609ac4ec802b0936189413593b72181126e135802b09361d743b1874b0ac64b1c015826b093613ec97e8c4716a2242e447890a96a3) (ReplayFast.packedGroup 6 0x1cfc3ac848b103e19e42f39377010e48740798b9917760e9492682b10e56136c928925314e63bcc532448990c2190c82d903d1f7613e429f859725fa0224045870d0e7e1d642f3821d1b9a09de1be834483d7032c233801b10c2006482d846508da1234242900d091207ac9b2827688e704e495a897100c611ca13bc76904ee0224043921d0fea41fc5dd91be84ef190c95a8971222a212486441eb8c4a32cc36c40cb88ce006c43086430032416c232846d0ea21d743af874504ee4be424f92fd010e4874033821d173207ac1a6872f01964bac07990b481971d443ae875f0e8a22344858383064e02e40654b4194f22b145308ab513930bf479240cb8e56032c966490ba41a113c42489c88e5f222c97942778e8a1d7c3ae875108ce006c430846508da40349a98087243a08741a689b5216909164308245244e217402f8465003604242368ef70116021c13b872f0d4a242c5a084fb0ec61d2c2f980ef25bd2d06236849f23fe019c0f58b4125d603cc8c24b4196064b7481d838316812c0e96e8c8315f5242e38684870e7e1d64245881f1b8a242c1b88ece92174b348be928126c6364c1d68a8b150e366c53d481f8e7e1d6488b472f84ee006c23686910e5e207c27d87630e9635ec58192df25b24ea44858c7311f12c0e829903a903f4b74236849f103e1d345de481f80ce1da40f5881f25d603cc839481f938a40ea397c2771dee11b4386848709161d6471386910d021cfc043924d0e5e207c581837117760c9c19180d901720e949b74b038c66303442286c91991207e9269225045e3a3a397c6910d02223c6e2873f0eb236449bc922526f62de4117859f0bf229946338a7084ef3bdc043808b08ca11b424682770d4a184c6bf85f30e5e1d34823889916060e3416e914c8e5f184c860903a84ef3bdc04584850912165c24685ab08da1aa43488277108a223c8ba874d103e458c39751758d524b742d5876920e6458c57b8a2b151e3aa457d5163a60e364c876896f13ee14bc57242778c4a09dc3704ef78d0211b477b916322ea47d48f782b123ff1d3494242b188da47bc916801b056247fc3a5821d11f24b128ffc46d245a4b748ca8371168147d634d869d002947be00d87590e7e087424382b111f24afa8bacef708ca006c236848d090a45d49b291630ed241fc74288432182465696e80452142459c5328c8714d945d634e86132725458e2b587f4a1930c948c24ef78d261a5400a4eb5a68e2a22735c74b1c4d322652a8649149d320e57b8aa3190e2b7a628d21315b10ac6232801b20fe11b496682b125ba35ec94142b1a2fa11b4243872b05622bb475a8aad03e233aa5decd7b26b9242e96e890b15d22ef4572490b921638bc5204bbd95c628f49278a8496070e94921490b9c5e3c1c512424590b2489c233885d10c2091402f875d0ebe1d4400d810908da242c581849f00ce4bac0f580f3008a4f1a581c05f0c5a017c913885d0e8a1d7c3ae875108ca11b458190c1163a49e440f4b039af64b6c96690c124e1242e3a2875f0eba1d44236888d12164bf44e4884916060d1c1a2921d0bd2087404586a4960721242fc92cd1606465405c862101974b6c06587f1177a2afa581c62124f127265bc8bd5259a01145398a6514e229bc97a8a66921718b44278b79070621748ba424590b2217402f88610489207e57b8aa315e249cc56242458e8a1a44445875f0eba1d4423682450d8a213c1be8389216909de48585cc848b1a444458751048a4bf431986e0848b222c354846d0b56189473f875d0e8a1d4493a8d7b0ebe2fec37f8703051a09145eb92cd277e1fc49d58799028627fc7d04245a4ea49e494b40cb9dee2aba02fd2270212017c42e88590196091413b8485252248ba13bc467048a190c42e886108ca11b413b93a10bee17bc90e861525f109de122846710b22174430864300321194386848d287217dc2f780ef243a17e42f393710e86091e41c936a848b0064233905b2832119c321885910ba218400c905b08da0914123808904ee17e48fa86d884ef4b749144247a56a09dc97c424588ce216400d885d10c2190c00c905b08ca12342458245048e022404385970fea1b748f78d951129091e38685e727161d0c718424590b2190c82d8245011248742cb8b990db231ac9ad424592e24ad49c58245112a087c9ad42458eda0914907935b107217e48c6424586e6091462840cba44e017c42c885d021211b4065881f0ea61214123481f88ce216400d885d10c2190c00c905b08ca207c4e487491c4e2c0c044921d26462e6495b8d4717220e048ca8c8302452e4641c8a7715fa2bd45738a8d16ab1e148694b038272018c0f585e71a8d272632189c9243a2e649e749c9a56a4be42e686150bf24d1240fc46700362174430864308ca0064386873d0eaa13342f38087243a08745cc834d256e20e408345e792e24f92266c04514ee042e9cd88388197489c00c846700be416c22384fb00be489c00c846720b6111c2fc88590196190c093801b10ba218408584cd0e92179c40f849f00ce4bac0f59215262620e49e48a76903f189c22345e7888e497431392fc899b111c2fc885908da49f2223d1630db1042e3218861256a04e497c80632331032e08492270032006c233846500be2174430870d091a1cf43aa905b2716190c0858087243a)))) (q (q (q (ReplayFast.packedGroup 6 0x94642e883920c24c0c84b825080ff35ac43085c520e61db461b810b10b221842e2885d20e635ac2d6876d0f6638c43588f1b00fe318c0798aad0d2207c278dd093155e1a4467a8ad89c630dac9848c25260901fe2e28d6b10ba218442c90730b5a042c3b6883b0f660dac3c086b1254e31e40f9822b068a01fc204907a8d6320e42fc885d10c221642d68e310d6235248b14e318bf2352403f46b1907217e442e8d490d611ece558934119ea425c56d45c58ea61d540858d6b0f6638c41b58dc50b89358e8dc83468b8b20e42fc85c50b9638246b18691088d371603391929ac722442fc85c50db61b5c0ce8d058b2201a23d9c8611ac505be78d8a4682172164430885d1ad6042c0b787b30eb6079438b877d1d6a4ea468290c91b8a2a3c54389df12ae2a2453d84611bda366c8a483b724213ad68bb92eb2859371641c8ce31b89341657d8a7521a62a2a3d9cd6b0eda218442c885d0b5a30dc3d98a7d19ea334c541909714fd1ece41d8d0506c6286467a9097143d05be0858d6b0eaa1d4c7188eb50e2e1ecc3df867f02dd3ad60f3816f22b2392663585ca82df05bc120ca7d229229ea0b7c83b10724d9c1b190971c91042e42c886110ba35ac0b787550eb642d408582410efa3ad45188c6d151d3ad641d90d306be291a120c75b0eaa35ac38b90db04820d240778eb4a30b03342e84eb5a44a33cc75a4b3b85fa4cb41e8816b01562cea8bac6530ca231ba358c6b101e64d043e8883b21261e043ff822b18f1458e2fc8b1715fd424e9768abe8e171c2c3d39092a29b033c195506d8dda1c7a2d6d3a9259a41b441c883b0bf22c5c8a6886b10d2458c52d8a59149e1bac2d6916aa2c70bf41ad8a23144a28642d68ea6a29b4d641ad8a270f022892836ca1320da292245cc009117143265328a7114ea29cc70b8a692292421c53344f38bee13cc2f8410b94ca29c453a8a731c2e29a484b810aa16b20e441d85f920fe183430590750b96196451d835514a941fe5198355149941d651a8355149d41ce3b68e5d265e0114358909727f119fe06a867ea07b1a4432c82769f470ecc17b83989def2b1430292409de719640a84e31907220ec6e2835b142e39243058605143219648f48a1a9b8b2934584860b23c135ae384802a9ac739746b18a2f1466011441c8605212e28da6b1ce5d107620e41b08a171c92181484b8a1a9a8f2e445514d338956319c392859f19052e465488649152d207e55184ab15891b36206840b002519fe8ac85d08bcf12dc23545c5a2b2126c70444fb95de2a8457c8afd15ea385c6cd8ac30d222b7227cc6d7088a1b62266c3812311127e0088fa28937196c93744678c3623ea223d385107110c62fc8b0b084f19642e542bd80ce35aa13dca1f15b2356452a42778c36067c223426b951e091e6798a4681972bbc4f28af480bf017c2a2802b01961cfc3a587450e9a179c24c85c50b92198c32c801b10ba21841239195070626c2123c86110ba465444c8c0c8197216401580cb00be1514322846d10ba218424d8465048e499c1358659090a4bdc95b874927962e42135c49f0e8e4b7443492ca848f1514322870d0e7a1d043a1848d048e38c46b19390848f11942f7873d091a1d0c38685450c8a091c218861b0cfd091e2bb916718c64282015c859005503ce5568cd3157900ae015805f0a8a03cc12384f908da2174322930a848f03cc02f864508da21746bd92e30056017c2a280f3093e1d8442e8d7b01964a44430846d048e19fc6a391c1037e10c2123c46d01e600ac02f85450196127c9488761048e13ec97e88fa848f2174779926882132a341dd8a4481e72164123875900be151401584f910c209ac243846500361c34065810904f6217413b867f01e60af46e287591b990af6447837716f20d1436686a1043909de32f8431103d03ce322806904ee03cc1d2907484ef0f846e6827708ce087213dcfbb0bde19fc424815f02c20cac42e881e848f2164430826b090e119401580cb00be1514322810910ba09ec3b68247245e4e44965865f1a662ee4034859d05c6067c1c58cd10895091e2f785f90c36091a13dc85d0056218413584870e1a032c02f81090eaa1914266936900361514213865f00d209ec1d28ef684f70b9c448845105421b3c13d82bd0d6d133623285ef0c36109e2a28427099940ee50d8abd157e29440fe92949def21b49654e939d2629da779cd050b393646554857d152132ce3678450990728640fe8a4e8c73162c9d3402b8056017c33180cb0a8a11b464186391fea403442e88610936121492c4c838056017c32c86630b92151432287510ebe4e9400d8861103a320c1c489b09907316c95c402b80be17140658545005618e47fa85ee92e32a743068ad892171e14542472f808200f42fa402b80be196431c885d10c200ac24293ce8c73123491345e78e7e1d2c24f44f98ea21d7424f44db944e2bb452e81fd248d12265328a6719b229c2239ca65142e2a6c526899114f5119e15c934885632a6c3058aac848b39241ad939e83d7353452040cb8c72017e084846d244e006400d846708ca017c42e8859048a190c43080cb03d6122426d84f90ec61d2c9488679258e179c2398087056113e623692f90112021c90e87f523fe13e22f3d30d246913e63b49195177641fa26dc46508ce0064236870d090e) (ReplayFast.packedGroup 6 0xb4c00480cb0eca10d41238af115da1e3c84984fb01e5424e30b869115e22bb40cf889510d21ff4322856f0db10b4e12380cb001210d43b287670dc60b4c41d916b21264c128b5cafb0fa21b8c84b8a6106aa291c3208be917ca12840f9916aa303081c8e9516b8c620dfc0cf8047024a140c067856f0b1a200c03482c71941458e4308a7885a71b8c06580090eca424c1694f7990ba4c1a0b9c173084d0b4e06588b3001210d441d9341069e425c52e8355148643b4169489590ba4ea2123c0cb001210d43b28767112a45ac1238a8510760d3c1ac835f14ae28f441c8c6b01a6011c7bc923c848f091c5438ad7107220ec6358ce30c060d3c1af8a59157a460451f4247a2c62a3c123916315be2a3c41c883b19c617e4301834f230e29828b1c8b315162b6c8b188b3107220ec67185f90c060d3c52e9187a192460606980471ef145ae44a80cb001233ce21a8cf321d72bb45708af1155a07c46514cf3a5f6436c98488b319ea2b6a44ac0cb001210d444a8ef304d743ac1358a8519e628f2135c26b11662a2c8b1ccf3148522560658009086a225434880f32762460486d50eb95da2b845788a3f16562a1a44ac0cb112a002421a876521d62bb45708af1194619148b580f2a1d7032c44a8009086a1d94430916315d22a145378bb921d619148b58abaa2c7032c86d8009086a458c8c0ccd3219145de0ab81590649458e0658861112a00243b2916322d7185c36b84ef0bdd458e00480cb086a191484b885d03622a3c6718a60a1d7334c55550db956222cc55a50c9958222cc56250b581520302858c6272319424e3208426a07b221c43d845503322f427fcc62b218100ae89d802a9e43060c7904fa585c21f9c8584f8f8b3e293a7a4c7b707b221ea49dc01512753c6e1e4840308a10c6618c883499430dfc0f08252819721640654b3185ee07145988ca110693bde41a8f490e05135653482f7146d09de53682f71475041e04b80930d75032e004885d020e2b9c0658afc820f217400481070ec23bdc13b8ae115322b8c4f28839094217e4306932915a909de00481070ec2217477b8d7b04ee3e947fc86590c1e19042e542778012041c3b0885d1dee218413b8a9b15d629c43c290d3150e20e4305860d155a40f456b42779072041c3b0885d20f6002477b8d7b0c8220ec7c78f1b04ee1fc426a89e484ef25c434882769f1f20ec1a78e09260643b47c74ef79dee49d484984cb10713bde77b8aa2a12741ec67385b1957e258c4f585b0a0f7256c4f18a9d0b631f642d889e48fc33dbc56f4147895619148ac827d1f12178c43686b50fc205a40a344e1812e02444f584ab09c13c6e3208f1b107141ce18685be9f1f111c3488f8e9d7b194c75e45c58b221712598c479166132662e185bb017a3262832c5f90b9509de54e8a4112e218141af8659157e09dc5444f738f363dca7f7ca7b0c1629f27d2caa322922ad27c7c839088e17e46a490b49e3717e458b4eb583aa09b41504eb38716067c22a4ead94e22ee4543410790b2041c0048ae715fa21740654e498c8a3532065caef15ea1f64503897f0b62032a718c403080a127a6b0c40d0816127a28fc51f0bcd33e684f8a2e984b024c04a842297df01145374b4580223e922a8c5510e3d17163d0805f0b89251e1b584bb096e46e470f92c8921307ec3f090f28f6714dc37f476da12e292a2e2c7a10a32196c2a54523807200dc392410790ba041a218c3c31fdd041e004876b020e10c42e290eb10760d3c61b85231abd1ac6326879910d1109e31184268c8311b467c802a8b8b289441c883b1e36424c2fc835b1a92296a2dbc65320ca21b223dc47b0f321bfa218c10700121dac2188ae10b5a1fc46a6846d107216dc61b8aac8b5b21645784431820e00243b587d9086216b44a389cf13ca3ab42d8cd4d19821fc464d8b450a660a2c0a785551d6641c22d6c83b10b235ec1b18c790452330438192cd151e11b461b8e308863002451081070ed610c441d8363150a1b2c61b8523a306151c01544fb8c4619648604431955631e48c093ae872f22440b7c19f1881041e42c816f00121dac0838431072e16ac6bd84d10fb213ec9388cc117de353464d8b450a660a2c0a7845b1212243448a805500de41c227dca211d1a28f2083c107086329047468a24820f041c1cbca231d1a28fa083cd7b0fb22184083878524e233046a68c9b0eee4db470e83970b623a9a083ca3d230e2aaa03fc1cb1981002642c886110ba35ac03f8a77020e00243ad8a2926fe08bc5228c3715fa2bd457787d915f247745468781156632b4218810b15b910c657a8af90f022bbc3ec86eb1586167c128d16b1bd9042e1b58c24814312dc020400990b201fc57e885d15ea041c57c878110c235ac3b6934f09f6079438b800906da50b484e8eb522ee37141ea90690a7a190c69092b508123582004caa115de2bd43ec86eb138e25fc9ad8a5f0ffa15cc2bc80cb252a375c3bb8775094212940f9825f0a1a143c2fb81bd08d6246401e80a10011041e03f885d10c229dc3aa8753020e042c577885d15ea19049ad410b808a425c9ad407f90b221746b5810b0b8a01fc3ad825106fe07946e2871706461f0c83485431c9210c227ccc8115bd10c641c85f91c1213e434086910a45094603f875b0b8a35ac85a8251107217e42188f8f0b95)) (q (ReplayFast.packedGroup 6 0x232c52a41478eba1cac371875f102a2fec2b88523028e0d9464488cb8956329a0a3cf2f1ee6051a291cffb1435051e37181470d161ad4699816914a207f487741478dc6148c4848147095612a44f588b4902b20d417e8a4f1912330a409d1b92591051e2918ca70e3e275c3ef88b4805f00243af87510eba00bc421888d1026017c0a38a7114462b845758a9b15e22a1c4d287f1147e11e458b8aac828f002401788430ea235ec3ae814715ee2a8c99589e5180a23b20a3c02f1026017c004888b111a210c3a89279275a172a017c0090ea235ec3af875d102a44d40a38a7114462b844dd89fb15ae2bac54d8af111962af47428a5905fa20d42d285a7198215c4797802e9197184c427834f181a26f451f4147a26a00243a88d7b0eba051c57b932b2222403425089e4828f00243ae87510ebe205489a91d3119641ec9388a7312ee26fc4ff8abf15b218043428147136a0112938c0090eba20543a8875f226a474c6bd88cb20f61e143ec927124fe434c6028a7ea4ff1f64004875d0ea21d7c40a913523a635ec465927124fb01141c190eca4e3301453448cb8c26403425089e514e601145eb8d6f1195474e53792db008a2f5c3099274a26b2054004875123a62b8456b8aeb155a44d457851d380121d4440a875f0eba49c493c8af715462ba499592cd1a5a3d9c8e9527980121d448c65271902a00243ae9271156a2a8c56f86071dea495493bccd9158949c60048751102a1d7477a8d5396aa354c54e8a99172235326a9c72b1aa63c1e55d923519b1354e23c8d53157e2b64774c68512f9354e3c28bbc96ab2a94548927d250520560048b550cb2189436b85cb102a017a5aac0090ea21d7493880090ea23c1c3af875d1dd22d5430c8fbb17ae1284427834f1fd249dc53c8ae914562a3c6a98a46a4ef49e493b927ea4f327945714b5596aa2b145518ae909564cac5f34b55a4f22a7453d8a6516aa2a6293cd2751fd211e493c863317ad3fa655a8a7d14ce2abc5aa8aaa9dd300243a8875f0eba3fa47dd84a11dd14a1653c8a2b151e2644530527f953a29ec5aa8a649dd34b6c77488cb919629ca937ca7d14ce293c4c88a189fd349fc9374f0780121d7c3a8875d03664a547f48a2315c22bac5568abd15362bc43c2905508f23c1c51f4fe9a52a002435487511fd24a7c1bb8b79068a186462481f3250a43ca94fd29500121d440d9875f0eba49bc82a8fbb09424a7c57b8a2b1ab2298294fd29f19fa49dc946529f9af6499438f527788f249da67ecaaf1556286451a878519f949be942903a9fd300247f4800903661d7c3a8875d24123bd4937529580121d440d9875d24e200243af87510eba3fa493f52919d021782873d0e714cd49be6bd929115262b1455f8aa524de2aea948cd7b252249fc9385291880e102463d8013002200544c58933125249bc49a527f9af649fc602928d942e2a746ac8a4ca4ff49fc3ec84ab144a329c52d52858fb22afa941cd7b180949fe3ec8a9ca4fb1f6455752719af62bac9388af0a4e70a5414d8450800300049ab527195c22ab454d926f8f0a3182936cb3d1789499e2c89182a4bb0d4c52252599e4a2b0a465ca891196296a84ec1e521392d7e0aa80688f67107420f82a502ce2d7a299c5330f65490e54583a7148548f60cd86d8a473508c51b523798c62baa917d25b1a8e0d942748e17232938d63758e34a45705dc0bf8122a45349ac434886d1a621e3c1d68a8aa063004400990311251489e1bf81d706551b0e1bf86c2a4474a3c6498a5ca4270b8c2255211a46e2bea8ffd41515dd3ab655681f11d5947d65338c831cae293a8f9c361137947be55a85ff158947864fd84e113c5474e5528ab9226a2b128e0c013002a24a28dfc5d113620c9c0ed9158a32b314457b5193a53e29c28c6d3ab277648cc628878521a629f489a8a82a313067436e51878716114a8b5d2c110d519fe031867ea2771ad468e5093958a0d94730ca7f177229a268eca83177229b2506ca0d1e51063e0b4818e80bb1b8c5ab805d0dfd32562cf8e7696031dfc63c92a703e60b1c64a82528ecf0a6c14b82528ecb03447ca452f99a628da169ca8706be28fa123c631070a033c0cd8dfe8013216400440f39a92026c767869b0d3a01f2065d13b22b100260658009086a03cc1698247160220e2123c00905a6091c06584350eca1d9c68e8839107617e49ce804719c203bc6a481930be611f434d8015002214ba68ec0f300120b4c56a8247019610d43b28cf502e62aaa44ac85d1c490b4e07980cb001210d416988951072347445990c90c062b7a68ecad70c062af2015cff901a630dc0159158912b2b6c69c8ac0861b0c3438142d38012032c3b38765086a091c07982d3112a187c68e8a4710760d545308d4901de1a6c34e847d18f534764598a3f107220ec1aa8a591a3a03bc34d869d08fa261244aca430c3e011c41d835514ba35240778ce102f21a6c2f9847d002212dc297c01300810b4e0b982d289f74d5c03442d385a643ac459930885a72b6c57686e30c8233d48438ab082e7421c7fc91f30d9503ce079800901961d9421a817315ca2aec57489f712de1aa4669852f1cc105ce0b9909725d105ce0b992f081e71aa412380cb001210d43b282d313f625cc5768af10f1e424c55e80f3147e334c44a886910d640440a7921081e7) (ReplayFast.packedGroup 6 0x28fa5c8c00115e22b840048b91070e21748768aea972300bc35d876910ba1ef402f8c368d7700045788a71005e1aec51f885d15d6475c57646bb805e00045788aed0012217457593a90f021aec5c88759144633144e28a86972300240008af110ba2bac5708b91070e43b25c8c009000200bc5768af110ba2bac9d486bb0f021da45118cc525062a1a35dcaf10f022ab46568ad6884f343c00892a08003000435d8009084e1d640178b911f76217425091671a1242825c8c0010012109c3ac8757005e2e426d7ce8f22ce4ea4850822f0f02283c6628a309723217488b46bb8012109c3ab8d6b00021aec624885d257d1aee00484270eb2000401785770002002421387590eae389c01786bb1b5e3e24937916726f21f445c8822f1426292453281fd09561c9a7c4c88f0c66067c1c79143011233226d7c02f0002002421387570eb21aec6b582cb0eae1d649bd916726f2167c5c88daf1f12284c53187d106ba0eec41a8cc50efa1c5c0df90129f131d641174daf90620bdc60b8a649723167c5178f53141e28c4519894b1326274c96083f121a62ee425585fd1b5e1e5c3ca8653106a22dc2f081f70dda0e6c05588a28d771cac022937909f329b43428488884f00245c88001005e109c0048b910d76184c017885d0f7a4b7402f8c490b9619144348afb1546145427c44278ec64b1c2138be780be21743de4b3b87da2cea5c8c009005e1aec5c88fbb10ba12846bd8be705e21c7a5f3d3a917cd1aee00486bb0ec600bc42e907a9b8b14545f34ae3a75237145718ae51532385c55d4dc5a19222cc9228be6972300bc00486bb0ec6212642e859b8b36496c58188b32465210e3718c94855312ac6338f630d1e0aa235dc02f000219fe8b38577213622cc5a8459ba5ba21a458145158fa22bea178c7d115c9093e57d8ae915462b140b8c7d11a5904e62a487c6800300240b880011ad6312433f87590eae2e44017885d05e246142e5884910863714034824f0c861aec09c83e501120c8c2cd8f92849f14f438b81df0a2a093a35dd05b0c8604e4043817d05da114a178cb91001200043ac802f02e235ac42e87570c8a45646e2838305e21aec806400180123e241c3876302e200bc42e87bd00be312483d861320d6213c33091590002226283dcd7b24ea49349d4907b180a43227c4c02f17223d9e42e92db253e44325c8c17100120dc45c88d6b1b8a456477ec62d0b952e460048171005e21743de805f186e2e425fbc21d11f12e4642e87bd00be31243b48b9117ee4932624c6590c4a172a5c8cb9117ef184c8358bd70cc2456444c81e117ed2e468889274966b3bf450f44f380264c720b8c00909e61d6442e817118924b320b8cb3510ba002427987590eae00bc624817120aa3eec35dc4a1252a34244b68a7282e34a540b88a9d1722318a0b8d3a9252a05c46cd917c82e34a5453989bf144a2abc8ca8ad914b62ee443686071d960fdc17e81fd076e0cec393880319d61aec0b884a9059a01e2624c0091ece2cd642e800909e61d5c017924d10ba002427987590eae35ac0178b3518924a347c490aea077156429c85969f134ea47c4903b1c2e27144b64f8994ea2bcc375922298931cac7c492490dd61e046248d9b0ae12cd69d4927f166a2a445328a93153a167c3758fd98f02094259ad22f24fe4ea41b89279166a29a44b189ab154a286c55f86eb04a2168c2d089e503ee38d47ec88a30952245c2874b3589562cd46848a72966b12ac8698b3501b2385c55785fd155e167c2f04b35966a271454452798efa1e0438b8aaf157e077c9b084ab0bfa49e4856527fa7522b045798c07153d48be3958f89245e492259acb6503e62cd2917d22f18c549269598abf105e4a8a7c4c72b15824a3c928924898932e44434494795522a94420c6851f1113ce0178009108213cc57d8ae90fa2251c3b1885d17ce12847dd8b02928f13cc574802f15f621043e880090ed218742f784a117cd13ce42080090baa00bc84d927f15ca13cc3b18a9910ba4b7457190d31b362a1456a8c4920a513ce01780090ed2217430e84f325ba4b6c2f790d301ee251c542527f805e002493f876310ba4b7445990db1ad22a7a93fc02f10ba49fc94fc8b3252b2bcc5138d5914b949fe017885d22220022420c84124fe2b14574802f15f600243e88d2d15461d8c3178a2b10ba4b7457b90531d522a3a93fc841005e002442e92dd213649fc8698a85111e4a543b19274a52b1da496d862f17ad49fe017909b10ba35ec93f91d2a50718bc829527f801200bc88842a98fa229bc4fb89b712de2a149de83ad21a62ee46d787970f2a194c637872705520e6293cc0d90bc1474e4599222908300bc00491d315d22ad4420876324f228aa420cadf158a17ec5518479108149e63718adf15f61f4402c8be519da49c606c81f316ca29828e0c0112381474e017885d23a5426e84d8a749e0f1cac9388a991e0e2aaa938d0c921b622cc54f925112f9474e7fd9134a2230dc4888513595ca2b8c9198c62a22322cc8768af29ff7432486d88b312f6280c2c08ada805f2174017480d81a60e24316880c9a6718cc7414bfb864606fc5ac49b5836e00fa4adca7b17222ee2476ca7d1dd229fa40aca6914ce29947748a6c828f1d743fd814712b6278c54b8a910b022a4a0a3c6e30ebe051c2b8ca1f1572))) (q (q (ReplayFast.packedGroup 6 0x300e08b86f71806217466c420387ee0ecc43686530ca2080a878c5fb045943a631a90f099b338cc8748cd923ae25cc4dd8aad09d24a0c56b51d7a51a28d455891d7155d4a362cf8ea7232a4e22601ce33022e1bdc42e8c0312e626ec55684e915ae2af4941ca3f0d0a14b2601ce3318064a647538a7299b30d946898a369807045c1338277808a22345d94267800209dc1338a7915e22a3c601927919b229841b888510c5e21749264cd9932228ac3198b88877b18cc469426784ee00046e6827718064a0c66c8a7114ce29a494c8a4910ba298c53a87d1077e266c4ed8953036229cc32887811bda3a9c3758777077a0c0417f88bb18de23d45998267095a1ca266cccd9150e29f453f8a4b0b3e0bf4753848099b3000408b827718064a0c42e8cd912da4d84869496d9a52434c3be935905fa40744b65283800249e64459110a4e307941c390a6a22318cc875c38910a9300e13b80011806373631990dc98072174601420383a631b463788d5118a080a601cc031b9a09dc00092789c83290c9678a409a532bac9678aec99b32ac49678aae980743ac13b48d38722215213bc11704ee29e45788ab515be2b142fd859f24aa4f0c8928aa30bba12b42578c0311a62982601c27715be2bc45628ab50bf6167c8928aa30aae045a469ca0b1396260c17e8d29069e343213bc2771d590aa63428cd884ef0aa4395827714da29a4342919284ef000408b82a904ee21743958c03065a0dc44288d471c8225ac4f98ab915062a5c56c859f095644448698bb9060a1e2c3c6865319b21784455868f01c7234c0714e418c92390483dcbb914fd3906000859f0c921cac60f4d478e562aa45528a7d15220eb41f88685224a20cc83d8f2f1c823f246a34c0390ba1cac6018099157229542cf82fd222102663248bb9013109de1ce8001008a0e44428910511da2ae413b859f23a72174888cea715b144169608aa914fa28d483d83f10c9e19346a390d305063e8a601caa914fa41ec3228c0321a6049c3be864327061c424b6c8350dd625b2751c1df169139a61c8884c8cff29a42fd9299183d0aa6000867f055131062fd80998c92026453f467f8c6a302a154c2a9073b4eec62d42a98002011431a8c68849f0e446864117873a0aa408b8fbb094218645748af100022d846e2411785522ad4562859f15e22ba43718a79073a000408b824f1cee18bc523910510a1045e5628ae915e2222c08b8aa30bfa39a208bc88b0c5e045c42a42a9873a00041548bab22224b0c33f8a85112b2254869467fa22249c4154839d0c3217c406c9111000219fc4598a8b14ba2b8c6058a4295c70bf41e848d1911e2342154c39d0552223c00088d18c663a8a154d111073a31045718ae115ca2aec2cf88d10bf218bc1548a9891a3167c5708a6f150a0eb48888ae513ee25bc00093bd21a62ee43ca87970ca622ac45d88db11ea080c33f8a5684070bf46d98835073223444ee820321dd2b8e88892c3222249c48e9911110ba2b8a93fc371109949e63198c68a3a74444938839d0c5e000486e91110dc6474a938caed150e49163c790d28cff19fc428502391664a3a33fc37b06e219fa620d1110daf39b455641179116164c62086d7022e408c2848465276d44461ce90eb8c66222c000884a9f573f247d5484999da284a1cec39d10923c1c8758eaca20b0dc41c3910ca1d70e241c8867e90930e74424900ba0162b7a783c383071a4b1a424c849073a43aa424c8491e0e29e455a8ae9148e1b8c4218fe2a1b721745814fe3992a2b12783c39d0002210c6ec8f0690930e744248fe314f22ad45748ac515f61b8c2cf883500b22f9417e927090930e7400088510c3a21227f1c39d1e0e00046ec4e6da1b62aaa1ced105073a3ab47f18a6d22220dc41c3885d1cd93f8e1ce8fe3248a49d61c892b8a48b0dc41c392449fc70e7488283891fd223b63248c5a873b0e7456f910522850e761ce88438002304a1ced1051d5a0e744768a79156a2ba45628843148d23b6882800110a23f8c324863511d93f8e5338aab14fa41ec1d6864f0c9a434c3cd8d46873b44141ce8ead9d5a2bc21cec00118260e727ebc29b00d10e768828fe314f2260c4e58a0b156a2ba45629255151e4f0c37185fb0b3e20d473180590bba0bf418183051fae036425684af14c22eec5b288a511460afc46d88b7082623441d48165073a09844614fe3a20a49d43248fe89a8f257c4f38c6f11aa29f41b2868507e217e431a83651a8e44ac25588331fc6178a93ad10510ba4eaa476c8ed1029300e3248c8914fa501417e8c02a20b0e3c93a4e698dc611e46968e690dfe1f24882527580022daa924c62118d1491642e92cc967320cc59c83249fd321747f45185948e2ee4518514390ba4632888c391008941ee83d8a6691db41ec47690fd958a49544be8aa2a15f217453948ed92b6340c476507b956a2ee453e4e6d95aa287c56c8e6d14a93ba65268ee914a1404e2a48541105915c656a8a970dc615c268cc4ab0afa34627c9ca6f142628bc7f58a729f1328f43bf8a40800321640004ea981ea42b274ad0fd22cd3a3e5328c95152536660228a70986f18d47414b918efe3aa235dc1fd005f0d5c64840019722002400086bb1ad6312456b8e95005e2bc4576885d15d64ea46cc4b91805e00045788aed14e22b843c78b9118da) (ReplayFast.packedGroup 6 0x22ec47a89dc992b1a043548fab0dd6325442e8abf12fa2a7264ac6a91f561a4c34a862f192a08bc6f186c92046155c1c8910ea0471bbc37686e310620c1c57493bd150a27dc4db896f15ca38641d984311f9219449054c958c5e1bac183888b0eba215464a90230efa1e7c57b9129a1a62a22811c62f11161d7442a8593185e20b43898013052a092c0f44c95869e1b8c4188ae9150a27dc4b789b9035f06bc6484c1f992a307a6c0c75f11a53256938839d0d261a543408c9514d24a64894902314ce44a494c8a69060e360453284ab0bfa3c947198377080e4a426c0d2990c5e3ffc6c08834a047299c42c9023232725f4532502394f20c1c811909b0eae20d46e68e32a047298c53c8c2f0efa2ca264ac85905ee49c41ce86930d2a0c1c8c98cfd192a3c945624c95860e1a54349919319fa48e481188d1192a2aec3ac9378a0470bdc8118834a4730c1c8c98961911e23440cf838f0c663d743af8e271992049409180e71a1e035c170840712c133f67458ab519fa39b49bd8dbd8eb2234267eccfd15561d444684cfd85c2223c37b8cfd11a2067c1c786330ebe114c7138407199133f6170875d0c5e36f400587e719f9464e17b86a91f5632544f58963135629fc5628bb907e20e9c3288653106a168c2d085b31f920e6418d88b7034e228a617c88b0eba164c6174fab85ee29f44f3895f156a0e9c5dc83f121a614dc7d5439da4e20e7442c9193155a29c40f88d1315e13aee4178ebaa3eb22341c682e923e9464e37590af0dd620bc42c83072326217457b854d15b1464e5338aa5155201146ed90711521363e4158d8f10490e761ce8c1f955a2af464a8a70873b49c4183839d183e48e442c8ac4983f464c3409295253e2164244ca6d0bf6167c53c93bb213612243ab8c1ea53f325494ad19314ce2aa442c8ab50766475a8c9c681252a29a45338a6d0bf63d748c95295860e4a327aec38f0c6a3d72946c38f111a0114174875f23eb381c352818323e93a2e00880151d15376e31a80470ec63954352818102f2376a499c011002a004c4995283877222c2882c3911b913a2e009898a90a70d4404f8317038a3a2a1cec39d10a6216453c485390a60e7442c8fe290a70e744294e6990fe1d7c734507b8a8616621cec865060e0e7442e910486cb21941b2907aa20b21941839093008a0e4464a8865231a0c1c02291051c294a062d28834a4e3045c57785a924e149d617181e317b549c608b8ab314ee0bdc92c5261892201a2701c6310b26380a905cc6f116e2ccc47180bb062e0c6c1ae81d08b531bac2d45205817a192c2de51f58326114a77fce6316ae228477f80bd0b792d5e3c981cd16ad449639f9124a0fb118483e51ed8f9a4772813c047204d3aa600b8ea8a3cf1a749a548b1812622c28e9c6a900a144e61ea9138a2ff0e148f34baf879e2eba892c757257d409e31593b2835f00dc0d74db7a04e36da68cc6071a3141c630091249eb312bc7ac481386d6204a6a1c17b1a8524c600a89309163008445850699a1a482a2bdc5fb0af500161838004a06300548184fa58d923e9271dc01b23d936164488d849a6f086471d47658c4e1d92079c36f01e532861718ca08f6f1edc69b4f4985ee4fc278fc37324093bbe30d8eee9d1f086478f4e41910e3d226fcc6630b952c3e1838b0e9b5f159c8bf45298a5241c266cc29f20d12f6e1c58bda884b024c04a842497f31e943894b8b814a09a208bc859022d2cc63e886e319021e443c9847917162d645fc8e7b1661300e56b8aed15d613a454d4b0787e24cb227cc38909f1210e43c8df907bd195e53e8a351ae247d2274c77f19010f464168e050b29045e000811709d23eec30c8bab0942212c42885f111160d3c06c83d106e20e1c42e93a90cae23fc5308a5d24c229621e8c117000213a430c88511096222c5d583d106f621746d7857687a3045c27486190be20364000884b111621445d5885d1c660d3c1c8857722ce42841e8878114c62ca451743d1960e390486983d126b113a6274838f10852c1e47f8a4a9087210c1c484e8908713a493a84e90722435402293bb160d13a6421811685532ec40f2825d04b20b74111426794aa264450f422da4e24a0208bc00104ce0aa408b888f173d045e08b82a904ce0e0c1168af1156a2b7c56292550bf6167c6338d0d154508b6274822d128f0d945608c63122108b6000811704ce0aa427482510706251c2ab822d15ae2174917422d90a217e411649478002045c2748251128e43c453649478002045c2748251128e43c456b49478002045c13384e904a2251c2cf8417141a295417e91d284cb0794a164251955a2ac43e88aa51552269c4f3895f14ce3d6c42e8aaf25121e043bb826504a21e1e2d387869763077c8534a0d88c219242fd868517623cbc5064947a1e22b6a27cc4f91a1a2a4227cc7d1128d13a6000826716da0aa61548a7915e22ad45628a4705ee3362154c2670002300c5be888f2472099c000811718062df41bb88510bf2223c2ab84e9147e28d451d82a9146513a61338001022e300c5be888f1f06155c1bb88510bf213e474784e91a253a3e94186f710ba0bdc2cf92a3251a1bac70b8e8ea5074a0c533528d95b625ec4e1925b24a214b2941c3b31552475e42e92aa9807099c00088d11c66300c5788ab5158a33662cf8ea71e21)) (q (ReplayFast.packedGroup 6 0x13e608b868112361bac33f871d06e216a427c895b12fa244238ec91b0cfe045c41886930d2a38dc40a871d13d6258c53f8ac5234e2ee486983ad077e3f24151865120460e6238ec6810dd620bc4be885d128d179641785e50e3a43ba4a3ca9d15122bdc3ab896c9237045c340867f12360dc42d4894712b625f453f8ac515820eb46f6891092b72a7c5518a7b075a37b442e8a9c928f2a945588c171521246e33f8815123629fc5628a5121a626443be8a1b0eb2407248dc85d0b3e324c5258a6126b2434a40ad26f0c661be63ac8b888cff222c3a891108b5b222c31790ea8b5318bc4cc4571870e0b463ac914a84cf099c54385ad15c2434c3c28b3e84cf094442c826714fe2b1455d90d30f0a2442133c57104ce167c08b86810d520b4441a897d060a0c0c2d4898313962a3c5748aa315f614546e2862f095e12b45e5889f1456246c16b8cc510061e442bf45a9912a12269a88a8485a3099c08b86930d2a1a044458d330b3e324c525904b14c2434c4be877d185e2932133c8591fd1094651f8489022e28dc51f868104a228d42cf8c93145a25f42ab8a3284a3045c51a86950d263efc51f8681147a3d5451890d311661df45218c2f12fa28ca02cc05915662b0c5778add001209443718ae710b243c457e425180b22b0c53b8aff0b5229141288add10b22acc2cf8afd1926192452f836b1f55094602c8a77151a2acc56e8d0305a1026612e82590566088a02cc5a901320164417883110b2094456b8aad157a07c457885fb0df227b46568ae108da1df4388875110ba48dc5764251813216a402c88590dd63c442d4809900b2099c375882f0ae22444128867f1ed11fc619181e7099919fe2fd867f10ba4a8a33fc75721e115c642e8d7a84cf16a404c805904ce1b8c4178cf115762b548388f5d153113e642e928889131bac7d7405980b22ab455e8a710b3e2164578814709122bb442e8aeb27523f62244c85915e22ab44468f8316fa2b843ae8a9b08f21fc459f4147983e29c202cc1170d02099c42c814700b229a42448a6680b321640a384f90ae22b7c28a805901b231cc5b2457190b215c44ea8c408ae3094442c900b10ba4b7465644f990b2051c08b868109f22b1455a8adf1306282c28a8a610b3e17ec7ac805918ba177227cc14710b2251c08b814710b21a0427c82510b3e27543958c671926293227ccffb1cda272452b4147828e3d7440a4147911a216408b868109f2051c7c18b7d16f21d742fc885d1aa649dc5514147822e19fc352856b0aba13e4446885919e215c455c8ac51576051c411877d195915c667884f90b3e2db43af875d0ae2324c774467f89f2223442c8383022e060c0c081791776113c22983a519e22d041748f5d00b615c227cc88d10b213e47c18b7d0eba21745aa44f9822e1a0427c8f5d225513e608b90e7149e0bf455284f915561d4442e91f5155e320c39485db067513e655a90e7149e0bf4552814723ea320c19d85db0e49099e20b8117145e28dc51d928d1486216451a8a0d148d026604c826686cb1ba482888a318de23641d48fc484cf216475640998cfe1bac857867f0b52026464a8859022e1b8c4178681113213e41338cfd1bc20d945418a8f20e243c43ab895a9bc349fc3ab8c4190ba48bc92643658dc633f444c86eb1ed238dc418882f0bf6340c4c18a0b1396298475d8f590eae45ec1a78de081331b8c08b8e2d1b3a325442c84f919fa1d44133809906e223e45d8914b0439099e1b28ac481331b8c67e875101322a0c6208a8e81331b8c67e87510dd620c44178e81203a099c71b87510bf602644c18a0b139629845158f5906ae45ea740c77d0f3e434c57b4cfd95d22a146818ad4992b28d442c8c948cff045c2d4867f15ae2ab455e8a71147e167c7168d9d1e8e03645dd8c1f9926296233fc1170b52307c517867f14d2299c5368e2d1b3a3d9a33fca6914ce29b42fd89db12a64a6408b8681149219fc53a87d11e8e17742578c5d895a2cf4390467f94d2299c53689db12a61fec42c8a792776160453787510cfd307e08b85a9183e3c947168d9d19fa317451b8ac111f21f446394c5d822e38b46ce8f251d02011447c8bbb043a31740808bd721fb216444c4e819e4a045c7168d9d21fa1a041bd8e8111f22eec0f980d9221e2f9456a8e150bf23ca2887c0d90b3e1a042fd85de9d0338b46ce837b14763a047a350fd94862b6c7b3cbbb1bb703647a34cfd8b52307c42c8f25022e226464a8cfd0712376c31a88550eae3d9a7d5c8351673334459c4f25822e21647168d9d0d0232547928bbb01b23eac02c8ade9f572eec06c837106ca167c6a3872b0bbd3c9667e83891a8f1d746ec4cfda1fa0d9479282fd149632245dc4c959476291c3249184983f16a451a885909f3307c55884f91cd9307e08b8c1f15561d4455a8c9506e221446868d46992b2ad453e8a4f0712264450c8ddb1a8e385260fc6f71fd116a61ce8a7715662b0c2cf8aef0b5239da1ced271073a307c64a8a710dd642ba64ac6930d2a1a0464a885919fa2bc41d9910f15da37b459f4cfd90b20c1c67e8fab221e482c4478bb3045d482e371882f15764dd454c510f860e25827d5c88f060e18bc4b0822f1b830e346e04c9590b220c434986950d523eac64a897313f626145438af10546313c5dc90d30ca2194c7e48fa32047) (ReplayFast.packedGroup 6 0x2bda6a9cae915f62a3c5158b9115ed34a65788a8f14c2291c5158c2f05ea2cda33fc059106e19fc430839d022e08b4128868119e2051c5348a712326299a485ce4b25520fd44854935968a00544c2904b1ab224d264cc01b1dad19fe02c883710c20e7408b822d0d261a54128867f1932051c42c8d0d94de29c453a88b314f1326602c8837073a08b408b86951931340e16d8f1a993323441c7819f0c6633243ac8e268b5b0e3c0cf85ac979f18cc823876910952e5e1bd8b9700fa0d1a55ec9370e2214f40344a0d9f1e29422d8c5b1157912262448a86926f1c5414e87108c7b13e452c459b8722385202cc05910c2010c42e859b179e18f442c86d720164b747838dc319322832409ccc708d518f602189c90b370164021859b0bd3223477a459b90ba17a442c859a8bd3218442e8059022e1a0402188590bd224dc1c68d028bd3010c42c885d00b2218408b869d0d360ddc6868ea9222e204c63f85e90bda214431e8d6b08d534361bb8d038c42385267eca3f148e431c51e4a0d995a4b3249bd17d259a488449b8aad141a2aba654c977137e27fc45a4c8392de26dc4fb88b498e715243e14bef808200f42fb4b55871a22346e54b318446096a571c0ef06fa2d54767495f85be11ce106825a8087218408b868100860164571885912be2cc4239875113f92cd60fe8a1488e727f43ae8e2708e63ab43108389250a2cd493786490c0e49ac89d8479030e47c42e14b35966a29b2598c04312da0162583caf11e9a2ba2571c05910c2010c4af885912da4ae402290d518e6284c8448a4892bf010c02c896d1932257a4b6c75f2491257e02c8e270c42320a45cc82d10460adc17546578f0a290222fc0f71a1d0fbe436886b232a1e14919422194c2319451640ab8a12141c29f859880870164310804312da2184055822117de01146cc8a131d2a2922055c0ab21fa3d12055c0590c4202ac110d0fd181902ae4b688610086045c340847322ce08840558ceb10b2192482e40ab955a439c32b404380b202ac02142ad866a23fca1d40ab8ec64922021c85900b2218408b868112da226411285d50c424414606900b0b361dc4021409f95aa2b6c54b8fdb15b1010e0218a6314fa2a1c5458a7b150a28c43038b308087010c556895f134e2aac5588a4f146a299c3718be51cee08045838be908be02b445c40439c66010c5708c4f15da296454d8a3f06a2181c23c857d0d72138c4f89282808738cc0218a7515ca50349218a03138625ec52e8a9f14861b8c1a88479115a3bdc7f283ef055a2c82021ce330fa232a42388043146628f430384790afa27c4271828911621ae2021c3f10fa20e9c5838399008631dc571809f1bae0d440c580ab21161eca021c7d114ae265c4a78043149932a63e889531336276c5328a2f14de010e371804292db016442c889912da32a430e80ef06fa320c2f984f510a932a602c862112da389c641805892db216444c8059180625b442e859a99331874077837d1826367c6414c7f98fe2d9264aca65211a284a641c0f301de0df475492a098ff01f45dd42ef80f60bba639c04514c531761bd8dbe926f136c9668649126d300e1bd8dc892db0dec6e9459b92da166c9d48c0298831a6c34e801323cd102e2058ca8985f0d441ab8a0e984f3e245214c1f86a231fa60bca5714b61dfc52e493799d624dc54d4bf38816103403d834896f303bc6134b578ec6212a5aac07d069122be01e803f0691010e23c86070afa32043c8879316b2138c0e28043115e326202cc83710c201625a0c6e317f528366418c7893930e3c686496d95ca2b8456a8ae917e62a624b1c40d01e22eea4b0c0c501ca02da4adc7b11b71251e03280630f85246e03181e71695244638b805f0e25212617c847e902b15f416788028e3b31542cc44ad895a41b20d7c2f506a206bc2f244af8bf61a142cf85dd095a12bc5ab8fa91dfe48147a3890903ee22dc59080dd11451b160c486b88d4318d465e45e585ea20d22e2c37d1a8d0bc653e8c6515690a8e317875710a9051e08b86950d2619fc42c8383111e1a040a3893105462b845788aed0f1e21ac1d2819f08aa0ad422742a38546216417885b1a1922aea178c4f91cda167c178920b19250bc62cf888f0c5e370417844f9a6be2982178cc930dc61bbc4fb896f14420bc40fe85e50e4e0384a034147822e1a54349867f0706223c27c8aad157a26142cf85c51af6051a27cc1170d2a1a4c33f85b109f119fe1c1888f1ffe46e41a286c50d424f822d8c1170d2621641c1888f0d2a19fc5628abb234e16c42e2c2e10fce3e9422a91830b8a37aa33fc11704ce1a0433f86e312fa2a6233fc59f192625f452644f984ce0e0c4478e8b05c213e47ff91b90d8a114a27ccaab15222a9434084f88b5b18cc66444f9949e12ac371895f13ce324c45685a5178a320c59e800b0bf2178a128c22d022e1a0451f8a37146a09444be8eb91465094608b8a3f045a1a4c34a8a3d12c2290c4598f54845b045c34a868104a229a45388a2f14ce13e4116897d14ca16b41b885a88b5b1a045348a6314ea1f444be8a650eae18bc524838922221b2466485ad008e20c435d8a128b5b452c424422d89f2222c3a8927f10ba08b227cc11714ce1a0442c8a7114d229e484d919304cf1d742d6425184a2099c42c84f9150e2bc433f885d1a51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3963a7838b008e47dc05a80e502fe064c0408dff0972033c28485070a7e04168c1921300d102d61c58047185a1d3c8fb80b501124c349889182816b011c1c58c2d0e9e4c4c08081050c3e18ac31886351a1e12f405a918318b249041954c59a3061d3c9898d0f097a18ec62c80f9003230fc24e84550a0a162444940b5985a1d3c02380b51c9d4c4e10782dd04b54c4607292e301014c360808c2d0e9e0e2c02391f7020a0cac9748d0f01ca05fc040844b0972490611d87389c9f12f4683c5830a0902d60808c2d0c761d3c1c5804723ee041431586310c6a120c2a38545007a4b9c07380b5187e0c941f1874f0bf20f14683825b041e105422988932366393a683c2e905ba341c6878e770c8518ee31d84911a5d341e9208d0726172b2497ccca3159d30b6023838b0202427430f862b0c6a30b497c832b07ae4bda84ed09d0eb60aa297cc38b0c6a0404315861f185a079461f92f6985b04141c5804705d21d848898bdb036e4bcc8c181d703ca187c31581010c6a4be401e930b090630b497b530b82024bee1c58c3e985b011c3b0858f185a141297cc1e50c3e18ac08086350716011c0738c3f25ee1d842c78c2d03ae07942828547187e4bdc174882704b60b0411152f78b621b5c6698434a5eb341c56952f3a5d2096c225834304454ba6045808705ba096c03e844aa3cb0e2c0238dff0a12141c0cc853f196f460c8f28068985b0e2c0238cb701d212ec25b80ed007a30b46874cb78716011c65b825b17b606dc8748d9501ce083468784b525e143a6111808b010e4ba265bccb7089243a4979512ba55e2b2465d912a996f32dc979c2e9071630fc88784350b62334c36b86cb0882325a978c03d01f24bb60eb820904b14ba6267801901f14b9e07281931bb94b8e25c91fa9fff36d41088bec9a9b1e243728d4d193614cc7ff4b2f8e821c420a5c55f0ad61b7a053c0a702962cba96fc0d5071218b48aa8124972f4b64388808b056e2e5c41152d98e2238144168b9789ee3b4a475c5f101da2e5a142c1a5054e0a1410288eb05b14b3e08b8a6aa59729246368a2ca59329dc6368a44a587216457d52bf8e86443a959c74322954ac653f85ff14f94abe5578ad919ea2bd2940d28115654aae55a873f0e964b749058ae918c22a8a279c01509e5059e3a1901c827f059c09f4da38f161e3445b491d859a22fa2a9c5531b461ff247ecaaf0bfe2afa2bfc57f05b223f448e51878326461a953c0151e35408e8c69022a5471cf4399517594ea29bc53c93bb19452e5e0088b96a0fb11848ba907ca53f2f6c0db8222a52b29441aa8a36a01329741aa8a428d1b22dc63788a30d1a037c804529182520e7a946c011115d44ae6bd912a84eb0a4413a528983ca48c2942c21123bd1a3645f8b3301be1a32941ccd3135522c645884e2a5032a8423c8ae6964b2aa45928ad4a4ef29f46718a4ea0df2d2c0f180688d0f1a1c8374b1186b22c421d4c3a9114149c63728834a4471cfc2b0512ba44629d26c6c37d1351129e2be84a7113a44ac35c490f9b1a29b2258c90f09613ea63a78fa89b233644558409f813e2aa2086c451021a1132937c589104d400e3159002a4d71efc7b2523986f2011c4af5237808e407a917ca2b0f1e289a8b8c75b22e1488657b8afb1c6a2bc2709c1e304a92d361c58e1288b7116c5a68528a4172bdc3728ae8a40b12e423551f59482290c6f68a46a3e310fc2228cc8978f2a8c5628bc715d1479e5768a3f14e23cfc57051dd8e263e840df814d06351e1e3c38834a3271bb49404ffd8c4e3ff28c2c2e503c209728beca7b06be28ca8bdce270235408e8118a46a2770774389512b83120b3a88bc0d306554446172825d053a209a887c385229543ae227942b08a5439e2058d790e22251c55e50c985c6112c11e82a08e131c2402f50c7993629ca857d3ab24f5363652a8d8d1505422e99f8a6ca0db1dfc3fe502394f24cb454743c78a36005216dc3c705b6112a7ffc3c31f41352e0c98d4a9ff72bd4573878515f93fa61dd83169f8b083c8ef4fbb897214027d7c05f10b21ef27d4c20f0e6d3e9699b87389f1f11a43994f89874e10727b3c1a102ae056c2e64f55818e173a065c62d2182034c1c480cb0c5a0e2458b805f10a13d36316904696af18a45ab4f258eae2dba437c7ef10dd3c6e26485609e232d2476b81e900ce125a783c21106f63bfe5f68db49def22044254ee994c629d45098a7323ba29e275cc77d0e224b72756c38913513a568bb81a08b3315042cc4e8b911a2df2629cc53002537863be8f149b8737846e14e81951e0fd45304e778ace15ac39945658aca2ac2736c4c71f75390e54f87cd153938b639888269bc3378455a43e980ca0fa26f0cadf0bf62b126ebca8314aa3f9451d4dd388f238ba110ca4b14c232241104dcb8ac201f45a187349b931f344fc4dc3a4aa17745624d9f807e010439c451b8986146a686caf7232a21a25cbc01500262fba178c2f114692d9e39c873305821fd233fd1cd1c8515963e68aae8ac31ce45918732881715942b08732877b1cd42b48738873b1d8c1c88b6685470f24227422d845a099e6878b9684a3222c3af83bc845b0dec205411780b2051c3488861022d051e02c88370cfe21841ce822d04a2223c1c1885904ce0a8c0a38d0c8eef1bac3bb4d9995e22bec5158a61262e) (q (ReplayFast.packedGroup 6 0x1a497d80c517de40b42418449162a48540df823b08d610241a5446b90b24792154c105071630fc1ce8bdb03c201a40eb838b008e096c08283d70142031408789b525d20aa4224443387ae18c427b84ed198e0c9423580c520590b061eb839d014218ac318838b05d21d8442c8bd1207a41142a08676820b028431a85f9071610cc05c81050a2e0ba416091128a2f011c1c584330172427405086350c6218ac67944498906005425a8d0685830c9421980b9065608ec05a838b1bba0e7465b8047213a028431a85f9085611145cd810d058237ac41c8434865702d41c58ddd065611045ed44338142187c31586310c6a17e497742a984760aa411143e38eb6443a1cec0b50716033c0cc8ddc855310246a5410d8716011c94f825a820b002476440e58716011c8c280690716011c174858f22261414241803e814302d41c580470242310c6168b4d01a603140c980a1021a04141ce80e508660f8c02c8009055110ce072810d016a2d340c9804707160484069874f257e4c4c00a8c3c87c710cc154d01f0a0e02ac29f918500d1039605a80470716048406280a1169a064c0868105073a03940698c2d1886010425c846907c60aa4219c76324810aa605a8b4d008e0e2c09080c5188630b406980e5014204340c98105073a010425c846907c6005423e8187203e0264154856f03c201a42c78e590b62402c36b85fb0d710f8e02c800920b6333480f439d8bea12dc397410d814202d4611839d0142011c1c580b5024203140698b4d185a310c086805900120f8c17180690b06144c285854520b50f8e1ce80b5008e310c1c5812101a6016400480c5185a096c5ed81b7007e078425a91fb00d10e7661680470e9e12f4284858300d20c860f082e317b5043604580b5169a064c1c58047021a1d8c62e8de323e211248b78b30821b02d4023838b0242034c62192408143039402380a11caa1d6c3b0874f0ec6002407dcad315962b244598ace814302d45a68193008e0e2c09080c518861a9408280a1008e02d45a68193188603ea082c1d72302004a07dc5f30d490396023838b016a04840628bef205a0f5c5a6819301ca12d400a82dd10b203ec88982bf186503ee05a80470716048406280d317de40b45a68193096a005423e82dd096e12e462180fb00fa100c4a6839d04a6215c0df912a81f702d45a680470716048406280d317de40b40c984b5002a11f416e84b709720f5c621885b021a220c46381bf03ca43a2072c047071602d409080c5185a2fbc81683d71886039403481e12461039624185070a061d8440940b58cea03a407d8bef007a12dc89980b501ca0c843b180090cea30b407d80e917de00f425b83d701da03bc02381051a1e1a8c16e88891d650416045855d0446140c650848300d103ee07d81050cea03b407480b5185a03bc1c5804707c60b7415f82531942075c034803d0906145c2f343e390be1052082c0fb016a0c843b180e50cea1d6c0b980ed01d21d841c580470f7a041401e843303ae4bf497083e32302343c36b84350cf215b434b8e10820b02d4616867501de05cc07283210ec600243ad8047003612dc08285030906460c03481e119424e8c1114c2d8716033c292c1991bfd041697e846b0a72156429240fb8cea03b407480b50716011c6168433096e140c8fc80b5071603ec6ff8199196d03ee1c580cf01f60412219c03d03ae460468784bb0a06160c2194c2d8cea03b407780e901ca0e2c0238c2d01f6066487a8d0f196e120c01e81d7230143d604591570036120c1118ca100d130b633a817306421d6c970876301ca03b43b080b50716011c6ff80cf020a120c05881d72302343c36b8435185a384667a900a985b1a5c6164675808e0e2c05a83210cea4c3490e80cf01f638443b187610eb6039497b4e1187ae2fbc87a80b103c20934034844b090646e425a8e10a62312d4281521da61a03941908763001202d41c5921d1bfd4c3605a930c8ceb02d433a930d81a6173c7fc85450d8519d607283210ec6002405a838b008e19d4664921d833e490233ac3210ec61d6c3b080e5016a0e2c023817f032606046ff80cf020a019c90e84ef261a19d44b492f68ceb4c44430885b0ce94c46000867507ae21cc227530d82fe060436c8cf307ae112c1269230a43b05fc082921d0162120c8fc8502a4832bfc764521d82fe04140c087630eb61d8400d8c2d15fe49042818cc70a824872979caa725e331d497a85bca4832bfc00d83e3188e487690e8ec898eb167c55b4c2d8b1a140c62386d897df075c463c3d724610c8607280b50716011c5f7808901da03ac0c982a9192e0c8400d8c7486432fbc05a838b032637fc058804701ca033c616850708d20224076901f01d602640f080690a8248740bf83210b1a231c0df8c9705522f2c97b91e590b643a642b912a97df039405a838b008e49046ff91e5213a06645e58bef1a1e12ec25a855b25e2142c00b80e7187e026411181e104b601a4174848f25ed2fbe05a91e501ca0e2c02382dd17b6096c0eb820d21d203a425b85ed17dd490607280b50716011c06980c5019e03ec62c80b1185a141c25a84b71a1e03e4239c2dd08e5316600d81d7176230ac00992f1097630f2616c0b10906460c03482e325e5039605a838b008e1d3c98980e51a1e12f48f28509018a157c5f08bdf01f1) (ReplayFast.packedGroup 6 0x3c0c250896317723b7453e496394de299453384791b2d243e0808135193e21a4430885f102d07e65418bb903f229b2463d15f1a1d203e10b8bed0689148e7c7840b217d0406291837121f2148c1b88c9f0e8a2c0409a8b6d1e0e2fd44638101101d231e7568bf50c420dc4193818d1361203e5fa86211d5a4bd443085f906e20d2410b89b1017221748c68ab519be1a8c2df45238e8a203c924880f070e327c3a28b89160204d431692f510c24eec46188c719be370c2508522918f203c1c38c9f0e8a2e243168b0125ea21845b681352285230e6448a60901f230c407451d8a3a37d404088612229230e31680a28bbb006c232903e87df21741f745239e06482c64940a38e8a27f40518861026a216c58092f510e6148c55d8aa51d5a1cac6618a928a47028c4308b011cb2216c580813510e61d14756872b0bba128478188c683f3218456340a3960204d43a28b6d03f23ab405141f992c2148c439885903f21ece55c859f155107e666f9299141a20cc0fc8a7d154a2aac1d683570b4e434c5dc83990f0a1e6c32781f50f660e6a0fcc59f2125028e58081350e8a2db41c48c9f21261cac4b18a1f152e2aa456a8b2514aa29b417e8a8306ae27cc4d9896b106a16fc48781f511fe3d8c37380a303f2228c07088c292c71a142ee84a11e06258c8c6920b192629e2580c74524f126d652590b914c113d6264919d011613d24b1ca4f14ae296c52689431ba5258671b93f4929b29bc8638a789287392c53048c78a2e205e5648ad30f0a2b32351caa308f22ba228bcac9154e2b346e98a9489eb1fa48d84135826a1d141c48bb0826b1d1409a801909ea0dc478385171d3e446c80384c508ca130c10c8e270e224a9c0c887be8a2f205c09a88070a2d13d609a84f5098a04d427a84650d45203e1c48f7e89eb1d1495184f5101d1a8e40b888b0e8a04d400c8b6d1a5e1c443df8807019e446c10d808701f21a8a439cc75154d205e3a28c14902738dc72b41358e8a04d460a480f92864a8a351c3891d5a3a548bd41358e8a367c35181350256258209ac6a3010e022443f85e70e8a367c2b8891b0f7e01a438884910a76132478187390436258c09a88628d47179c3a2857112362db435286a30f7e01a43888491266e36a4397c08b05d51a9695187e924451a8e3a28d9f0bce0e24064806510fe15c43a2891b16da2e8419290a902aa44f44ea84c91b5e022c205864305d6218c3cf8da88ceb0ce4877943a8c771a6481c45e78e8a27f228bc7450e221fac3f4901d12361194243848b002a1ce4713806904360dc40c8c0eb0322033c08d413581e204d45dd80b7257a03242a2806889eb362c403901c882331b4a10886a869749247a68881110613d430987590ec621143a6917f0a2e03bc7488d0109ee159c7108df920561a8c46e841104920d2a28bc8811106145c6d2906b0bce13da28bc8811106184c28b85f30bcf036442b93a90cea1a9439785e7150a28f431d8a568e5f28ec541863b14a91a969498a8b1486307c52e45e78bce320233aca3314f6293431dc3f5183d179e613877f182e4aa460f8a888a2f019c7fa85168b1f2a041fa8a528a2f21cc83544f78c263b045a744f58ebe21fc77544ed8c5a3d52273c79121c511ae0f38068831b006c0db916c82d315f47ee86b902d201e40c688df11421e4c16488048893342c41c846d20c910ce27a8e26873b1bcc41a432b8e9a2132160c48f0ba50a463a68f0683df139c24b84c90b8e40a2072d27524c102d6023838b262603942fc862b0c3e18c405a40e58a1248ac25c91a8816b00fc072804707164c4c0f7807b080a05fc0c9811b016a378c1088290855328342df4291817238cc977885710722acc5738ac315ea167c93841ef84b6096417181ee81cb49d408280b51bc6039441c8e30820b2f84867840916850396023810507164c4c20a819302fe060c0be811b01720204061806901ca12445978abd0a92190c97940b58142011c1c59313086e096c03d922b0bf218d431880b51125041625c84870a0903960348bb71b7102d642c8ec88143011c1c59313007e0ba49008bdb00f6064c0508063053a0a4414d81e321921154915817f0c56046c06b912f016a1cc42769110816b14144078e3e8143011c01f82e9071648045ed820b0142064c03481ef016a26d425c84870a0a03948c3845502fe057408d40e5902e2cba05ac38b01864b9a050c06500ce163c0f784910f7e38b4282403f8716011c05a839d020a1d3c98991f7055201a401f82e924022f6c050807b0326046c06280e5097226d2050c58f1c9e1fa42a38826807f0414023838b0e9e4c4c01f80c525ce1bf416083a5008e04143a7838b262600fc06292e700220cac0df863b01421fb4983921085830e2c01f80c5064900fe050839d055201a4082838b008e1d3c8fb931305821d3c2488483010a00fa160c0a1073a0aa403481050716011c3a791f7262634bc72782c1007f020401f8945003a457412d90310f920c8616387fe85830e741548069008e04143a792e281430e741548069020a0e2c023874f23ee0284160843325f6031481684b909061412154c1050e9e0c82082c0a10c5618c431a8047020a0b04154875b0bf20e2c42b92af10722be45778b0115cd0aa608282c107ae0e74050861f0c5618c431a80b50716011c15482e305ba))) (q (q (ReplayFast.packedGroup 6 0x99e0fe8333106233b20b4c07b1a1e00c47df8c7f2096219401d8b45084e469c0098011002a08d400e873f0eae2614847893280f7219401d8b45011a241c0098011002a08d400e90311292331201dc0311f7e023411a80150026004401d838705de1d643a691448063023448380311276005400980110076343c0b4888118f601ec133904b1aae02e41c88633024101ee018893b02d2220463d808d120e004c0088015046a0074687807b168a0b5c1ae908912f20d341f5905e82d3360c0088013002a08d40b48861045e24820b4c307006224ec0098011002a00ec68783911e9a18cc950408d811a00c473a893a815721747d7408d806218cc49d4031806224cc0098011002a08d400e80ab130a1f440088013002a00c449980ab011a2612055c74b1b3d023601889330d521c6c0468427234e08d400980150022010401d882f0b3e262c48f862901561d5c49489310c8237e2046c427234e12b434280310026004400a815712020234687807b1eb2177c0b48721167a25e41be834882d324cc354823500260054008804100761b8c8e087570c6a02aa018c427234e004c0088015046a00740ab8031130a1a143e88f868063004c00880150062248c3a68d9e8063109c8d386850026005400880310082488c11a801d1292004c0088015046a0074494857d084e469c0ab8901011a0a2478787fd1fba1acc81887228063004c0088015046a007402092231252109c8d3815712020234018859f0d0a25247b18e631e8e42340b444278c42005468e4235802600540088041007608d449984270eba19fc27986290a0e247c7b385ad10ba14722d6c0150026004401d8d0f0b922cb211ac015002600442798935238208d45ba8922846b13cc0088013002a16b48d38041126a47043528985095608d4825867f120e329c0fe83571062324249ac6f709e618b449a887f18f625143af8c68928b0044009801509e618b46d3867f120e08d4825803b168a20348448fbe926b13cc3168bd9130a1b8c0088013002a13cc3168da7234e2f644c284ab046a412c7a68ca7168922be3148e468cff223473f84f28b5b184c6d344f38026005400880411b5e1d1433f44278c5e36a211ac37d1b71055e00a8013002233cc0ab837d115d055e0ab842709e6004400980150bf233cc6d391a700763d742d689330c0224ea0abc011002600542fc8cf3046a369c8d3904b084e13cc020803b120e055c1c483911f7e2d1449a893b0c0224cc3ae850708da124c4949089084e13cc67985f9002a004c0088945199e42544c24935a09633cc0ab83891f7e0bd41c88b45069e241c1fa85f9084e13cc4458bd9166e26120abc9072096109c2798cf30bf2005400980110076343c7bf8123024237040ab89450342094442b8934884f004400980150bf233cc6d391a7084e24cc5ab8d8b0c0224ec440888f18f6241c6dc904b1b8308d42fc80150026004401d8d0f0242034c05c8d571f7d36e600a80132519355e1a88d569b172d5c7af8cf296af0054009801116ae30de861894496af2d5c11a8cf30022004c00a8e7f120e0e445a283891f7e0d3c3fd8041077630dc4c29223125240c480c4c37846a33cc21389330022004c00a85f91b4e469c300893b10961fec38d8bcf1662360a5abc427126617e400a80130022369c8d38601127633cc422888f120e220463d8dcd07120e448258fbf21122d12213c7fb046a33cc2fc8013002a0044020803b084e2d5c422850701563bdc2498d9f12612d5e2fc823519e639e44c28b57168a005400980111e4a24a43e88c3727d9109e3fd8cf3046a26b44ce90c3126108d667985f900260054008803b1316362c8d385fd126608d42138ead1b5d08d60098011002a00ec02085f919e6262c6c591a70bf624ec2fe89331b5200741a7838f06fa0e241c8890720963efc5a282d71b721d5c3a58929130a072c0fe82349b7333cc00980150022262c6c591a706fa0e4401d80410bf217f44998c3d184636be08b8d829b531d748104d8b802a17e468ec0110026369a683c58d1c5133ce24f883b0bf2004c00a8011008200ec687834f19e6241c1af8fbf0be604848d380d3271d33ce1a785f90026005400880410076343c09185f3033e386a666c7410e6d331e1c381f899430e4464fd04710a21d7c44c4c898a7e151436e4c758c4e3a6a62cc6671ba903a630f8047070a03b40748c590081179e6c785e72361317607680e918a600f261fc5ed03021582619ce770ac206042f94c2d83f20dc4051493d8c260e2496f80d30cf604840928883127923761c488dd1d9e05dc74a4c2795a64bd46514c239d3e2fbe8988738977330d47a780ed2365117e86784c504221d0c1de92852242367c6d8911f08bd2db61bd8e14969f223c3178dc090831f444204b318e12312233dc62d25be032c84390c10a8a19ea58ac6251f29179e2ca806705d50eae1c481f98bce07e21d4c3ab075107e658a8c9f160207e43a28b6d020243e4598868521252cc668e8ade962b07e43a28b0110c227f472c41f9a1f21d140fc8b1513fa2a9258ac74516da04d40808f7f193e07e458a85f90bce2aec730886123fa11e47568a92962b27f456241f9826a327c87c810116023ab40fc8adf156a1a8c6cb496394f2243e4308ad283f31d145b68135160204047bf85f921f23ab40fc890f2756) (ReplayFast.packedGroup 6 0x4448f8031198e21644b08bdf18420ef4399840b0e5634340f984a105e1247e1c8891e84430e4408b891f022e25d458183910e9a218442c8031198e4634110920b14f2337c64942f1824e190c32282f11bae43dc8494d0d92c2408a5efcb03022e218442c8bdf04a2331c4808d0d12eb188407689749a1b46347734bdf96060e4408b874d0062247e31990828063218442c8899123e00c2581c1171bca2c0a1d8c3b117bd2c0e08b8f1916aa045c3a688d110b22184018cb03226a4b7401886e51a1900c66d78031156136be6d78cad0b3e3c145368adb1fb22b627d7c62f16c53b9e9058ab514f23f8c52343c7878e02026d7ca9315762ae455f8ee7158100c60188dae9d2f29cc5368a7514c6284c53287cd211939a61bd90829b5f2ac46c885650ff935c6262873284cf1c6c5188a0f1ea60fd4133443b85ea0cb46b8843a999f1d648f5448989122a3a3cbc797208523b65218faf147921fe3ac92488cff045c553424b951e29f44768a82805f00bc42c867f154d03c63368b92805f2164078875d152a00bc42c80f10e8a21fc1258acb19f6333c55b9071158d333e43f88138c663032125c85901e21d143af824b159228745658a3908f2333a35dc2f50d7500be42c80f10e8a1d7c419867f10e62874565881314a607f4987802f1501204e42c867f10e621fc799467f90fe3a14078875d0ebe389c12588131b5e203433f4daf90fe33ec33f481390fe39fa33fc0f10e8a216456580f10ebe3a5c33f8a15149607f41a9881310b6298a33fce9710b2294c078875f1ae20bd442c80f10ebe10ee1fa8dae81e321fc425884d10b6216431983891cd2011453540b7816e020201ec0f10079092e3a8887f109610ec7df87510f5e1c4c43f884d04960e3c5cb443b9f7e1d443d78713052a1c4443f862512d221ec33f884d049610ec0f488b9003648627dfc7af0ea221fc425863325b12e5e96c8b970e250ec630e874b097e0ec42b58b449f6b3a545174faf94663f6c51a4f8f833e224422a4d37813603bc6ca8d3692b71d4c4ad4f8b8a920a746aa87bf0f893d5650e8f55008a21845094f87904e110c4114f81944a1e145104f77891a1c5a7aaca0f1cbe0d3c72d8f55112208bc509886114393d560cf8a0f1eaa3ddc229844f1eee0a5c8c583449eef10041178a129eab067c7aa8f771ebf3d7c4b44f77833e3d547c0845505ce3dda7c0ca2b1eaa3dfe3228cd09eef126c50e4f55833e3c3c6ca80110b163d5436e4f5f87b244227aac69314393d3e43d842925ad3c3e170920286272d6418985be9dff067c443838107ae115489c82e717a225a47514ec1833e18c43704cab8cd232aa5f7cbef0e653a8e1eb8e9b911221ea74ac86114713a4e3428a369cc30e1c0f2816704ba0a647304e75819e3ed2730c1e52099395e00d8ea29c97122c034487983ca059c5db88792299391608b8ad2972f2e5c678c29505d519fe33f87af19e221fc3a8884b123638dc96c8b9705d538c60678e309c6f22144b488b910f616441ef4e3186de0c92064c0c90101139627292169c5b12848e54e299dae3cc46118f1109864cda70dc3890c662e82707c883176537d6235832285db113c22a82b505d937963a692489bab08443a48efe9b830de48e84c998c52449a5f8c851109e1d7444c47e7877a1ce48b6933719311f963f287e7002100ee1be8ecf01362fc401d47d38e7e347a2a8c7d30aa21ff26dccacf1b8e2b226d7cb3714391fb63f68e0e9b53060c0084da781a205842e64d9f8c5a0e2406981209b1718b46c1c38f10a134761c78b8e8827022404584129a1f218472c4cdb953e2a8c54c88b3153532ee5678c27984e2b222ccc599203d3276519897d146d31fe3458f7698d34d0c19289b103b60f925fbc371215a021c0bf8bf6987f22448c44c3790ba14843bd41d5892645c200ac1d5002a4f42619c4b9090a14023f7ce9315f90b16008821522d21fbc1624bd98d32428a5e4c2151c8a1cd25bbc4c516af17bc34b8b458be630fc2f74b43a25a468a59ec6990be22cb60ba86d893171c4c38881e7092a01a24c2c0d50cd617324bccc330bdd25263f689458fde004249dc405002124d6915807c849b093422a467780d219dc1718eb292671cd41de87f4926322240cb9107089d226e3e68af88d8732ec56744fb8e920ba412a408381a61b0a040c081010502161bf8e4d230613ea041c08501060042361c37f064a1b0c66c85470ba11e863f180670f42209c29c885f0ef6226c7cc4929833e18c45a6492384221d247cc4921871e247e3108854920f18cc5b149018fd61fa4008472391122e4c22746b3897a38fa352c6231ed5004e3188047002519fe3d78c08843706dc10d45df9f022a3a2d6d1591ff103a625b80e88a3b43048438545228113ce0238d4901de336c0bc8c9c88bf4a1422f8211219e2d0c0bf8348893f03b45bb442786f61d647ff42ef806a00dc63e899685131d143a6822e84930e2c5e44235911e21520b4c3891339055e30c8ef6811b2a047c58a1c80f70e0c5c7404186e20c9201dc9fd0c42237404d80ef049210cc2fa40319bca2aaa00ecb9b0089005614782568027164c3b085088023004424f8157107100460098015002230dc04689071a1e00c47df8c7f20960fd40098011002a08d400e804110ca00ec5a2835700f605a461189850fa2)) (q (ReplayFast.packedGroup 6 0x2c5c422916710be09ec5674b1792f6290c3168efd0c8a31946c18a8a912b25ec521802b14ba038c5768a2703fa1e5454591471fc913b631685cb16ea1914276880d98d22bea276c97b14861e546328a8a81f3034c1c48e2725be03e40ba880d092a357c7eb832682eb225467d40f99b3e0e243168d1702ea13b484380f8805718b40158e29162e290a714c3070c5a0df442880e31c521e543ac916708020d140f9885f248d38a6015862d1d0a38a46248ace9c532264634cdf9159d00ae316837d10a2038c0158c199ad62b3a5f8c0d3268500ae57280e3005613dc5608a9f15da0d949d48d2c89ef03bc27b47958f2a362a4aac62d10a11e5601580e306ca3bac567436590ba2b3a015c0e30c6a00ac1c78acf022e2674065836514ba01d48bc8b8f10c24b1a1b2c02b159e038c08b838f133a2b940658a4315da18d41b284a385ea1b8c1a98ee486cb1a84513402b81c600ac1b28a5d22f20ff21b2cacf0056378c7d38865151618d4071811711323bcc7ca8a430172355a015ca2701c62bb41b28a5d03fa2a2c949802b1fca290c1c4899d07f900ae1b28fa7144e038c52e8a8b15ca10cc521838900562a2c7d38a2706ca297457288650866290c071863510aa22645678ef3022d10ce1ab82f51c510d965138fa70aae0d9452184331b9a2b940e58a8b06ba038c5678a8b0776045c624805f0efa4052219cfa710ca0df40718acf17e2045a1b2c3890c6a038c5fa802b959e00ac08b434181de0df458e84a30866304a071c34115821e54071816b15f6220456d86010bf62a7c1b28c188bb303442e9416b82d625541a08ac101c62ac42fe8a9f18320c1c3a5879510ca22643508dcd0bb130667568a4282d71e5443289551132038c2fc82f11832389c0b58a430712345c36890c098330bc47568eca92ab038c3ca834115820e3c4478adb0c0217ec54f89ad1561038e0718a4312f6038c5218ead0712255431990831c4e386c57287951102223c54f834115624a3c23c85bf01722b3c092812110c2066c0ca8c6901f2005c4d8495581c61e5460c8ec515ca3e744aa88989d8b0d040718c191562290c7568a9f158211e465f8acf10b2496a60cca4312f7032c56740e382d61e54071888315f60d044478adb15822ac44f6895515ca11e478c8a9e92ab1e54441888f15620d0456d8afb15821cfc87840e3860e038c5728acf0f2a21848b383911c2a18cc87e40e381c60d92251c3470246048491580d103410d96558816b85e20c1c76540e381c611e454f83070d423b2a071c3411582167c54583070f2a280c4e1897b0b7616fc0a680bb12aa2bec4408adb1cc62b3c4308a7522ce0bdc92183f10d4243dc54f84a3201e20d47a388a5073605ac1b280e292ab0c1c3ca886511322b3c31988610442459a3cac34115821e541be8e8521b23d845588ae5153e11e47ce8afb13da34cc56d4795868229744aa879515ca30641a78391071229745458a4305ea289c0e58ee71e1a2bea60ccfa706821e545728f9f15623d8454f847915823b143198c189d8b0d0452e89550f2a2b945458c0d10aa290c3a682f506a2289c714c1cb1dcd25561a08ac1071e39fc86c8ab115ca3e747b08a9f08f238a4319905311a2290c3a68a271c4e0d4c83c80b912a938a657d8ab1183327b456d493d8e7e39cc3cacb73220a1cfc7a2862d182a38a476287e686831e543108f85181a420471388951f3a0d0244ac3890c42430449e86d11a2d0d067c289fd0e7e2bec1a08a8b159e218444a8a7486832a7c5588f8520aa2b6c30383410c4242044fe873f15ca11e47138c0d0712170c05c8c1902493e166f28eca9e1b216c8b34ee787760c52765cacf10c2459a70fcc651aae19147c24c418036131461149ff86fa18846a48b1d1882387c4ff4c418c422c742638d4903062b8a4ffd1cf0bda36c2470c1831b951e563a583b08e1318842cd84db90ba10421fec117159d09ee08b88510e12172c3228859109e2cc43a88899133a3854773827b10c200048928c41080e47640f99257251509ee1fe827b15ad0ff63a881170e12172c8ac827d0c8a105c42c84db15e627fc4bb8af715d628947658a5b14820d4c0fe82f510da0ccc43483c307fe0ff43ca8ca911561a244708f0c89b719143a884da9fc7218400044db90b24b3463184da9dcf045c42887090b96456442c884f1dce1d4444c83d31f7f079c1914eeb88221da2773c117166236bc44587689baf034c81a4bf18c522fc26d7c0310c4a10445dec75f16c12dbe316800a8aa310443af90bd006110465ef803110b21ef4208876300be2164624900b25ba15445b785b11a3641aa5b7d2dd1af64ea466d8c0519022bb2208c85900624b745ef8daf070e0e3467e8b6f189211b4916886108212dbe42c8bdf1b5e0e340188d0d11322dbc5de4daf90b200c45ef8daf201634342d88dd70aa221443148cdb1dce2b944208ae09dcf4ea4696886123cd154642c900b25ba35ec2a84bbd90b24b7492688690c8a18b42e5846d1779375e06580309b5f00c431288509a1b184c775885117c30e3444c455195d221642d58afb15e24cac57b8c8b0aa248843fe857d08b52f7e17880309607240439b42f18c5a08861c890828063045c1c889a9022e1d345ef822117c200c2110c20f224500c611081170e9a004473b81170e9a0e4458188610442) (ReplayFast.packedGroup 6 0x29bc5c8903084fb04040fa80f514ce189484080f882eb07d407a8a670202189400f884b0e9a03e45178fbb03ea03d453381010c4a2dcc5378b6314ea2cac0d98a62820303d4533862d04fa29240ba8a75005e29e407a8a6703ea040451787450c8a212c2e6888d0172355c531427d81ea299c31681f502ea29d43a290dc82eb29b413e81750c9a3eea13ec64f1f7507a63148e7882eb3eec0ba8a630ff603d4533864503ea2194535862d071e172c5d08be710a105d607a8a6702ea299420b87fb0c5207d43a5884b1f3a22620baca6d01ea299c0fa857d0d160bc431681e902ea115a0f4c1f509a232542be8a131a9e1df43eb87c912a6276c4cd82cf164229bc450873f174234ec389827d071206dc0f4417589a2105c53680f514ce07d4357860105e229a45098e2713fe05d416b8a4912c230bc211468b89a229b43ea8c9505e207d207ac5ab01ea1aa47ce93ba88af1a2c36242cf8afa0b3c40a88050fae22fc27340f583ea03d475681f514da03d422b8e1b14dd115e0fa80f514da29945808a7508f20fce6459030877318cc84040f594da07d451780f50e8a1cfc3a68a7514de284c7f68a63165629e47f5831d90ae29ca07aca2f14da07d418e8a690c32055c5bb8a6b0d222f4c73680d91756298c07a8a4912c2307a07ac1f501ea03dc10b8c531e0e1cd43e491b51dd10c76319870b14ca17f42cf85d5145e07d44a989db13363bdc53c86530ca223445318dcd14922584719831d06a23b9c0f981a522da0fcc22b83b90d191c2e0fa870b14c6232e447801e8e1718bc77b8a791b9a1c2a456c4bf26511c2e20b8a2f1492258471983511fca3b9c0f981bf2112284c1c88b1883eb07d496746418c4219020fac1f514e222b4385807506ee3e0c536899d14ea2bb4309901c8e1707d4456890911961c2c5b08cd7122229aa66bc70d1b992d864848c4914d5232e53881f5121218945048a7511961f4444090191dd1232e48481f50c4a232c4254a098ea22d82484c909115a3e7444c8e84921318b40fa875121ba22b680c88ad03ea05a407c48ad94e240645098a49145e1aec4568a6291972cc453548ada04207d22f1c62d21a10c765248a6312c23f920fad02303ea29b4128902303ea29b444592cf0c4a0c74524802f14f2284c2f1875d1eba21545319089071228ba2f1ca7114de0c745248d7514d21b8c4658a6483eb0c746ba8a6f20464b3c2f18a6519ae284c5388a4903fa29a44a989db12123d745318e4903ea038406f8a091789178e6ba8a690d0a0c745248a7114de1b8c4a989db0956180445685e31c4649b218ed023259e2074967862d204600bc81c888b205a29ac81192cf005e29e40658a6314de08945178e1d0daa0d7482c8cff063940e60178a6314f229bc5eb90b3145e284c80d8785206329cc42e8a6a9aeb35d4535502d942640ae1bd8c9e9c9329c452481fd14c625841ab83389aeb4b3c5379023005e29e453886e310ba29cc3c28e491aea41aa811ca7121363eea68ec6351a392dae3a88b6aa0434b3c1c7862d203b29ac42e827a95db1aa4576501994d60e445388117200e18b4517901914c6216453c8c9f04a22c5484d80b916da355c52450198c5a21640058a7916ea426a803c0cb022d3bce0e28ef3201d3fce0cf837508a53f5e26385ee83931e4c0e48f389f7729e47cec85914d53e1642b8a789e83026c7cd820d1e8134c669888689e631d0c08290d69e1b0de430f84f29de720bc41983188c2318448934eeb890e4812772c4bf0c2e2d5a765c1e709221332762cb432276031a095c03d025602da75fc3731ffd3aee1bc8ffe9b9f12846e74ea995be15f457d464193fe1902714c5ab25e1333e432918c8b0322cc2c040a78046029a051ccc7014530b67758008826f006c66740cd998e30b2040c0cd010104ae0958080826704cc04040f581ea0202061c0c30101031e0638080818b031404040d7826e0202059c0b30101006600c80d68277006409d4017802e04ea2fac4bb0c3e17d260ec0d10cd6307258fc047163d1c2e5ba870a9b3f2b3c5658a9510822ada64cca39045e29aa385c85d0e1628e442e879f045e32626c1ca1d166e2b2a64cc85f14d531a60ce8ff29833163c6948c19150e28c450a8a4b05ea3afa60cc02b18d2284460c8a5898d330bc5948267147d10ee5298a81185e2b2c21d8266899f006c26748478eae32623d4c6d9108e1b72385c7a510ba1ea43d3879f0efa15c4634870b099a15c4634884d113218cc4284c6987062b2c5678a1d150230663e88cc4878f11541e3844e8a3f121c28f4be1a1062f845b94b17a3763cc478c88988a2b49545788515158a2a8c75d8c0495db2994536884114d10b3616687fe825f04bc040497b9762032419240e38c62187c56d80e3158123762438fba912b067c31886d88f2b1524227844d02b60a6403443fd8d5249421e3c2b5233d039e07580e7078d038e0158d3915f100ae071802b07f91906077837d1c4e3aa446e92a089db389c83c402b81c62bb42768acf005635ac57286e30c8100ae316802b14ba038c576897b14861e545458acf112a4a4c7ce88991fca21540fe8391144d22567ca80b91aae4b0a3cac4ed01c618b41c7885118321e52406c0d10cca1732276c62d101a18b477084ed005629744bd8a431aae39fc54544ed89da22544bd80e30c5a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9e6898649133638943af837b12a92f8e1b881f8975f1d144684ba9906e21945f18baf07222ea25f1c86506fa2ea25d7cf8110ca3fec5708943175e07f41c783890cae2a14432894312163f925e3c86510292ebe4328ffb1753205471290f915c235ec3168f9f12aa351c445888d0ebe1f8493292db180a0d0455d4b9b822e0334430803116ff011407a49b99c4a1df432292330c5a172c2e690c100be02e432b85e3150a355c4dc885096c70b9c8964a719122240479e8a7096c3218440b4b1991221a5c34c8a71920200441708824942721844328816873b0bfc1ce498983ae13ea484c3790871144626284c718b910e60778ba2886f2d8456a44298f1a1e1464140e78baa1a1421c4017a5ba1df41a789090a223e0450980171ff60d6c4a184291b2a240421b8b9b22e60d14008821727d2130c399881700be039a21bc4290a223e0400b8ffb06b6250c4848a1314e21df496e8909142610a42888f81002e3fec1ad89431b2a24048dc8437078a1f842facce714e910e65b09234886f24242888f81002e3fec1ad8943142610a48dc92dd1b2a24041a7877d112210b421c84371abe17d44c4874724dd26264cd8a750b3e2bfc7138637024a02e44c48b250b7d17d62888a131f02005c7fd835b128624245388429942614447c080171ff60d6c4a18909069e4b743be8b190426026c03081b71a7e026c1098061036e18e407785f508520c8a2face0525ae17d43b54b618f0a2b6258cc51114ea2c6400b88391ff52c661a789090a22284c00b8ffb0bf218142ff87e11336357c06983a52306123c2e98b158c8a21b2583c48f0b9d2bb6318903294eb2afc3c28aba802f284c484834f25ba3d740fc801701f2205200bc88d03f234cc7428059002e218a509c5111f0224241a792dd0cae0d847fd888d1d0e144448492dd1f02195c1b08ffb111a0d3c7cf881493372abc3c28aaa8fc32a743c28a988a2324241a792dd24162ba45158511148e4a5c1b08ffb1eba22345518f9f16b22ad2288ca2b12120d3c96e851112860d6c7fd8f5d01f222340fc8ab519f6284a288c909069e4b744cd8ffb0a2222443f0842d1abe4c223f0c2130fc1144696e834f1212266c7fd85110c72358c0758c7b1e1e067c3f04a63880e10240084639a372084a288c51125ba24243be8a630c72026c2fa81f30ad60f149454a638a2224240778639a5ba0d3c4cd8ffb0c7215ac0b787e1a62a20e231cd2dd0b121df41e288230012205a288c90925ba0d3c4cd8a631b2a24047fd920b0efa29d48b98b9b068a004410b93e909862a8c7fd87e112120d3c96e863f0a2218e440b4a7595463654480834f15d246e43f0858b25aa10a46af8bfb156929c669b881694c72a8c71392dd069e24244cd8ffb14c63f443f04a6395e20d3c5748a2b14262ad45f880d3037e2dfc23691bf102d284e5788aa3178e08a4583499b911a07e467d8e85028e2b4a484c34f25ba24245158a8f06c60d5c1ae8ffb1286291c0fc8d471c4e254c7224909869e4b747c08909150a0d8c1ab835d1ff6250c32b81f91a8e389c4a9881492133e041a792dd0f0a2a241b1835706ba3fec4a1865703f2351c7138909155e254e069862d1d0a4b7c4459034921316ac40ac117102d195e32b8a3c8c7f22448c1844f089a06741738068878b1d1c2c48822837720f45684017878a2ebc1b5840117c60d1400b83a3057206ec13a8bfe802f18fc0bd80168c7f18fc0bd813a8e17183c7eb46c585ca442a346c74f00111a2e3a18008846b186c58e41f5833e2244124417586ee08d207ac45714ea07d4345817514ce1d2c532873f14de11e46458a731f0a1a3422b81f50d161cfc07a92288d1b1a2c34681f50e9629940ba8a670e161b142fe8ef514d11c2e0ba8a6703ea1d2c532873f14de11e422b8a75105e43347dd46c582ea299c0fa868b0e96299439f8a6f08f203d42dd468d83ea1cfc537845714ea03d44418ca314f11a2e22b8a7501ea07d43458a2f13fa0e247568a6910a229942fc863314da070e2be81c28d173eec3458a6f08ae29d407a8ca28d1705d4533868b11a20e3c5368c1321e229a2345c30701ea316a22bc1f508ae0eac51744578d16298c017845714f11a2e3458d7303e91a2e31a81f514ca18cc3108a690d1a29bc34586af911a1f4a346ca6d005e29e40ba8a6708f227b2345c02f14f203d40fa83ab18b519363128b62863b18945d4417583ea05d451780f5063a3c645318f9d0c990c760fa862d01ea0c7473f838f111a220c5d08d3114f10c760ba8a2f01ea298c18e864d98ca29e218ec02f063a07d417888571d2d0c7653181f505e2284c3168175145e241c53a845714f222045b98a6f17220c7222bc0f518c905d60fa817507e70bc4167cead01f109f689685d282eb07d4080c371135a0bc43168e8501a62fc48128e2702420a6c96f8d1701d601a422281a111024baa07ac10101ea299c312817504fa07d45fa873f14de2d8c53a86450b9611b41f9427d83ea03d453381010c4a05d47348a1304fa07d407a8a67020218940ba8e6916c629d44408b7310ae3e4a13ec0f514ce04040ba807503ea18945b18a75044a29ac42e8a730f9a3ba20bac10101ea299c52481751102223c53c8a6304fa28bc6ab80b9162a29aa13ec1f501ea299c08086252102284c0ba888f14c62d8c53a827d02d2) (ReplayFast.packedGroup 6 0x195c21986a11f0113de432832b1ff6039c3f086351c4a1d746054437870a375a195c0e70fc23894432894d0ec20cac4cd88390c1210dc27b883a81d312dc25d80470bf203a40908123018a06540eb8c2b19e513de07387e102f2487c7128865069e0d641af89430cae13c602392ed0b2618c4701850b08ca03149f48120867b1a643f9432b82f2487c07387e11c4a219441d8839069e005c1af85f90ec2195c64b804701a645548c2903501e744b40a840e790ca039c7fd832b18d603ca195c86501ce0cf2079c0f302f2487c43280e706563fea079c0f310ca13c44cd8649102e425c21b44f189ee219407384f081e721942a8894301e6205a40ac36f1abd13de43280e71ff613440bc921f02220d7c32b8d4909ee421a079c86d02f2487c1dd80f28aa321940738ffb02f2338c90f40e790ca039c40b44f7988a2c7224fc04504310ce602f8c4881cf0ce40738a750222045c26884f702f2039c53a8111022e184c19c921f20d6191463280f381e6195a19cc0e714ea38944b6817910ca242c4a185e701ce29d408881170c2635ec7c0801703fa329c5c6833881cf179c0888d7b10ca12ac0738943102e329c2a88f8081cf219440b80e70cae044480340e781ce21942a8881681cf3e042f3811110ca005c0bc921f077620545d481cb093e3a1407383151066319a073ce251116039a40ace250c0210dc4458d3289eb184c6b7417990ca05e47fd8111102a21947128179103a3fea0bcc17909ea10dc7b787e090a7031c090476b896e1214801463b8c3e011c91c8ce10326352472a801082f318ec53a886509ea10dc712883b107233d400b85f913361d840b980470cae0d544a18e9119c248e472a8179002118ee27a8d39086d17d644882e90b26442a2f3c11112ed13d67128891033e179c4cd85f502de13d47fe82e70c8a18ec6688eb28c77044441b8e250efa1dac436882513720e9416184508beb21944a688650efa3894448819f05d2092496b8eb314c6060c4a180111256164441d918306aa195a2f3c5e710ca205c3488cd314e9179e712889102de45243f044f5a25a3ff224fc111178d086643080f4822321940888ffb16c2389443281111ff6086448384368433219471281111ff6214c1d5865682230864088921f10ca0cae671894284330cac10c84371072180c304860d14ea266c24f87e084332194712832b043204444a1877d1122065c53982e9105a164c2c887e109ea20f41a7835508aa460c32b44f58bf2181453a84578d3232c2195c77d1c4a08645388111065629d45398e2512021ccc26389e100210cae43284370c060cac673883f0cae1f8401f8016865721944a183551d3210da10cce2510ca1d244a641119c4a21941958d51002e13c40888e250e8a3a2a088c8650bce005c27885e7065604447128be30e8a08647d680111426115c2fa8044843338943a2832b0e6638945f187450bce0864432811109a2130c27a888b008a2d822f3c32b17e913c641d8ffa8433086427885e71d1e03bc1a645e781ee389443285e717c618ec62e86568bcf21947fd821901ee4cca10ccb0309e246dc43284c7043200442068183065604442688e25173208447cd84370bce238444b4b9986561cd210cc32b04321cd4581ce2510ca1d2453987451ff529ce432894d802e20ea470cbe308ae214c32b46b38d2e1a6400844f181de0cac2fb88651faa2f9c40b432b89e23894480832b14ea219407b86b289e3219471284f11ff624041958a7501ee1cc488183488d672e6440b44f1865627fc53a432b865638942788be318f6195a195ce2509e22404088888b0bea0dec19545f589a2389c075863306fa065409144f190ca1754088833d8bea3fea147c2111b81044671287e1022204ce3f486b282231f845fd84f11c4a1d1c08884b90ac204cc5f18c95008a03d4206837d068d04ce4328f4314ea13c400b8ffb1d3210dc4328e250e8e3d0c53a84f1002e164c3188c3320ee266a088c7e1051e38943a38ca509e20444062836f136104467128bfb02223d0c53a886509e2195c0998347069a0dd41be82191ff6004419e85930c62065443290af0c8a1b6434a8816867b487c6188436826713c44328a6319ae1b54022894c822b240403e8736822304445f9834682231d1c652833d069a08640088133016e045408880c718790cf619e840d16050a3e3f08bfb10ca13c400b8f811c4a1d1c3be8bff0b2632547fd88e106de0dd432b8cd71b620d3410c87310022209c16382eb051e0a5c5398133074529ce90f83bb19fe1e147858a7299ff487c9de905e99af389431885930e8e1df466b89012232004266bd21f0cae0eec0ca8183162a1b62470ce2517fe18c42c98bfb0e8e0d1c1a48a63042e01f44708195081a1b6408f8645018a316a64ac88b06fa3d825ffcf4314ea219427880171b1a10dc4328e991ff52fee712874717f612f425c8bfe98f7219462ec43710a62d865b080f497ff03ac62993e897f703ac71289011c7d13c6712877d06f213c25facd511c4913c6108915f0e8e36d45d1817f0022240415a895f1f5213c44134be78d3a1a6c00849b9904a38143fc485390a6474a4bbcae10f0a2baa429ce2510a625b453a48539c4a1d7c1d982f70d52219468986490c9e205c4cd8bdf1af62f9c4a18c930b4e16944dc85e30f0a487c4df897710a5)) (q (ReplayFast.packedGroup 6 0x3d459489d51d2926563848aa892ef1aa43848aa70c6a20dc08b88611d5a2f8458b47099e4a272444c45658c52476a208c37d12a9070e01589950f9a270457b81c30aca2554316884b071e284c79a8899165625dc79b41c38f9a10443848abf0386284c18389e12141284e4ca8c0b1ea125de4ca88d11e6a1f349d487c91c3634ec6e68f5103e6296c9548fe48e131f342088a250b56270457b93a9132a27f431089ff1ea2296c8448f3511a20e3c8ca8ba119463cda208c4110e1225da208c7cd157e070c2cd84111599070e2d587cd138217e431a86331c863c148ca81c293c321844bb49c190b225da4cac99510b22b344ca88591da9266e3168f67018e04724cac9950f9a00aa4cad3a90e7e25dc96e8af7132a2b6443080f51fda44a24cac97727521cfc79b8af70f7a017c35489950c8a3bf4628499599462bca4c8c62520a525de56787cd159925361c4862d25be375a49ac62506722142431c37121d91f8639f8c408f531cfc388476786ea1d9c5608d011d22159c5318ece8da31b4454f4767953e00ac368cce715f11b265318011242608343b346bf8e9e315a35dc0ef067a3a4423e8697002117ce1eb84a9878e0c8a252c32703ce2efc19243dd8182000c5c543299dae1c5438881b7100e34ea162cda507ba36940f383291b4a079c3398bb70b921c5a081cc350c3e12fc7e3874101da17bc2b591cc81ff186407f8c0d071227f408190c1210e034c36886bf0cce41a47fa900c82073fdc07f86190206166c70d81171c4e0b1407a84a5143a2a04565899114a512961c480ef1776026c2098934858b386c30c859b181a22041c4802b058a03bc60842c5822e217c6cc8229a752287454082d7234a2b32081c22901fe27f43a681031fee00ac1628861143a2a045c8833590be2b32162c861159108a6081886101fe186460682291592218401581dd91662b2a081c0f50206186407f8c0d1102045c7fb848903ba08a2116cb791e8108a64408ad283bb0eb46dc410381fe27f43a689ff0c32303444080f507123fdc0158103150a29ec50a8a4b151e1e3c11481dd11fd08a653e8f39045243bc0eec0d917a62a02081c9ff0e9a389c44080f50056040c0ee8a57248a29820eec357144228ac0d7d22f21a5040e4ff874d01ea220401586190206492c5748e5314ad040e08182d7248a28aa081c961083a26d447f80d9182103fe7fb802b01fe040c0d78881179e412442d81dd147a28c45078b9110ae42820eec28901e906be7fb80ff020607743a682c5045a33f4244863d06a20bd45bd83f50056186419a8b2b184a06bc570422d8c320cf47cd8697045906be63281af1c3e355c2d986d6866b12245748af117d212842f9823501b218f47408c1e858b03fc0818ff703ba1d3467e802b01ea0b145748a8f1306282c5518af11b8a128425484a5046a2f9459d863c858b03fc0818ff703ba1d3467e86190daa0b1431e833d1f361a5c57142c58912387c08b8db883bb03fc0ee80f50aee08bc2a841dd81fe00ac0ee82f282af2cac516410381fe2eac0ab924902060b14179c85f1aa50b1607f8bab02ae00ac924810303bb077416282f31462283c42f8b9114810bce0ee8b29142a217c0e58cc115110b1651e8a8516522ba20eec85f25b9040e01580f50aee45ac3c78b5081ff00ac30c859b066a212c6e686bb16ae2ddc26387e101fe040c35f912d0be203b40ee931e820718644288b7716ae131c6bf810301a2031c34c8b4303bb00440ee8bc881ff0cd430c88510056166c6e686bb16ee2d5c26387e101fe212c0ab8bab1c4e3c445a4899503ba06dc1798d3b129a2cf46e582c510c6040c36485ed023a33746ef815d0745040e30c85f102061ea24a6cb4903ba456c62685f119621c443f982c518e503fe30c869117a6040c07f87a91f2a126c62689368d771864428834f02ae2eac4a6886110be1aec60c43358c32166c713802b066a2204447884518220364077873f04ce1bdc4bb8ef1142a292c0fe835318f925de485843b1652217c35d4267946228fc5168c2f04cd242e7408d288d77366488e93590f02289457586bb151110ee7e980f4866b1cfc30c859b1dea34cc19a8bd308750cd630c884f069e34cc77a873f0b36242c77a802b0c32166c39f8d3301b2213c4bb885b069e266c17a8337066a0fd459a925e93371cfc5258a1114b22984952885f14b525de30c884f069e253607a822f121728fc1338a2c91c3128468447f385864e323f0cc550b2d08563f386570116021c10a8f1b2446119476b46579d8e1f9a2a8ca3d14861e3c8b585511fee01122a8ca430aa228f43c7916b19fa29140228657115a28e232bce271fa239722e2d1491465154630d804489ef03bc7e88c351c4d10ce8b380f50aee2d443c78045059645aa1a0c22f14610446073811114ae0d047ae8a4b1a8e0e44508838908650d060888a5701ce0d041c783910712292c5088433a03627021a0c111149a295c52d86e501ce43e452c881d14961f646028a5112da03e4508901b1459044631680e706fa3a149a690f910a2351c4458d7b0ebe389c4a98111086605e45438a890fb230141a08a7e886718b482b8a3f180a0d0451b417981ce2ca2088ca99142e29ec80d8a3281cf219471280e70fc20cac7fd81110b8a250a088c86506563fec0888ba901ce1f840bc921f09ee) (ReplayFast.packedGroup 6 0x51c17b831b0172108202fc3b310da191463685370efa37cc10187fb028e02340ba82f701ce1dc412f8a85159225bc446892f051a3f2418d83f70172295c2e8805f16f9097e63680e70ee20ecc43685371be6080c0a3808d02ea404412f8967150222ec45588f5119e0d940e58b6f14390d962d583b305ee0f7418d425f98da217407342038766080c37b8f3f06ca4c1a101c3b3011a097c54582031501097e1d9886d18da14dc3be81470b5605d417b825f12d62b5456d81d300a21d648ee425f84be102c1f744218c5a1732205c02b0766051c6f6840b167e2b2a205c8650e1201443ac8d0d1b3e217454e8841157d0fbe1d9840a84bf0ecc0a3825f07de102e7bc8ac887df00ac0a383b318da1df439f8713037e0bdc18d802310da193c29b85ab02ea37b40e98f5b1156231446783dc84bf2b54125c73f1b15051e1d98147022e092c12f840b07de15342108ce915b5108644687d315a90fbe0a386f704be0ecc43283ee8817097c125814707662194554840b0dee0fba205c3b318da1df408b8aab0e7e1c4c0df8d25069e436444691d684bf092c0a3811704be3cfc1c7888f109a1d14015425f8496223c0a38117071e436418388d10e8a1d345a8424b828e02344328307072a092c08b83b3120e2a2c101cded0901051e0468a8104be051c447838f11a243643a28ac91e7e2b3a0a3c08d02ea051c5648acb1502097c4478967154e34cc4688ef514a61d444398203159d097e43292f51a25051e565808d07660bdc45986e3106a21cc5408aa7159e051c50e82438c42002a0a3c1cb0b6a0c6a046cb2907e231943be8fa304be10840a386f701ce1b9c121867f1652051c37b80e710ba051c20b840b0dee0232205c42112da10843af8ab70822051c63283f117fa050c59485371f460bdc7e48175076625541a78b7b16ba3fc41778c6f034e1e1a121c41710ca1d143f18f991e061dec42e8469186e102c03387a10a720acc41182eb1116090c97a896d135a1322373c4170a9a21740468251158d051e21087fb18ca0fc45fe8143165214dc3be82f71f9205d41d9814716f62d7418b88bb037e24b43ce877101ce3c5437385ab0b66045c7538aca8dcf2ca417b83f11f92319429b817517fa050c0a38b7b11762d747d188e5034e07441128055124e195663283f117fa050c594853700a21aa432a414788422ca43be8c65069e0d743738147143228843168d66828f3194594877d08421b9c1a8834f10ca1d7c128814712aa293a0a3cc130d42255455592f51222051a373c351069e21942d5854d0dce094497a8ad51186045c2ab845f1223433c94287a908ca3a92373c35d1442287c3198a08884331941f88bfd02862ca429b8fa305ee3f240ba83b30842008c05288bb116e31bc47a88cd11aa03042d9812900e6277441a44b380e604a2210c31706360d7401281a7005622ec5958b0282eb05d44ef809501260ecc1f8842082eb05d44f386e7140e207425945e38ea2178a259ca03076637b425989ee91e721744f746e793de1b9c636885d06551b9e0ba89e707660bdc4f78c6d10da1df432286e713e61c642e685f90126025c30a89eb0ecb1a1435c471981720c6c0df89108dcf0ecc436864518da1df40ba89e713de20dc41d8361139e1a2c3138c750eca3b147ca41759a2616ac32489f313de1b9c50381170e3202e4319817513ee28242cd822e82eb18cc18388f3139e26f44d2834f06a6277c4eb90791cd605d2479c74d04a223440b5878f22d51c662d5811700de01b4035804f0126012c02683b305ee0c5c18d834f0c662e8464181cb139e1d3414888d113ae31dc4ef46e793de19244f983b305ee1b9c2cf85b313d60c5c84b835513ad1b9e47989cf05ee0ecc636877d106e27bc32489f3106a1b9c05d831706360d540df86fb13ae27dc84b868b13d61c642ff8e648dcf0bdc41a8c6d00da01ac02586e711b223c409489dd1e911b9e17b8835139e261c49f804d0766238c0d58d2518e20d544ef89d70dce228c377900f13f51b9e37386ed13f727dc79889fa83571bec0d548f398da20dc036806b00960ecc17b836100920c5c7d18bfd017616cc094883511b623cc4ee4b3d85c222440cf8f8f08a63364495467d80ce018c33e4061813601847674b3b90ba2f7a59ac74900112c5e38889370f850b161628d408f9f15d43e7906c960723940e845eba2e617ac1a34af38c360cf2571c29b02ba01a20eecead022e2b3c4d4811703b929d64598ad281f726a453a874b022e347407d41dd959207745694a75870637624d4c9c90451265642f8b7e909308bc51c443b8b1a1244285422993aa10ec424822913520d3c015885f01ea15dc1a092c1132910ee42482290aae217c21d484990b629d2355cd970bf62f0c2bd86ab1eae21242964a998eae2e7253ac9d501ea01143ab8d4494e71efc4c54a2590ba3962509c0d30949278642f80f49383223c022499587e208bc7688a0e8053222c01449778116021c35346358c5e2822114c9770b5618d44e4802b12ee16ac2ab824f04523ab44f08781132a218407a90d306812656540924f147108a608b82288c6b18d4569811710c23ab465e857692ef155c31a875712ee265446889c1156a05a44ce839123b6242a4e0c75712ee265446888471381278652d8a891482422451249c180562abc53e878121a6))) (q (q (ReplayFast.packedGroup 6 0x12c0358ca91a6a280a1b3c04d00de013c036804b00d623cc65482ab0582277c04a8097175e0d9650181c31001041e2fd8649020d0b061dd835d08490aae037806d00d6013c025877d1e4610a2141c8f30506281c04a8097071207e450181c310050a0e1418838851b0fd44eb428390760d3c1ad836313ae277c193827f835627cc0d3817513d6042c4f141758c1605d2134c381033e345a12fd1830cce0b020d5c6090c1a180c4f381ab13c509262fc89f31ce21a1431089ea83e31e7c6be87e310ba1dec29d85211e0506ae0b989ea834f17fc0bac0d313cd05b69f480b6829b1ffc2a9891c8287065c36787e525a904a61c08f8e815b0b8c03440a980d244b45e6407391022132038c85d1b5d001630b88ac8007001411280710862000a002c00507660124436830723a6397c028814d04bd01c600283b300be01244368c6d0efa02a417b8395044a000c32781431be20e6c7a4834f161e0d7c54083eb034e29f44cf8a830c4e3b3c53f8365073e4ef2001cc6d076621b429b80a9051a00940ba82f7115606ac46d8002800b017c0248c6d076621b429b80a9051a0094002817505ee271c54683f11f462ff40d38143117622ac637892d124a01c441a8ef900e6089432a4071851a1bec3b9879c8093017c0028071138e02a40128175076631b4436828d0a6e02b40248fa3034e04a411281cb125e1dcc054802518da0ecc4368537051a05d463782f7060e20d40228ef911cd04a663683b310da14dc054802502ea0bdc0d5807310690126054802518da0ecc4368537051a05d403880ad1156240c467805f082e0bdc1fb804903560d9c18b88350b6642d2056c05f000a2be41d9886505ee0c1c1ca813d0c9e050c6f88add07360d3c448819f07d643aa038c417015206fc02f83b305ee0c1c436828300e2193c0a18df1029a0e6c1a78f5507d60ba41fc83dd158e2cd47678bdb1572339c54b407198da0ecc436853701520a34012817505ee22ac46d807100a208940d58003906a01cc00181a705560e62039c0a918da0a341d9886d0a6e05d401288bb11ea22dc47188ab11b60bdc0e88c9b04d202b4094807302da09fa038c0a9004a31b41d9886d0a6e0a340ba88ab11b631bc14182f7060e1aa4448819f029a06ac0f888351eaa09241f58fa317fa069c0568fa1025201c477c439f8e323e521b2c28d004a326c37d8269106a23d42d385a511510a0e0028acf00be0e54183916718da0ecc05482830dee3de2141cacf0efa06fc572868b0e25097e6f881f185ee05d40548025076621b46368537035620d414686a904be0c5a0a6c0a918da0a341d9886d0a6e0094002817505ee47cc1b083171be224bc12f81f0828f046c08f86311c4d038e0cf8f8f0183162c702882b1c0e33646b640a985ee0ecc18d8023000a05d4636886d0a6e053406086f70152038c455892f11b620d43b9814683e331b402f82f7106a01243b98fa281c70bdc1d9831b10da05346368d2500be0a0c7e4839f02da029409488d911de038c1fb83f106c9038e17b83b3063621b40a68c6d05060e7c0528fc902da0fec09488d70b7219241f5878d0152038c6928175060e0d8463883551eaa0fe41f5839503e20fbc54093c1133e1db44918fc114fe3d6462741f18c9216ac1f5886515b226cc4918fc103e2453c7ac941287f30c1c1b08f5506aa0fe21fdc2f707660c6c6368283073e02947e4816d10da053475743f994aa07d452543ef85d20f764488ff286cb01241b341d3807a0042054c2f707660c6c436814d18da05d42d980a903a60a0c7e4839f02da3aba0e9c0a90b66053429b80231cf9030617b83b3063621b40a6802303a616cc05480c1076621b4636853702ea0bdc46488cf11aa22ac1418fc905570e7c1fd812883a70bdc41a8c6d01ce1dc41d9831b10da053429b80e300463494002805f02ea0c1c0e98ae7136e24bc1b0939d05063f247aa8923073e2b8405286ef0dda229445488db11ea0fba0e9c3b310da05346368537004605d417b9011201e22ac45d88db119e23d41ee836504d1038e00283b31a4a017c57c835514ba31c454582f7063621944368645072a0c1c8b380b9069e074c92d819f1dde2b0415580e31bfd0aae02f80050da1074e2e6862b0ecd00163fd8c6d0f1e074c1d98ded10da0fe4002840b02863d2415581a71eda23c2205c02518da1e3c1d9886d0a6e074c6f6817505ee22ac45d81ab11b6239447a883503a20aac05681a728490d9621883b310da31b417b85b3017620d4094816d06c90fe61d9886d18da14dc0e98ded02ea0bdc18d8023029a22ac45d88db119e23d41ee85b3017620d41b283ef87f20fec4ee929086cb3e8c5fe84b313b909fe13f8fa285570ecc17b839b1e920aac13f425f8b663e820d5c28d235e06aa0a3c399073e05b478b408d871a385202fc05f011a223c0a3825f0c4a213c1c6822e811b097c0a3805f0c4a02345458c6d0f1e1df45428365069e38541174365860e2d740df87130eb20d0212fc14700be023412f836504062a121b2c05f028e023412f888b0c4a094450a89bd06a63a0c525425f80be051c4458e7e84071894504405f828e02341d9820300be2a0c446825f15aa0fbc692836506a63a1452a43ef83960d965b78a1e84bf080c046805f1506178c0a3405f840631b43be805f0ea23b641d9886d0c8a) (ReplayFast.packedGroup 6 0x17f42688e7a86cb11e426f42ef827626ec1778037006a27fc3108cfb132e264c17a8365131e0d4c19b43658e9a234a177cfb705de272c09d89bb06ca270c4d7839b1676263a1cdc88d133e0bbc4db813b13760eac4c989af203621742f34365939604ec4dd839b133e3c644d189af10ba0bbc4db878f06ca26cc64389be87371fec1b28367882e22621b2c13b1376222c440888f1386272c4cf83650e9603fa1b2c2ef136e2cac4fe899285df0bbc09d89ff13750bbe4d7899706ca0d3c01b803505de0e0c430867485df0d941a782ef13250d9609d89bb0e7e304a124c4d1049104ee01c89e502750b061bc8b78851b0d6c7cd89968493183473d424386fe2e043aa81e507aa2d2a09dc9bf10ba26ba083c75b224d025e41d89c6812b3dec0f18da48127293c2ff8a5081231f644f2845d0ee901ce7498a3a80df2b3c0178ad080db064c86f8b4c80d7110c12d825d04164542027c05f04322a045958ac8809b337c6e1404b8e2a11945a440218016008401988b4801701cc0838a070276041c503862d0122273c1c88fb3141601ac036804d00de012c0278073140a002c42a8d810eb2090a005c107140e18b404889cf07223ecc505809713d601ac036804d00de012c0278073140a024c005888f140627cc459884113ee26744f1409380e6041c5038091139e27bc80389d30c5a3ecc4ef809313ae40ac44580951405024e7d98092812f02444e78107140e0e4404b8107140e02444e78249051a0aae1a58613193d0a3603981070276281a124c249020e281c035806d009a01bc025804f00e6281404889cf1102222c30c8a0b140638544598c828493041c5038073174a04ea04bc107140e01ac036804d00de012c0278073140a02444e78fb31416025c30c8dbd0016090e64188b31405025e7d98a0b0122273c0838a07071a025c1218a02812f041c503806b00da0134037804b009e01cc5028091139e22cc4fb82491c2901ce04889cf020e281c3a6807313a62e241248107140e02444e780730772274a039c0731416041c50389ef10c2017c4ed409394160d441b240738122273c0838a070e9a0a34039908313e617e40498de513d5024e04980970ec90a3604889cf020e0e445034107820e20ea13fc7af172632aa12fc667122508e6174838b222508ce0cf83730c621d6c49480471bfe49d4075843b00d205740af92e90022161c72a8894835703bc8a78b691d22159c53141078122273c1a7810713e606ac4ef835913ae20e42fc86030c1a27ac27989e28357041c4f9834f0122273c0d589d306aa275c41c85f90c06183430489eb13c6279c0778b79163a011c25b88528357041c4f98091139e00fc7b789e2834f1ee475141758eaa2faa083c1071071054e0698152820f0d3c04889cf020e277c1ac835f13ae274c11689eb0bfe069c4f381539aba07848cc41078bf20d3c04889cf020e27ac0a989e30c16279c35d89d706aa274c0ba90c1130a199c65b41538122273c0a989d706aa00fc4e94153820e27ac04889cf008e3f42083c5f9069e02444e785d50bfe18144f389e3007e011c0cf892913a604941aa80d113ae03ac0838153035644b43648587262106ae04889cf008e24a40cf812501a2041c8ea4153820e02c4104815300d231642c68d070a161d3c71c415385c64fba083c48f090a01a405882e304124fba048c091140e041c1b0835b06c6274c4eb89df02a627ac0d585f90bfe181430181a713ce278c4f9825f1029071e7af90328357024441c8a0682a7024450388390122281c083836313be0d6c4eb836113a609fc0d58eef13e5041e048883b140d03261eb929a8123024437a409580d601b4026806f0096013c04a40918122280c035806d009a01bc025804f019202560e38a048123041c4ef888d0192054c0488f5d1dea4782048c06b00da0134037804b009e032450285f9269a275c0fe89d306a60254048823882a7041c4ef81530bf235ba0a9c10713be3d74035806d009a01bc025804f0192281408389df13c6138427a813a820f032411284170582274c083834f06ae275c6a38e2712a604ee08b89ee820f0b044e980c9044a109461283a5075a0fac4ed828d114e010447c8bbb036e08745fb80b105720e8c43081530275032637a804d009e01ac036806f009603246418107037e23cc6608ca8819323cc1558a070192280c0e1847081930aac5038367020e06fc064823286cf04d44e9834f06ba436444689de846704d439f8225012a024411981f30fce188409a89d3005e282c6b989df06cb0eec21242ab809a01bc027806d009601ac4798ca90556280c3e68470855720ec39e8107069e0d841ad836313a6275c4ef81e703be3654266890118aa1ec43998f870e220c9423280c48193032408381bf0e820254048873903e608da064c225097e27ac064828313ce26a46698a06819312fc4f587410192281c7d7802f13e6282c2b290f113cd032606482838c56476a064c9e7097e27ac083895b09723a344e981e703be01a40649077069e0d8c19283d513bd041e0838a0705063a344e941078dea23cc14189d3009a01bc027806d009601ac65482ab0582277c08383650e8a2234490436591e6025404b8364820f274c1b389f311e6041c3a2874b0736278a083c9d30582277c1b389f313d6041c6c589e687370134037804f00da)) (q (ReplayFast.packedGroup 6 0x22e41e8872f0b2913660f29081070e34bc2e38326894b034c1b78615094911ae235929c883330844808fad0021058e0688162854f1bac3e8871f0aaa38d2140c2a70dd61f4443489e510761dd4295855518f220e443587770ffe1ff43568281083208ac26c857e854f1f443ff82a718f119365198c6d14c9178e0e185e28c33022c1b98a631801183e57a8a4106aa296a2f3c0e710d1178e44d8af48b730d240f990f28b6b21a479785b38f1a1e2c21445ad92320edc02a45819cb628a492e8a5e8313062c0c48b710851154e5658c67152915361c18b4f001e077229dc4810851053655b8a1d0fa207f47558726806720c4390400b8066002c0a64539801639ba29bc0330d5514b600590168753002c1d444e78016139a290c033001631fa053c0330016029a28fc033001640ba27ac00b1a9904fe019800b027d073e00581ce894f002c01984a689e7002c83e44e18016368a23fc03308fd12be019800b095d0176005803300b9137e019905089bb002c2c044c980663be2259c0331e9501e60198078895300cc44f449b8066228a240c033166511c6019800b1641117e0058033117d117600588aa88af002c45d405580160152221c00b116d10f600588a08853002c6374425806614b2210ca830d0a29fa205c56b0d4d0fee5158a61166e2bc21f5cae9156a482c351870287a71d1c7724365a25a40a216ad40914ed0a3653b8aef15ce297c3718c9284d30dfc8a542498fda251211bc0c5263e047a0e3c183196105be062832482a318ac09dc0d30d962c1c8c14035806a20ea04bcf1d14c100d609d86cb006a0d6c04b843c827704ec01a835b07ae298404b83a5118621b209dc03506b60f4c2d68a52812f067c3188151012e1b2c62c9182812f00d41ad816f14a6054401a835b012e2244318813b14c20e0441b88ad0c7a00245d882370c8a22542c681c6846f21b443483a526b20c9428f80c482a300d41ad815102de1a44529416f949e334c5284097806a0d6c318813b14c20e040cf8151012e29748198f7f08aa0b9c24d8a5282a3034c36583d32331025e01a87fb02a20d6c1c086310276067c01f809723061634370865b14a5025e04b83c705da113c9d1818320961574349867d0dc10546318819f007e0e0436f816f0b1a460c254409788aa0a641764035807e0e0401a8a19107217e42ff86091436287c0cf813b145605448198a27012e22b43488a230db222cc2c68a21038f460c3f84151807e0e0441c85f9006a28642ff8a1b0c12287c0a88a27027628ac04b88ad0cb6126c511918311663efc51041518b2623ec59e86b28277067c01f83811112071c2f94097807e2872041c19f15d900d601f838101a61b2c193829b0b5a2872019c237138e00d44cf8033012e020c09d899706b600fc4c7413b81060d940198bf1102a0a6c2d689ae8107025c1a78033006a267c11b89c7027626ec4c9836106aa263c4cb874f0422470a01bcf210dbd00ce11b89c7107608dc4e389a3006600d44cf836502a2264c041898f006e270c7db834f06b6265c5f88e4d1f1647a416a4151812e00dc4e18035133e09a44c7813b137608dc4e38355238a265a01bc9a302a2264c11b89c7049226cc04b803705a909a611b8e8d138d05464d18249136600cc01a899f06ca020c713862704d100ce4d18237138e0b544d18033049226cc1b2828d132605444d18033012e0d3c1b282491366183c1468993130a00d44cf8667033e034c68b8cb71c4d0a3611b89c7049226cc41d8037846e271c1b0898f06ca183c01a899f046e271c1aa86bb132d00ce4e189a3046e271c16a89a3006e26cc1b2860f08ae268c01b89b3051a00cc008428d86ca04ec4dd80398d2e1c2a019c13b1376268c01b89b3006a267c5388749131e0d94307803300724f7c2b7828d0d7a172c23684dc851b08dc4e3828d107500de11b8f6f138d00d611b89c7006e00d44cb4037806e263c11b8eed138d00de09d89bb006e0de45d14037806e268c11b89c701de0b5667389aa806f04ec4dd82110e9e00dc25e837917da17aa01bc13b13761d3c58d4035806e00d416a43bb86e6117a16ac3f505a90d961b2898f134e08dc4e3813b137645244d182ef25050ee66ca839f920246821cdc91b09990d964d38237138e4a0c11b89c7027626ec04b835b06c20d8c4cb83651325025e11b809686cb267c69b89ae849308dc12489c685df1d3c25f861f12f108de09d89bb046e268c3a58365133e234417789ab13661a141b2899f00720e6c77189a6873704ec4dd82371972268a1b2c365132e04ec4dd823713460e6c01b8d1487373ab44c94365846e268c09d8d8d137508de17789ab027626ec01b803306ca0e6c1cf8601136606cc178899f131e0b5c665823706ba0d5c0df899317e2265a1cfc2ef135600d401c839f09ae26ca1cfc39b06ca04ec4dd82f1131e18b401b80330366267c1cf8ba1069e332a1cfcfb713960e6c1b281b3133e26dc5958993019626ba1cdc2ef13560d9409d89bb138619344d98601006a00e426b436585de26ac0198039134e17f41cd8365136d0e6e09d89bb0e7e0e6c4cf838f11a20e7c4d9439b827626ec1cd89930e7e00dc1dc89b31b9a34544cb43b985de26ac4d380351e8d0e7e09d89bb0e7e269c17789ab215643c44e5439b827626ec70d89b3026a270c17789ab134e) (ReplayFast.packedGroup 6 0x28e5c88e66807700ec42b883700de00bc07d8a1d015e2b2456681c3172213a45408d1d152900ee0578ac90b561aa456992f525f2044c55b86a90b562b4c97a80af159200ec51c8c6515023d746c389ec8077044c55b85ab15a600ec0578ac912ce028c26e8aca82272b4c2d586a925ea00ec52980af159203ec50e81131502319451c813701462b2c67787d910da2b341d689e0826f2b4c2d586a925ea02bc985411395a616ac35492f5015e2b242f492f880771aa42d5811300762b4c07d80af159218844ff837d1d06304c56588b3159e1d7444686408077044c354813710b64c3c01d4137805e03ec3554113815e2b2441b8ab702262a5423c813700de322c7334137815e2b2423c89ed15a5044e55b80af1592259c6c68acb022613745694113959620dc03787d101f628740578ac912ce044c51c83711bb616e2089c7d1095d03ee0a680fb106e01bc09b8aa7015e2b2442b8fdb159903ee09b811301f64bd209bd0bd0ebe2b3c1788acb072204dc0578ac902e222cc55b834b15a507ee34086b48227044c55381fb04a31d7c85e41fb82262a9c0578ac9159e07ec569834b156e0e44178813702e22b2a0fdc113154e07ec1788aca83f72b3c057813f91662b2209bc837152a35dc6df4113815e2b2409f8de3152a11e40898ac70c0e04dc2d58cbb1b0218848fe413f826e2b4c09f8acf111a2a040fd8acb198e319451c41fb827e2b3c4468a810ebe04dc569811303f62a546328a3913fa2adc72c897c83f704fc56783911a8d05363508a94827f044c09b85ab015e309a09bc113158e02bc564883700de1a8454a860708f204dc5658de523f904de0578ac91a322adc3108d111b9e33aa089c63301f6220482340fb84a22b3c3198391015e2b2456988b321062b2a057c0af029a00cc5408883111e026497a888d159e2b4c42f8c63159902be05780fb10fe05340198a81111e2b1c0898689015e0e0c07d8cf7152a2234567857d01ea220c5698967143a3a24290411381322a9c0a680331502223c56380af070603ec67b8a9511064bd44468ceb159d03ee0a680331502220c447809925ea2b4c446811301f6334487f4113829a00cc540888f1cb2220c04c92f5154e2b1c4468acf19d62a52057c0f5029a00cc5408883111e026497a8ad31a2628e204cc14d00662a0444680990eb202bc42f80f50caa2122057c14d00662a04447888d11061c2456986bd152902660198d8b1501010609b81e50df202640899036806705342138ad3056628740198acf0ea2222c5638041026a28e4194846d2112294c20889ff154e27b455b404180662b3c3a882b3143a2b2c057804113fa304c51c837d070d02be0198acf0ea20acc50e865508220e1c51c4041829a109c5698033159e222c5638ab71cb22a9c97a88730bf631942a989d5147100ce1598a1d084e2b4c20b814d12ce1fec16b889900821ab45658033069e0d742d48a39152a03fc32a8ab7154e21cc3cb85fd1ec6319c34785fd095611d42db8727085207ec22f4041882e053421387fb11321f243e88acb0e7e386c39a8dcd147207cc529858f1fc900ce20b814d084e1fec44c82b30d5a2b2c019855706fa2a5407f8ab709561c9c0f98d3d084e2b4c1598a1d05ae105c0a687fb11321ab456580330aae2a5407f8ab7180a1e5c255872703f607cc418882f095a07dc35489671006331482f841d0846419c298857314720e9409f842916ca010424080d9017202ba356c2b3143a109c569873f1c36373451c908914a508a6445822880672b2c3e88a1d14a6163c0fe80331b050e1e20b8a530b1e07f47f242b38d5a15c451c409983ca1d641c3825904ba0acc7308981114e0262356cb75084e2b4c2cd863325ea3192213c14d084e1b243568759070e0794373884317011b9e3ac81e517f22b341c38ab7106e01bc0a68a951c2e21e456546ad829a109c4408ac7106e01bc50e89d5152a1ab484646c9882e0534440883700de21fc50e86c9152a1ab48468ac6884f05344408ac7106e01bc20b842710fe287435686c9211a2a52364c87f005e08a2356c02f0d59109e01784270d5b215c0e144278d5a2b2c0a68881156e28e456386c90b360bc42fc8873084e105c529858f05ea0d4460784a10da3306c8e546c9829a2204563802f106e01bc20b86c88d5b05344408ac7005e20dc03784170fa21ab4364ca1d05ae21f41148a948d5b1c6c0a688811cb22adc2cd824f16ea17e44398552829b05343648aca829b3d148828a1d0d5a2a0436883f503fa3f9451c8c1519f61d440a68ace8da3294c60186d115a600bc3738acb0e7e49fc35546e78dce2adc5298c030da22b4c01789a9152a12ac4f28e668dcf3ccc52946d194a6300c50e86ad15023cb456786d10c422dcc5eb8acb254a0cd464c46d194a6300c79689a90da20dc486c8d9f10262b1a368ca5318063cb456786ad150228e464c924f06691b265b9862112791af65668ac7159e070c9cb46ad8d5a2b3c3a88d1e8d5b2ecc41b87fb135239fc35e86ad15951af654a8ad1071e3bd44278873156e17e43198e5918cd1ab63e98ad08d57216c64c46a7832a437c08e41f18e7a07c2345cb931d3519f64418e7e8ceb060c79d46678c9e1ad232ac62d0712284a2e3cd6f1a8e389c4a640958eb619cc5db80948b2b022c0438f1a8aff174424a91828aab))))) (q (q (q (ReplayFast.packedGroup 6 0x86472c805910c21cfc873804900e60e0c5cf8bb10ae226a415e87a90e2a2c5c4a385490c8634840598d210a363a846b18087043624ca15ec0590e7e0e0c5d88b9f10c20b9415e8c4d0a8a11948c180691c62308a172cbb10c86429c0f384cd00ca122c69080b3816605bc222917a8093012472c4219843209de05e8a250002396402c8861075603d413b8b9a817b02f41724219944a0862172c00f00e601260008861009203d210cd2351cb2086492888b324a639645ef939524fa000205ec0cb1cb10006000800e808307943a68b891cc21c5426c84fd008102ee05d80bd0a75000600088651132218407a82e50756017c03942e58002219444c82e50ebe42f408b42e590c203d40008865113201141d5900680030cd40078001287a0d4c19b82e5070e01cc1d58d5924a50e1e1a98307093d0006000927f06a60d7624f800e86a7003c17287711e9a44145cd4337943e1a1450d42e5865603d417290d308410cd651293948657218400742e585ca2b6c3c08a2515b10b961fe87810d0a289455f40018d020b9472c868506560ff419a87810f1e2afc91a873f10be000219ac3fd0d0a396421086811a1e00043a6874b14362a4c16b889c8657396434087451fc50b9668784210d02396400087450e9a494450f91ed1ed10ace1c091168243031c98f812080eb034403a413b8ce62f4209bc837026e2734746801480eb0e2c292401580ea180c2fc883715fe287c09d80150b95056ea19806882930de49f48348802b20dc57f80151616123c03480d100ea180c2fc8a1f0276173200ac5f9161620dc57f80750c06287c09d8f6b008e04dc4e68149262a17342e5846d090a031c00a885f000629b200acad5143e20dc195815b066a00520adc20b1a162b5a0a4c85900ea180c563413b906e01d43018aff02760e2c0a48663158d052603a86031506191441b8137139a319498a413b906e01d43018aff02b60acc2fc8b0b106e2bfc09d8137139a01d430182e305ca052419a80470b32022c051810c82930b8c03380470e9e1afc057814914aa07cc2e482f506aa048406c833685cb0acc58580470bf21d84172820901410b9603a860305662c2c41b876124ea2b5402382e5037e08e40f98aff15ae1b8c1a9846d0e050d4e56b8ad5200612845e242b380ea180c541864505650cd63468ac685cb1d84172825c856720dc09b89cd00ea180c6328fcb2629056e8ac8ac6827703440ad8dfe826f01d4301883715fe2c2c2fc8137143e011c1c2803f05663fe209bc83715fe2c2c112813b161600d41128b13107501d641b8aff161617e403a8137139a430401a92d30597011c1c282b39cea10da104c4bd0b1214220d0cfbd158904de4a88a5080eb01d450d813725a104ee2fc90c106de284c0698d5f268626c42e7816103b6123c0344137906e2bfc58585f9026e04ec4e641379d3a01d603a8ab680ff011c1bc80a3002208340578069091e142c2a085ca80eb20dc585804706f22bfc2fc880d0d1a01fc0518075002203ee0758b1e8147011c1bc80a300d2274424280af04124fa442940af84b20a5412d40a3891e160c285407f841a096c15a834480eb20dc585868d0bf22bfc406804706f201d40088473034101d62fc8b0b106e0de40238aff101a21840758193024229fc21b88590172273426a8ac506be3fa2037c76109e1003e03f80f501f628740578ac9106e028c0378ad3001e2a0403a8a3903960bdc1ae8ee680eb044c56380a30669003e41b80a300de2b3c0078113158e02bc5648075154e04dc51c8383160215345658b41152904de03f80f5106e028c0378ad3076603ec50e80af1592044c56382b30596294a03ac83700de2b4c03f80f502262b1c07d8a1d015e2b244c880751472294c1d982b281471fec03f80f502262b1c07d8c99102627144408a8115a60eb409b400f82262b1c051888f1026003a166c7d70599003e51c835315a60e1c567807f01ea0bdc07d8a1d015e2b240e580a3074a044c5638b5d06360d3c05c800f09d90e1e03f80f501f61fec1174353814603ec50e80af159220dc03783d710ae28e47f58acc814703ec50e80af159220dc5408353014601ba19ac335159d0d4e03f83a5026e0f8219ac88b10250ace0e582f506a60c5203fc85f00fd04de0578ac915a6044c56388131116371c567407f90b6044c56380af102e01fc51c8137150226442a68516826f01fc51c80af159a216c40b8ad302262b1c07d8a1d026e2b2c5808acf0386331203fc85b015e2b3456980fb143a01fc56441e9815e2b2442d8ad301f601fc50e41138d5203ec0f480f5008a044c567803b154e1aa407d862d0712171a0f4c113159e00ec553881d106e044c0378ad3015e2b2407d8a1d150207a451c885f102e406a0f4c837022601bc5698acf07562b2c19a813781f628740578ac90fb2218c6778a52822700ec55386a9015e2b243fd811315a622cc56581371502226459581e9056628e209bc0fb0ff60e1c64c80af1592044c56988b315963c640898ad3152a217c09b4387815e2b240898ad311662b2c01d8aa7070626b4159ca95026e217c07d80af1592044c56988b3159600ec553814d820203e209bc7fb0d521af2089c03b154e02bc56488370226220c42b885b159a03d43bf813717aa321c6bb41378d5203ec022411381f6287454080af1592) (q (ReplayFast.packedGroup 6 0xdc486990ed1511002e046802110ca16ac000809f0c660e24007811710c2420c0058a57136a371a005c86101ea258406e801f00162a1466a8a208017167c3c7924514f6255c50a84790bfa328c7b182cd0ca6194443583b50852117c347800a81bb29fc5288a1b075a0d5c768409f806200aa046c0210b56000470d8058809f06540758122808300442c5869708cd00a600c931e804300a42d5822100020104699888b00522194010404180023fb410c8029000218cc0208a3d145a013c44589071b0228fc82b8cef141d013e00f85ab011901060148031009e00aa018c0010b56241c02c4029801e16ac00081170e7e3734000801f0b56045c014873f00622e5407f40318e7e0852014c0010b56045c4838861000236f436a80f510ba219402f91f4803f0004317801f1412087200fc001005221942d580010c5e010419580f5003e1b5404f8cfd148628c43a583f110a20d3c768800f0062283a04fc0010c5e0cac65e809c803f21942d580010c5e0104195888f169e007c04ec22f01e9007e00f8cfc80832f2c0ee403b826a0102010c32b086500062d580010076218407a81170c920084066804516aa316a010c5ab0042027c000803b10ba045c39f886101ea0374432864910da0e941d991bd10d206c475c8383064a11b404e40dd8bf21cac2cd89fd0089027e00780010c9221742f340218b5601642d586a1004221940ee835c80431a842d580cd06b900060008021043a16ac02c800f0042218456d8ad50f1e0004756908a8043072400785ab10c2033407a805f1475002e2cf878f0dfe16fc01084f280030864125838f013e2dac1578ab9013e16ac3d980010e562b6454b896b15b6070c3c0800f10c203d484584750b6e3ca471184f308c23f642b884430de6287c24d80dd0015027e15785ab152e093c15e809e849f093c56b42bd8496223486242af849617a42d5809f0c42092c1c785ab174201620fcc1f900b1092e1258a3b001e0a26430805f01e9092e432824b039204d439f88991829092e2d5824b00b1093e55c800112f9092e2d58b2515aa033456d8c8b1ed2003a0e4c5ab00b102364768a408067001442c800e800b00140e4824b1f5e001435081c90066092c066808c844300c400741c98066003c4308005044207742bb4005800a003a010cf7d09bd0016019800515d20084018929710ba0faa010c033022e008414881c9004200cc08b8be3000a271442e8d5283930084019811717c6001486d4021800a00cc55a86a315462ba453081c90bf2088451586330c422b1466f800f022e093c0668f630041093e007886101ea07243198045044300140198ad30063217401841c9849607241108a2a83930cac0e48225049603d41278a8f04ef0e3c07a830713820a2442a424f800a269457441c98496291c1c4885115a600cc066885d2555008656285fd15f62b7c75492551d12072473184e30d0e3f74010424b8066016210cc85d001d044e3148dbe8067001401990bd0ebe02f626d800e806700cc7428043065615dc44592b88167159c1a4804d830601f2021c0cb001d00ce515800515d229840198af103fa010c73f888d17ca2bea021c0330086001448580f90eba4432019c2cf006639fc4e0896280670b3c0218745000a00ca021c955071218b44258d8b00862bec445804512c5010e00287fb00670bcc93d400595a6218401980050086386c319859b0aed00ce00289070085001675b8af115ee0014019881f13c9010e02180b3009a29847398411113201640668f07011b01141958a78809b010c059803315be2a3c562800515460fd405e8a47011a28ac85e8cdf009a41c42508af121221ce205ec04301662b7c0198ac5000a2a8c60a86551132337c09a907115e102360218225065a02cc0198005011a2bc449e87e711320ca42ee859515a6195c10d862d101a2d2a046ca4705ea010c5478357044a0fd4196871b07f5010e0078043011a362c059c033158a00145518adf0c021d4439f8514811b2cc418e4043822e1cfc46881170e7e2ad40198ac5000a2b7c0218a471cae02347b884a10ae2308a046c1170e7e00140218a47070600cc3578afb15be2ad45628aa310ba452c57b90e71e8e321c06c8eb91ac639dc15e4043800a2a8c01981170d5e3aa457d925515be218407a8cdf156a105c117829101ea0bdc0028aa300662b142fe8f630e7e1bdc4c18a61210a3dc421284a10c8e192c39c8e9f0d721a1c0f987c900f214e41648261055d00ce019808d000a010c3a88b9515be044c4ff87e10c4235cc3a88c21026a389c5ca8975168a314c288899b1e2102360218a2b00661d445788c1306fa29846ac8ecc808725b4019c0431c8a00cc39f862118262dcc1c7889880b3045c00740438086016418e8b31001d01660028613008602347138059121e3bd433d838f164e417202cc24b0087184c57d800515462a3c0198adf1132212c5b987591e124234515403381fe00163ab80b30c3a449c0598a990c3a01640218899151e00cc0028116808702cc30e80590eae2e544238ad30eae0ec402140b3843a18d4059821d026a08642ab86f7049e495456f8a61148e0bd455a8ac51306011405e8424843b093c4d442198aca02ca05ed16325e902ce2ab86a113aa272448540599c8e02344d44049836e0872000c8650d02000451280bd04ee) (ReplayFast.packedGroup 6 0x20a422082e10dc21acc55b8acb0d02003c568862710e6432a13bc7af11220dc413b437d81f6087c56782cb11220df41c383710d8e206c228438786fa087c567889101f6003c56880dd10f62f440ce844f191e1b821bec21f159e22440078ad1019228e41d283cb172629ac2c887b510520ba47858a1c859722441658b930cda16443da86dd088220a2165c89105960dc45e8881b1bd10dc62c888911b0a1a2c4108cb28597224406e887b187e2f4210fc2f3034e2b4c444821f019228e40078ad106c228741a982ca843f087c1b3c1a715a5087e10f800f15a2032451c895114a502b64448b930e4611340ce80ac843f22243fd80fb019228e41ba819f1fe6113c39183cb0b0a16345358a95045e0b7400888571b822b341088acb15e6385c55b40fb801e2b440648a3905e603ec1aa836115a6294c50e888914c6067c1a982cb0aba087a1a9c8890cd219bc4b4866d07b219da165c00f15a2067c63586e08567100c49d427781ba1ebc43d40c98192069e0078ad102b7056c41d40c9801e2b4441c8ad3034e03241eb82770565069e56981a7037e2b2442b8acd1dfe1b0a0d3c2cb03ce069c03284cc85970f5c95d41a780d225a40d3422d8c72187c25d8b1c82b7003c568834f01f6056c1168aa705962a041a98a1d06b6294c0cf80d30c4e284c5f88d1721760a6c8728e27230644b46d0858d1d810d4e07d815b045a054c553431d833e189c12f93008597003c568836302a62872157d149152908b607d815b045a093c0078ad10bfe182c55b82c91529093e0078ec8845b056c07d800f15a22a04116824e82b703ec0078ad1158e056c50e836306b6294c16582af001e2b4454080d317e24ab40db809b059f04dc41c42cb958e03ec1a782cb074a016c18e8aa6859703ec0078ad102b628741ad8a5306c62a04563834f10ca0af419283231c62205405c81df08d62a9c0b7848b1c5201840778639042646dc71e85f682b7003c5688ac702b60abe67a8aa682b7056c16742579ede2b1a0adc0fb027f00fc31582cb1ff103ee0078ad114720d7c1b08355143a095c1578a5315020b3c315807501f6056c567807f0e9e1d6c09f8aca80ff18ac03a80fb00fd056e315876102b503ee0c980fa859f2b1c0078ad11ede2a52157c257001e2b441aa8a5306c228741af8a81066a2adc167800f15a20d7c540835514a60d3c1b08a1d04ae000c53584011b6a2b2c0fa8acf0c4e08cc1578ac90f1e0d2e380830f10d50d0e313819f008e1d3c03a8c59015e01a219ac6270d75095e0078ad106aa294c1af8a81069e095c84c8334866f1acc7cd4335800629aa194c2e91f1d095e12b8aa6863b003c5688c6b14250bce0078fb085cb3bb450e42cf99ce2a52164c10b00690b163ad861085670acc55342bd801e2b4430486cb154d0abe371810715910a26563800f15a2183454a800f15a23c3409b422d801e2b441a7836306b228741168a5284ef003c568860b006a2a5212bc00f15a2093e6698ab68497003c56888391076338c1a7835f14a628e40a9822d154e17fc55b42298716030c08d42218e261de4399421d841607640ee842f04ad08663159126842b240488d4203880e11420f4c34317d907760ec8743209d07261178a0e82d706045964157800200ca088c2030c5a04440b58845039228b40ab8a4b171e22340ee8759210618f20eec1c9145a055c52582030c5a07740f4885f04ed07a60b581dd0e7e295c0e48a2d02ae292c5088111111a29747f58a5a83bb0724516815714960444446822f01ea217c088816b108a080c0e48a2d02ae292c446862d171e18f452d827b03d1072610180cb14a5055e20b811102d62114101862d03921d643af81132106295c52e8a4d14b2055c530834b02e229420e4c11102d62114101862d03921d445d0802106ce003c6b58df883932844183811114ae3c74530901b1656250c52e888b132905ae101862d03922142088c2030c5a39fc606884b149628b40888a4d0eba3d1452e8a571656298442d82030c5a04445268c0d1e9a284473f8a4b10961d7452e82d7109e0d3c0ee4111812e080c3168c0d145a3d345088e7f1496212c0b58a5902221d4452e92a514b6017c4f04111840618b44258c0d1e9a05ac2688769022208544ca416b840618b46068a2d1cfe292c0b5884a842b080c3168c0d145a39fc525884b006600840b5c74502d61cfc5958a568407293c000809683bb292c5168a4912c23e220e4c389145a3c74530828914a5055e37b88650ff618f45258001149e0bc407c81568363125416241798f5e2e1c39e81e71c6d0086010803282b7028c91c8010826b0e2c70540ff86d616442c58a630c7d03763db896881330ba4759408d833e19a4313825f1c82056a018c44b1032113a00fc865003e1894010808d013212245b68030813f18945b682291e490266046801f11161894741408d80422a1c00f86251496023450a80990406128c54240998042023400f886500621222046c021003e18944328bbd16ea1222010c21902f2007c5ba8020806308bc07a88610131008600f8203045e03d44308099003f000433f400b8936245a000c00100422714018801f000203fc007803101ba0234572800b10c203d442e80e7013d037604680dd150a003c046886101ea217407390d281bb1e3c0078861001603d442e809f8042))) (q (q (ReplayFast.packedGroup 6 0xcac07a801f005e2a2c055807114621a8453d857d0842180435c8fdd12c2255c719859f0af61a1c7b1853900f20ebc1308398819300cc08880c906a20cac07a83ed074e10741638c77030e34940388e33192207cc47f80d9037e0c5c05c80ab0722047c12a862d0e9a0162064c0ab00e203240808a3d16ea055c51a40c98066044403880bd146e007c039832b015638cc0648a3d19222dd435081f3146a3b0c64e8edd1c5a28fa080c071017a28dc00f8073005e290c055822500421a84519857d0c0205c451f82f10d7228d420d847913e21e4c45840c98066044403880bd146e007c039802f1486252c19580f507da02ac7198021192223fc35080df146615f40b886011c463f7435c8a3f05e228d47b889f10192129a05ec0ab005e21fc05e403382ae0534019810113fe2ab2019c0ab06f6053438d803300b105360808059003e053419580f5052201420a6c01f00e228dc0808a3500420cac07a80451e8e03645d38058820302ac066c02f003e3d340dd8898805f0cac07a8071003e0114017800500020cac07a8071019a03ee0018a34819b0bc402c82510157007c038835c813f198c007407180e2401c0074071837601c419580050002027c01d8aa4813f27f439f83ab0656001400f800f2452191404f885d199d027e39f80ab20d501c600780710baa033442c802b003e0cac07a80051132000449e809f14f901c6195803b82020fca019c01f055500860dd8021003e00140008aa90c5a3282010c005003e0004554862d15060cac07a800314760e244a6865510a2389c56a875d248a00aa00fc03300020cac07a801f14fa01c40108a3500b20eac01d8ab1013f4914555402180e200cc000801f14fa247c0104071865603d40198001003e01c402f8a3480e3007c0198001143229f40388357022234cc4458ab123da2abc0198001003e3802038c0330002007c50c801f0066000419580f514fa0eb41f8881311163b44558401f8c4a007c445884f071200cc19586d510d6007c445862510961df4125401f803e027c038800e813f2dd400fc033065603d404f822f003e459c0e491ed1ca1007e32a801e813f007c19580f5045e1954518401f8056007c0198a850f1e003c624846d10ba38bc544401f801e0cac07a8033003e00ac1d6886510ba039c3de8c6d126a0e240b4401f803e18941a788510ed20cac07a809f029a0d0204fc01f0066219419580f5013e06bc510409f865600cc312834f10a21da4432835702220404219401f8066219404f801f135a122419580f5075a4c1c42e80fa803f0e2400f409d90ba003a00fc09f00660cac07a86d522ce007c4d6834f013a05a65078dab1461007e0198865003e33f204fc03302d20a0c00f809f04cd06e60dc8274849b09341e3424f83764b72125c339001d07c6332800e8377216400741ad8ad6157c36c40d781ae003a046c861001d01fe07a8a76801f003c568807f15020bcc1ac836314a62874046807f0512093a0d5c36f07be38c46fa41a7897600420c4c0d3264903263c887930316062427383a1035a120204ac1c5093501fe03f8ab7001e2b441258a3910760d540f88a5280ff01fc04685d50d3d01fe03f8acb001e2b4441c808d158e003c568860903762a9a03fc1a715a6216c12b81a715a6399c54a800f15a20254564824b1472023456382730b5606ac09b80c906aa0d845298a1d00fe1d8456787cb0f9e27e422d8c8a8357003c568824b147220ec1aa83610356294a04ac09504e72a9c0078ad1011a33d45634095812a2a5412bc00f15a2023412b409594d6069c569800f15a2092c046809504e620e204ac095008909ce0468ac7001e2b4430681371b5a2a52125c367011a2b1c1eb82bd049d07c60078ad1011a2b1c7b7883b19ea2a541b08aa7035706ac50e41bb811a2b1c0078ad10c1a04dc6b28a9482b71e7c3f1911b03e20ae442f82731e2903ee5648acb159e215c53a40c9801e06ea046c08d1502003c56882e5011a092c540408d801e2b4407d82af05960234444815a811b02340078ad101f60abc2b580c914720adc4bb840b0fee20ec0078ad106aa0d84529828f14390ade0cf800f15a20abc07d86b3056e440c229435386ea17aa157c00f15a2032451c81a715a622241798361143a067c1a98ffd0db62a9c31882ae811b03ec04683671012202c44887b517a22e4c337819d08a21b74165c2c3030615ac008408d801e2b440648a39011a2a542fa8fe0811b032451c808d1592069c569837115961b8c1658a1d03960df43348b59154d0df60648a39011a2b241658a1d0396069c569837d112221ec1d283cb1a4a29aa165c1f5034e2b4c448835310f60f2c07d82c3070e0b2c13b818308290b2e0d38ad306fa224421582cb10f50e1e0d38ad306fa224407d8a630ad60b2c43d842b04ed0df644880c91472003c568835506c2294c50e83ef033e0d4c5318f4f04ed0dc607d80c91472003c568890106e20d541b08a53143a10241f7437181f624040cb81a715a6003c56882cb0d16323448942cb801e2b443348d5b154d09de4488df70d150236448800f15a2032451c81a715a6067c0468aa70c1620fc1a783611ebe2874345817585d205d20adc15b15a503ee07d8366843f164c3a9882281f7087c567889101f60b2c1be8ac90f5e36143a9873d152a09dc5c988750b22) (ReplayFast.packedGroup 6 0xe2e0a681170efe03221abc14d0f02045a19fc743069e3ffc155423d876a49aa110c1f50521071e588813f06ae06220bbc17702fe3aec0e38b4d067d071e75d81c702ee05f40c1817f0112088419f838b2456047c20787bf047a057c2918366881f3c54388823f1f4908f617487bf100e0e2c22a815d023d08860e380870112088411e916d0e721cd423493371a461de44994221809608845b3423d847a08fc915433f811a103a10ac07d04290ce60a682bf9d4e032a11ac09b057e084a004c2d30556002453f811988663e6a004c2d30556397c19c80090baa339c53d8761008e004c3188593203e12d471c85930ec217542ce86310146108491e40099cbe0aac169800905ca29fa004c00919ce29ea004ce5f05560ce4169834f046a002408c833714fd04663188047009e0044220833f09260462220c5870a161d6c19fca87150a2fa4545423585a618c472f8339094208d42209005067d110619c8a87046a124c542846d1a162a2c3c7877f088108d615582d3094208d42ce44419db60b4219fcb850911017e327805e83d30cfc0f442818f020a020c8c36f0321003e91d800e825f04bc007443f8cc2003a096c12d001d04c6098800e88731a7400744378d2a003a21ac693001d10ce348800e885f197c007442b8cba003a213c65b001d108632c800e88371a6c00744118a26003a205c519001d0ff600d84c517dd03a61c280e880d710fc03540b58e9e02d2051c62b0145038e44880e287731d1c1dc43fb80ca31a21fcc6150a3907be23281ee8087010c07c40a98c4602a205dc75520dd008e01180ba87e70d7c1fc406186de01821f8c6310a0101be1b7806e839f1d8431d40e58eb60392050c74f0141009e013851e804b00940e743ef804e11fa1f5d305021d0f86984810e86a7298c1a940758c5601d2104c74704110f7e3a78ebe87b30dac6b143c58fd20f121ebccd90f290f1e1608f40876b18ac60e43b18e8223721d7c75b24e90eae1bf8cb6820b1d0c08242db88060b6a1c9c0671a0501c603880f8838319c40e04093812604fa1c8d29501f50e3e9588156871b47bc0874389a0fe04021c3d39d01910e0e83a80f486fb25c40a6437ba60605321bbc4cb01950dc6584813e868b119427242b59eaa0622106c487200900261558e5f041a011c19c834f068a0ad4004825a86730b4c72f82ab069e0bcc19c8a7a85e7011c318804f05e50ce61a782ab0672397a1a8c9011aa10ce621c8ce714fd0bce108804706a10b2e023874f05e501368a7804d05950b4e169835f15060ce47b78a7a86cf190c00740098012003a19cce5f06720aaa169c2d3059d0d463a78ba305e6257c46342d386a2397c155834f01de2e8c16983670942279472843679cbe0aac10680ef0bee0d765f3800e86a30aac1658e5e86933dbc51d434199ce28ca19ccf0d059d0cae00a883885e7084435f80af214a36d2178c7610eb633f2172cf9b0d66083416542d599a628d2168ca47021e0d7c54742cb81de0de41a442bd9072043a15cc82710460b8408842b7a63e2302010d31f004100060008f8c855f000430742ab8002486a148c0010b010a3e000923e851b000416a428980020a32142c0011fcd03a600080e884f700043f7427580024b22139c00125ed099e000928084c300047fd42578002358212ac00123fd0946000925880130004004424b80024cd2084c001021109060008b0e845f00048204227800210d20fcc001269d07b600081ec839300041c941c380024ada0d9c00122c9023e000808e835f00047cb418b800218da0c4c001145105c60008adc82d300044bf415780022a320a6c00115e904fe0008a5e822f000457c41138002224a088c001112d043e0008afc8203000455040fb80022b0a07cc00115fd03d60008ab2819b000452240cb80022bba064c00115cd02f6000876e8157075c9ed401d88fa101c00e407b811a01fa038c001027e4ada02fc18b0d6901662e88ff90931010e7868e08803f007c8f4403b8ec248da017c761008e18c480f402b800249a2010c0c3016d007e8438545031235748bf90a9227d00160008a4b151a122441d8b0525ca0f8c8808240800300bc021801f005e0e0c0fc81bb0056001402c800115561e3c01084d1007636443fe8e01038501660158059000a000401d80211552003c42e8d35155d016600f802f0706220c03d83d71c1e17cc087832480773fb400f402f837600bc19580f5000a000407d4033844e0a12017c03305e20cac0178b7e8067003c08b801f103a003c42e800f10b2001401084d1065603d4019805f244900ce00781170042134400f8613006630b41c7827a8067003c00f8d8b022d0086010803302ae2a42019c02100b23c6400f402f8366007a010c01f004200bc0d98a96805f007c195802f119626b41c6838316fd00be00f88af0c520e3c00f8999109e2e3c447900a80431aa4010802f001e007c1bb832b01ea044c0658044805f06ec010802f052200bc00f832b01ea39fc01d89c0805f007c19580f5005e39fc446822f19b61954519402f800a007c0108377065603d45aa8cdb05a2000c5194021803e0cac07a867d1cfe00144468003004228cc01d80f92202336a010c01f1cfe22346c5867d000a1aa41958f190ec6272402192c4803f0324055801f019a29f200fc0330222008405e80c914fe)) (q (ReplayFast.packedGroup 6 0x268483384230752237c0c7408583ca062403f8085015309540ab408580fe07940288179010a055c08783ad038e077c09f80c5015103ce21985f08153250406c80b7024e36ca042c77d02210206028877d076a116405480850e7a3c540b6891b03be02048cc40858152116404283b500a21df40a2828d02ce079c0794167981207241e683cf1c550516054877d076a021422c80cb02ae04fc60481b1031102a60a683b5010a11640dd810f02ae033408482ab027e0bd43c686f702d21df41fa8d151aae3b9c0df81a51e2a032c20f8b37028a074447184e0810b11641da805101520214032806716850216054877d076a021402881670e2e0a6c571827c82cf224409f831d01321c5c0668189037e3b845ad40a98c4e0142042c0510c4e0ed402880850efa02a40b380cb027e05340d188910131068e6ac818882cf1254246873d1e2a29c40b3866b225a172405d913b1c4e1a9a0b3ca71032e021c44886db0dc23c8458c881105d2467410d8736815301441da849504fe043c8c180cd0792029e001807e810b01443be8623010a09841c588850cd232ac42d85930b9617340ae807f091e1214054868b15c61b14149829702ae031c0c481bd105a20a43968254810b014411e83571e26043a02fc36f17620182028c40f01921df40538051019a017c0ef808482231cf42ee871080bf103c0538051019a1df4064805f03ce021678a845880bf1164207808501ea029c02880cd03fe1df406481ed00be1cf4388846d037608a439e8711184235e40b38111046212fc1a28c4d034610e4007836684632fbc2b080f707b1044639e8c210e22044445c8b97068a2d12114ccbf01f507fe0b8864908d107b607a81710c0e03e4081810080a3014403d416787fa07fc625405180a2017e02f845882930664114405f881e029c0a4808500be1df406481ed02ce033407a817108d21924118817102d203ec1478424846305c432482e901921df40b380cd0e863084008886d074a0ecc03f84051a950526053840f0efa02140a482c702ae03240b380cd01ea08c412582ab083a0e9c03d423182e2433c2508f71121203ea0a4c77d081e032404280a70e86017c118882d02222e1c6c48711037e08ec10890cf08ca052211dc0c90efa055c0b380cd05560c541d38440846303240b387430e220d1419f90cf027e092c36841ed8e861fac10782df0e6e209c1a28710814f023420780c9010a029c07a817103da05c40dd810f0c9209ea0f6c1bb021e0d5c324824303d9029e03d81bb0312000404280f500be05c40a680a7021d07de8c1897b08d5029e06581690c9216d475381f70991021602f840f019205343be80a70376043c1ab808d00fe021406580011eca08ec08087550462062402280fb1ab2129409f42b79ab204fa11dc0cb021e08ec0c48045131639341a7829506d604fa14ac3f7166d08ee121823a8463301c065408580fe043c4fa8231010a08ee00180cc84631cf44fa807f073601120d1c901057246aa0b6c48d0e21035e3a18dfc814f11a4207805f02e205340b4877d06ae1e343c582b70c8a219c3278443119a238c0ab85ab029a032405380cd0462032c3758835000601fc85a8d5706360c5c09f81bf035e3ddc0e881a3018e035c0b642319eca219408889f50e7a3c5438883d1091a0a542aa806904760344118916c856f0d5c0ab840f0192017c3be80a718ca0332053cf65020221940888157029a44040538189019600043758c0501f6129409f81b18496071c59b41ab98120622053c28302ce3c544fa873d056d017e02f80a701ea103c064830b10b601fc17b80cd036206aa185c05f014e03d420780c9089a1df4087811106ae1114880881517e20dbc1d28a1310da2e5c322870d1a81017e05380f5089a055c20780c9029a1df409f828d05ea0bfc18080cd2202034c42d810f06ae1e343c58f650202044418590870386017a185c4950d821c3415bc1e70aa9017e0b8816901f60a3c02f84431c46126a053c40f0192029c2fc85ab01f205c4303810102060004065844d10620534185847308f24c7c15b84a109761ca423f813f05ea07f406683e3031111fe786809b069a011412b807e88f3040c06584b7041a2c740c4847599da04fa185c40f0192029c2d580f902e2181c080810301960534185847383e631e2185c40f01921df405385ab01f205c4303810106161d4c22cc35708d10c2e38981d903be033402282f500fe04fc077834d18521b32053c46908b211340ab840f02e205343be83570f1a1e2c3248c6510ca04440b8864901920534066847301960c2c053886d03120e9494440a7827e0bfc0fe80a688e7059c39e891b184222e40818ed288b31164234c1bb021d116614780fb089a055c0b8814d02d21e343c5805f08ba233c7e1864900be033422c813f060202fc65a44598c920c2e1b7830a889b1134046807f051a06ec08782f7019a03d40b884590c0e03e4116810088b305c432482f7019a0dd459c430b906620c47d585bd10da0c2c066444d889a103c064808d00fe0a3417b8375019a357c069857e889b027c21f808d00fe0a348a982f70199029e41985bd0b761ca44368459014d111606682f700f5110642d807e84c717e46a480f883ff0d743f58fac836b1b9413181c503fe06d2207c6f7076b06ec1304241819a09040d78d510311) (ReplayFast.packedGroup 6 0xaac0bec29100ea05ee67a8382824304fc148806d14aa0bbc69c839081630aac148834f00da1d8411c804705d209740db80b114aa011c09f85f9026e1824527876b024102c641c813e815f000c524406d82fa161c0bc817b0522011c15586311886067c1a7806d015e0bbc0768a5900220b740c640af80da05e414882ab069e05ec0be858d015a18c4023819f024a310c05781a30c7a1d6c106825903b202c20d1c74f0e7102be14880470c620d3c155819f072204fc0be858d024a13bc057806901a2334c1c1406d85220aac1a7817902f605f42c680ad0b0e011c3188c43033e068c00880ed00da0694267822280db0a4402382ab0c62310c0be8587069e067c0bc817b0b1a02b40d1801101da049405c81ab0e9e082c283806d08da12141c18093055106ae1488047055618c4621817d0b0e0d3c0cf817902f6163405681a3002203b409280b9044618f40ea90050706024c5068e648347011c043820f040e332431e81ab263d05f60bc817b0522011c15586311886067c1a781a302fa021c16e820f040e33242298a59263e222427c81ab896e08320bec0470c62310c0cf817d03021acc664417d8c62011c0cf812502fa225436f815f11120694111863d03aa33720d2c631033e011c177820b097201b466441a38c62011c0cf8c43034629643a782ef015e33240ce816a834718c4023819f024a0634171818f09f21d6c21d850904b2142c03481d908ca030a0c7c88912d21b820c6c25b08a61d6c44484f882f718c41a78291008e0aac0cf8125188605fc66482ef14b205ec0c785090a0605f43ad86970d6613e403e82dd1112481c0c6418f85220aac1a7858d0b0e004416e807d031b096c129875b15c613e4444824c82fb18c402388950a12140c0af85c90eb60064623417b8522011c318834f0556067c621817f19920bbc52c84b7097617b498f801100fa0b748c0825b03b213bc27c88890dbd05e614882ab04420e5c0098675047105d67b7838882c302741574155808e4c4c2368edd094214140aa80890abe1bf20aac6a90e3904ae21086a4823b0c1c1b082b481ef02340fc4081829a045c631810e80a31d6c10c403d807a1162006d173001900f60288081023200f206ec75505be209201ec03d029a014406e83b50376055c000810f00f603ec06586eb02d23014080823d01ea09441df8305060616cc2568480807b03740dd82610e7a047401e891b03c6043c0c480cd035e06fc0468b5d00fd00f63be8051010203740dd82610e7a04740958089007a021c0dc81551a4e35e40bc80f7194a10dc1b3812d1c96003a07bc0891af21cc40b0840d01ee0e8a0b0c43706ce04b4690817d0699055639e812b010e02246a882eb104a209c2c986d3067a0582095c9011aa23eb4008858b19e2209a08ec1bb1bc2098207bc17b069900f60dd82610efa3c540dd8261010205e406e80510efa1cf4693803d184205d407b8699067a17dc0d281ee807b349c14d81a3011235e401e848b00d2055421b8366807b0a6c69381a30112063c39e803d0b26256c571806902b204ac65281ef09d605ac08e403d8112063424b803d034b4bac1f48257063e0d1a0d1c73d120235449518fad0dfa4cdc261919a831f1cf411e89f502da3c5414d8ae300d20d940c6916d0b2a04ac10882eb002224042c5882682f305e4215805082f30374322808d04f505d639e841882c3349c99b92a281bb05d402888910102058406e81790dba162c5318fce82f3067c02840dd80a210ac0b08051112202043be826102f2037439e8a7114c6065c0d2845082f309840b08051112202043be81790202063c0d181a5105a26e43678202834b0b9c0ce41a38eaa40020c7c14d01961bac07d81a3031e224435b819d884e06720d1c8910b22162c3678a6308a20b9c0cec42f00d1063e3e48c0482f3098402888910efa164c3a9821f105a0b843fc877d085e068a0b0c17500a202047cd8160801b0034008416182ea01440bc858b24c61df402881790112063c07d816101ba032c00081a3033a03c413041a391223814173842700d106763a98c0502010376028858b11221df43f480dd10461cf4130418f829a0a1437580bb019505e60ba808100a205e406680ff2306109c931417980f60c1c0408a6302ea0144448839502f2067c1ba8ff31e1e0b9c00883e701d637ec0c2417991222e4c2c8866d1c1905d60ba80510102101c17083dc82eb01440a2c437086a00420a0c89102e902ee39e8a708103023404040a58b1610d436e40858b2634aa040c1bb021e098422c828d00fe020409f814d010a02ec41a86f10de61dcc39e83f701ea05a43be83a10732050443387110b6611b424080a50b81049e2fc8cb0817702140a6828d057d02160dd8261010a014422c808101ea04fc0a6877d0b3e03ec21981270176032c0a2877d0e221d540d14145886602ec065828d00fe04fc0a287550e1a062414a834f05220c8c0b3d1830b22119a0a2c4330e26067c4488c8900d20b9c9398825058626e205dc8910e7a349c1e98a71032e322405d83fd092d049e028808101ea167c07d8433010a1164448819d085e186c36d4111825a0d9a042c0850153033403f81bb0006043a042c3b500fe1df404284591e2a02a40d54085827e01fc0ab83ed051a0144354814d02d207940c481c7010a045c3c182d7055a)))) (q (q (q (ReplayFast.packedGroup 6 0x369c71080310e1e05fc03e84fa80a30a440398383017201441c440b980e60e0c00c80b506aa040c05c87be820713441488019016a0d5408182af00e60e0c00082ab069e40241a4819f0c4e05043dd87b90b2e063a0a0c627033e291c4a38281147e1d0c5a182e3053e384c49b844b0416123403e817f018e047a081c0730706006405a835505220aac7938075071202e67b78141147501ce00c80b506aa0a4400082ab069e16ac0398f27033245241c4875b01ca14ba039c019016a0d544a582910efa0abc05c8073106220cc19882ff06020cbc3ba8721229228fc1c489e905de28dc2ff85e0817302d400c835507ee3ed2039c291003202d41aa82af00021df4155834f030a45241c480470eb6040c41786eb147e0bbc98981dd146e00443fa85ff032601cc06c90df067612e40f98ccc80e70bbc51b875b1252377451d8073017205542df41038522402400c835522920e243ad8047069e20d42cf83910206374451f40e58c3e011c0728131024a0044014815d25d106163be82e90f5e291c434864901ef28ec43583a51f1d02d6000829105560d3c06680b50f5e1efc08780f70566029a07bc19905d21df44ec40b5816a061479380f6830b02d404e894682fb000c03d40b580020a44155834f176e1ee41ed817d016a22243378eb305ba0044498817f1252165a05ac7a5000205f41558bb70332178c1ed81170efa05c483d80b51902040205ac019019a0bd414882ab069e011c3ad805125d20e0c008813101f6167c19c821d016905f63d282ab176e06642f183db022e1df41a78321089504c607680e58c3e2d32057c1931a9603b414f8b5f030902b62a1859681030b8c14f8eb28003000437b801905220aac1a780ad0d5202bc08b80cd05ea0394080875b04320e0c04087a5176e0abc0cc813110ee05f407d828f01f2167c7a38537073a036406f86471e5637741f78fde82fb011c25d861f1bfe142472a8ddf0ab20d9a098c19907b6022c0448959089d02060878649013a0202072c09d015a000405785e3022e1df464040af815a05d405682ab02fa0004804801906aa02b414882ab176e3c9c52382af050228fc3a18f6f0712011c1d780e51c9e01a2056c00100320a44155834f015e0d548048a3b015a291c09881411e4e0abc0288281071228fc01c816199ce28da0a0c063286104c60988160826b011c3ad85870c6237fc72a8dee82630e0c00c80af06aa0d3c1558291147602b40008771128e10d4098806918e6161444a80e282630a4415583af01c745241c440ad8f7202b2057c00105220aac1a7811702e2067c0578f27055e038c33c80cb086a04c403485850a7a23842b641318116022409840e38556067c045808905220d3c071813185c60a7c225808d0829038e1488f27176e0004155819f01160d3c0348c730b0a14f42a380e3086a1b6430d874306ce483c6ef811b0e2a08fc49940e38c4e172a057c17105560004148834f00ca018c05780ad811602244ac80ac81630f6c09a40af813a1f0a000c77d05220aac1a782e90eaa1ebc3df879f000202bc0718170815f0a4415582e900320d3c1aa80e31475000615782910eaa0aac174801900020d5452382ab0332022c044834f10d221ac6568645074a0e0c0b1844b02621052000c0cd021e0664036841b1842032c00086eb10d21dd432280030a1a0d9c098807e80db03ec43583a506220ecc4c6807f10d203d4098864502c5006600c8389027e3dbc0dd8a61052201b40588a5d05560ba4516834f14aa3e3c0a080ae816304fc00c8389036206b4530813f0556067c00c838900da28b41a7800319ce20e48a48a49072217e4527817b05b602c452c8281031906b609f82ab033e00641c487fb00da2224673883922920e442fc8a4f0cd23b7c7fe86e1092a471a057c3c9015d06ae36c85970ab206b43bd417b968603441b240f18c362dda058c13f0bf2182c0bd837080db04fc15581ab033e01b400c829101e2222475982e305ba25a4058883881e304fc0789009070e29843c781ab0d5200641c48a2d129e452496584f5031b217c15740f1827e00641c4834f00da0aac14882e91f1e06c2036c019027e28b415583a500da29740c68a5507e6067c0788a61162a22440cf8a2d027e20e40588403015d03c64488b9307b60f2c5e880f10b2248244958da904ed01b600c8389027e06c400c8389027e0aac0368b9301e206f46738390837b0aac444813f033e00641c4861b240e3b7c0dcd149070501b61d2806d070d06c67b78a54835729540c6c01907123dbc09f417b949e1acc01c88ea8243215c15740b18bf20dc435986da80db371c53040198032048452c4019803204fc058806d14aa0a44155818d070e1d6c10c817a831b1c6c52a813f0dee18f45c98cf5149e07041674019855604fc00c819900da29540d5829105de02c40d1861f0522011c15583af0eb60394034850b0a8236b40bd4019827e01b416780b1024206c431e818d0522011c155834f0c3e2d340928019037200a666e80288373027c49c4019869e04fc14880470c3e04941558b4d016204840d8863d070e29640c681b90032215c2e48c170891006600c849c8373123c2418cdd263d06c60c68291008e0aac1a7875b01ca4ba40d5861f169a27448f141ab827e01b416741a585de0b3a0d1c1bb0c79063609f806d14aa) (ReplayFast.packedGroup 6 0x291a033c6b311d500c600a829100320d5401887550e863d4a018c00b002a00641aa8291000205b46c480c700623d4c14180d700670e248cc83488063002c0008291002a1f2415582e9104a2244014c02910710056005829100320d5411281bb107200cc0188a3b002a18341c482ef058a33f2018c0332012002c0dd829100320d5452388390bf20aac1a7819f162a00c41c4804712523dac1c38cfd0f1e0bbc3fe8cc90ade05aa018c01906aa002c0dd8a47162a00cc80488390bf21344673839100ce00c435940678556067c00086d90ade1ff43c7911d070e05ec63a902900ce031c13681aa806300641aa81bb148e2c54005801906aa06ec5238ce707221344155819f0066402441c85f90062019c0bd806b9b8e0e1a018c08b0b2e00c2019c00b03760a4400c8355148e20e42fc800105560d3c174802902f20884448819f1f1e0e2412f83c919ce21b41c886451b4e419436d83e70d6621ac14982c301ba039c29a877a80530a4415582e900320d541128a3b002a18341c48761047201d45dc876b17b604340db8087263e031c813400b852200641aa800105560d3c1c1800b148e45241c48cf51072334c51d85f90722067c4948dff0052057c032868a801700641aa83830a5e002c1c1801906aa2194148914907120bbc178400b80320d540198a3b10ca002c02bc2ab052200641aa8383069e45241c4852f033e18c46ff892905de00a4072813519f900ce02d8382801700641aa8eb1070600641aa800b00b628ea005c38302f2038a000c01905220aac1a7877d00160ba4035803306aa291c07b803305220aac0058001069e0ba402b817480a31bfc38386e905160092019c09d006600041c3877d1c5e0aba019c34f0522000400582ab05d2015c2368267006622440cf8f8f0c4e020412f8cd90bb201a2019c001069e0a4400582ab05d2015c133805108da02740194051851e03ec1a782ab052200040058019019a0bd4174805700a205c4080838708de11dc035810f02d21df403681870332199c6aa82af050a1e2441a84430b4e0254380406d855600041c3800b052201ac066834f05d2015c080810f02e2014400c82f5051e01cc07d846f08ee05a43be841710d6135c1e083c300da038406f84430852355429c849b055e3dd40da845e80e71df426986b9030e01b46aa8285069501ae1748bd1110e02c2028c00b08da00041a7829105560ba402b82670bf201447108d5480af011c3b08de7053a0972028c46d0002099c0e18033801600cc0878001050a03340398386806704ec76f403188661b62005c05710ae00c40058101022e0aac14880010066015c02881710efa178c6404051833e186c028807880af000403540518f5a0142019c2ab0062105c1488225003200041c380cd001603ec035810105ea045c0b4877d069e02d405c80ad07fe1a3c070833b176a040c3e885e3040a1eac02b88e9117a066404f88f7100a0b641638033050e1154380831b111212cc0e18f7c82070aac1488001070e00c408b800b0202089403580b50efa34b43fe8205013e23a205cc5730faa1ff205ac77d0fae32043ff8171058e0a944448b471d66015c0a640ad806200640008387019a03ec03582f502d21df423880ad106a16942d384a9038a1c02056c8570509027e15580310002002c08080cd022e05a41c3877d052215f42bc8171033e222404080510c4e0e0c13386ff050a1eac09e8f39039a10f2035c09d0f79002e148803100020aac1a7800b0c6201e442b806b044d01e60cf80790f79002e0188117019a00041c38019052202b405a82af050a17943be800b01ea18ac04f85cb08da38ba005c1690b3e168c2d080fb05de032c1538d0b0e0237240e2800b0a5102d600083870062215c05640af8dc620d2056c171021e134406681690efa40444358cad0d6237cc02a830f121a36da039c77d069500c6000801905560a441a78355006201cc67e82ef059e01ae1778047033e18c44948cc9245606040358cd9242604e2035c74f0db61b64035858d24261f1a039c031000200641aa829120120aac42b82af00e628ec0cf863100f3222404087c10a86063a039c4d100020e1c3be8c851b9215d46458cf508b500c600c8355006205d451d403180620a44155819f11120204635805192d222240c783fb0a8601a2018c38900320d547b78a3b0062189c0dc40318002402400c8355148e01440398cfd0f7a00641aa82ab05221df40008389148e3dbc51d8ce722921ff41c883830ade00e40188bd916460922039c77d1a350146155801906aa0a440008389148e3dbc51d8cfd0f92339c41c9149072217e41c18039015a00c601c877d10d219145ec8011041e47246728ede800302740288291003202d41aa80010efa0aac1a78f5120ae0ba43d787bf148e0664018807313b21d540bb821480e70d3c15582910032000405a835500a23d4482b87af148e00c43df813d01421ec415787dd0fb6105c039801102ca01e405c83890706182c148801906aa0aac17482211476062c32481fb015d02e60508e3b0f7e1ebc3aa82e90f9205fc05c8f8f03161ccc6b891df009608fc0a440b9948e1df44b24073816a0a4400c835500a2415c3e48fc480631efc0cc87af148e02843aa877d01a201cc30a886b03e20e942e8803102c64cdc096811480e71efc0688199023e)) (q (ReplayFast.packedGroup 6 0x434087802b05a603e6019811d005a000c8ba402b80460004086883d01f200ac704410f837600041f0410d8376291c51d90fb148500060dd802300021b5c0dd8001156a2aac51a802315622cac38d80b590760d841aa8003232100060118001016a06ec1354103801220ea05ac00110760d3c0198e5f05e6043a000c1bb020602d4223883b021a0002081c83b0376008c08180b50066047402882728243027407341038376040c05a883b00020474087c909250d040e05a883b01b300cc1ef811c816b17140dd8023148e20ec01988390bfe28dc84f80510aa228ba040c0b501e9008e040802301ea06ec08780b582e2192404e85e68103008c83081bb010228d455a8dbb0143000c5334081804620ec16980331f72047441c81cf01f1017677d8ad4805718241778e8d143d009e448819f1e1e0cda011c02701b2028401180c901961b8c07a802b0b5e20d2015c1bb0142036404e802a804f0364222402381b2032405080cb0dc603d406680270202099c01180330626167c08c80fa804706ec06586e3021e05a404085a30b42008c5ac81c5093601740e6812d0ca2110a02ec6530b85008e0dd810f010216846b4879b0f323bcc01140278142036406580f5019a03240818033004e02bc2cf80b501f5009e06581bb06120bec17c86e301ea043c3818121004e1e6c02e4121837610c4087410381b2028407a80cb0192040c090412d8b46009c2e141218376033408781210376043c371847b019a10c40b480af0b4616842218ef3093504863cd83c1039a4052081c1bb0192032c371810f019a20cc7798835202210c417d8027061a16fa06cc0d9020628d441c9385024220ea086c11d021303bc23e83368207036441d810914690366081810d088e20ec0048033023a224406c412180660b9408e41158376452455140818dc60202086c10310760426004811d072e004c11c867503e9040e2e2852f016a03de019883a816b185c07b40a1814203d406680b5023200cc09f82f50c36040c09081888207027406480cd03960a1418c40f781de03ca05ac0a101ea033407d859f016a04fc04e82850bc902d605080f501f602d42fe8101013a06ec05080cd019204340c4810f007a03dc4de807f022a042443540b5813a02d207bc1bb069e043c07b8189035e020c08a8645195e01fa05ac0a1050a00f407a80fb0b3e0334064810304ce02d2081c0fb0b3e040c2f2813e820703ec2cf85930e8e040a08ac89101060dd41a9840107ae0f12081c1bb021e02d4594846d02ae0fc425e83528143028451a81151075028604e8103025a17e430580a117723a340908a16814306ec2ff85f9270a23f41c68abb0f0a3a3450d804704120284594838e825b040c08a883c82431d244bc851101e50456004803301c60472086c37901ed040e41c85ff0c1628dc5dc8a3281ef0f7c17940e391220ba41b980e306a1039601a8e08816717e41318b1d01de0dd40598f0081c7065c2048452801b298c0064049846a012404d40e194c617aa028c0ef18be014423e81a681bf29bc5338c6114c90376558860b153d03660cf8f1f066d035e1b692b28173035c1ac80b881af293c3048a54818f031419340b994fa182454140b5906a41cc38240b1869e375472f40878b1a124404340ad835e0b940c4409f85ca397a04ac4330bdd021e205854a810320d48398b5880f30de416540759076339c8be400986be0022038c13700e2071c0ab4073833e189c12f406d81062d8c7f9406b99ce2992033c14d020203246e980f480af109c0ce918305ce1e8c0a1845480a3064c098403383760002014c61b00cd0066434809d007900060008015819a05f4087400b92021cca000c01906aa3ed4148801906aa0004014838905de28dc0058d391475002e148800100520e243a78015001606ec02b40298372002e019800b074a0d3c155829105d23e3c014403380320d540198a3b0c4e0aac0cf9009001606ec52383b7052200041d28225069e01ac177803900ce20e416e820f08960b0c7e291c9070e38643c7864520ca11b424c852700a101ae00c8355006628ec31382ab033e0bf414883f700020d3c51b8ce70712011c4948cc901b2060419d81f3068500ce1488001044a1aa47b7838905de0caa000c01906aa00540008031837633f2000c29100320d541558001006201a4035807501a200ca035c01906aa01ac148801500e501ae0358120806300641aa8015201228fc0368031055d01b642b829100320d5400a806d00e70e0c67a914914760e243ad805680db00641aa8291107217e40008107092a0e248328f6f225a28ea000c29100320d5400a800b074a0004155834f05c60ebc0f18389054201ac1578eb504de45241c181bb1eee031c7b7806d033e28ea036c45508960aec20a817f2162044a035c01906aa00548048a3f00630a047584015852200641aa800b074a0d3c15582e91f1e28ec67a80290705002e00c835500160054018806b00523d4a035c01906aa00c451d8291034a05d2018c29100320d541558001002a1f2403690b720123d4442b8a47006201aa036c01906aa0a44036876107123dbc51d8ce700160e4430a8015052200641aa806d0e92415c3b082ab05d200c43e48001069e067c7c7825f1b4e01a4149877b0a6a108476f406d80620e1c00a801906aa40247a888571b8e) (ReplayFast.packedGroup 6 0xe14023801323ee082425c80a3018a1a9a051c901231e0042050c1530001027e0ce84370221026632285e6811f2f04000408998720002043c00106de2fc440a80d303be05dc85680858ba212349f4407780020e040b540758002460c87f40738002067c1c0861b024501ae539800080c700041b58e4d08d6125421f8d4080af0004085810920010146000836b00c60f548bb826505d9013e1918000809b00048c18e3108d500ee00083810c2a284a01cc001006a0ac2019c001086622440cf83810c36015c36d40318efa039c3f28828805b042c000402b9f9a33d434140278002034c8f481f1087e0eaa010c00100922fc200ac12121a5002618380018152002400a8001005620ec0198e5f00f2242401d4009815200b401380011076008400482d5146d00b60138015000200ac018883b0042397c51b805100e900ae0008102804f02a400082d31075007626193e8801b109c3d38086800702741ab4001815200740018eb110760d3c01980d9023a00040264003907600340018a3705aa0d0400e8027069e00cc21080e1086a161c44a4003907600cc0068027003a036408e802d033e00e4001809d19ce0054127864c800700741968003005500ee0b08a3280731d0c00a802d04224a1408290cf1b8245b41de8465129200440bc81310c31003600a8027003a20ec1a780330002047484f803b02ea28ba000c01d004e0eec000803900190116526860b149d00ee1dd84f6804f0b3c0138045107600cc08e8cf8804f007441d8909006500760278eb1007602340278fbb00e601ac0d0801d01ee08cc0134073809e01ac0d0812d016a3ac417b80151f4e02bc05a812d1072175c5f4406b803a042407b404f809e007441d8033147e0474084806b010a20e2035c04f003a28fc0008ae1013a16ac4b986a909ea2baa027c06b0112013a035c08d10760474027801d002a0a04039808f00ee20e42ff80a100060144035408f8006426a039c073006502261408e50810b08cc1bb407382320072027c04f107101463118106809f0054521803b002a007441d8033009e023400a8a430006408a027c23301ba2a7c19a8605158100ee08e883a803b007472e801d008a20ec08e804f145d007607b801d0075013e84f82ce8077008c0878051006f04dc0b640239ede3f3200ec2cf002a014404e801d15ae2b641408ada803b005441c860d06fa2a6c1408a9e802b05f401980150e3600740bd8023019a055c12081af0fc624040c4808f007a3704206802fa1a601fa011c17d003a00cc0588014803b05f40198015013e038c448834f0112067c0008f0f0046189c0398e27024a013c0688901002201a42c582e70d6e1b8466c8f8e802b00bc0668469002a055c04e803d1651005600e802f01f600540658101095602744f2814c802b027c01b802f019a11a40418645007601fc1d98015007a21c201dc085013d00de04f8891005e0334234817d006600040c080a6805f026400e8a37013e05f401980371cbe00bc09a8340805f05f401b8e5f0132007451b809f0066000403a8627005e1d84051866b007500de04c801d146e027c01b82d5047a0d0201bc099147a00040be809f1d62007451b803319ce28cc04180370c8a07aa01bc891006d026604f817d023a002444882e902fa00cc0fa8099033e298c060858b0eaa0004313814b0dc2336496a409f81520074167404d8342009e673810e803b05f4019801d009a0334056817d00660d3c013404d803a05f4019834f004e008604f8032803b0084066817d006605c4234801d003303d43248018803b3a44680856706ba00740d7804d03110076077909f003a01fa010c18b02fa0b4c019834f01de427c061812f00424352097c17d00660b4c84f80ef0186062c1a7811d00430b04174875501de0d742fb8ecf14c615a4260855b104e1efc0978020831700040be82d3006603bc748909f06ba030e169803308fa007408e8a2e8143028451a408981c622440cf83751e1e030c044835281871cf448080110e6a4a8c2c582170986208c9f487bf0186051a09ac7530b2618c40178013008e0de42b4843b222201a40cd8134805f164c017408591220e5c0cf8083086a10dc0ce83930021005644887530b261e7c00a8085032e10dc173819d0db900563cf801481430284341418783e210fc034403b8b261d84023803b0146395491e41858efa21aa0c0c401033e01cc1ba82a281530234054417d9076027401e808d107609d4234417b83760b42002c1bb000905e60dd8b16802f06ec00b4177837644fa0bac1bb0aa105b60dd82bc82d706ec1fc41658376336a0b1c1bb0b61057e0dd90e682bb06ec4a3415583761b5a0a4c1bb2015050e0dd83ea828306ec1f0413d837608ba09dc1bb044d04e60dd92ea826306ec90641138376044a096c1bb15e1043e0dd8aa2821b06ec1f240f983761f1205ac1bb15d101b63cd886b05161c0200ac8910fca208c412858b002900de1cb808300da44b453187a305ce4b5a011c6230e8e164c0418023225a0a7c14c882b1202065c01b402b94d200b4528402391221d1c04185931f2244b200ac2e1002100060dd80150376008c01586d7004600ac000805d83763842015c1bb00461c6c0158a3515562ad45588b2b016900ae0dd8023000200ac5749233147a319454280f900b900ae0dd80230002))) (q (q (ReplayFast.packedGroup 6 0x5e0008013002e0f8c043800f0085005e00080130016055400b83c719a6058a00bc013001601740aa40138002003c00f8153059d0046000809d0e82057c77580110052298c1ec917303a500460fb8000801f0004008800f1076004c01a80172292285c1ad8a4c802f4bfc50c40138026004401580570285004e009804d00ca003c41d834f002e03846ca801d033e00860108026805316143a084bd09220fc2013c427086a10441b34021a56a34840a3401d802e00441678f4320c1005e41c801d002e004402b85630502027447e401d802e004402b800b2681005e0008013001e002c41d834f0226014423582cf0002026c030804900be06cc1918491074a061438b40138002004400e8035088e0004005800f003a00d405e8e2710760d3c00b8013033e186c07882370002186c0398095033a131c0ed8bc90051007600980570022050c41c801710760d3c070801300ae00449c285870bf2022c0cf814501321b6200bc001002600440058155002e058c1648026802f334c0aa4013859e00448308001045a00d2008c83b069e003c0088e27002600040cf90e080270074167401182a20002007c001004200fc2238001007e008401c8001007e0084009800f0c3600443a1804a802320e4000800b001e186c009883b069e10cc04a80f3013a049c26284c7260e004498f83a503ae460407e92268027008401b8013002e00e608a8682802f008401b8013088e20ec0078017004200dc009834f008e002c41c803901ba0a041bd40478002186c0f2819f00ea1e9c38b853f0a8a122c36c80c70d6609c40554037800200840058155007e009e8a48164804302840074017801e000401f805702a6111a007c2cf001e009c830400f800200d40078909059d004e000875b04d1003e000800f0026440401b40138002002c01f81491ede0592007c2cf000200fc010400b800220ec1a78013002e002c58992b31076002c00b8013001e2c4c06a80a1015e00043a4824701463554023400f800220ec00b800b00de01c2005c0010016005c01a80df001d0106000889105d21d240fa8329230616446f590131202060c931400f859e002e000801710760d3c00580351c4e003c0298891033e186c02040538002005c00e803781ca20e200ec00110760d3c0b5400f80a60d6c04b400b8026005c41d834f019e1d2400780ed0a22002a007c83b069e003c000820b1311003e00082e9007e1d2400e883b069e003c48080111ae2363c437820f018a13ec19281e1085a09e4831400f801e131421c85f6801f0004062800f016d00763a48c20802f0004009883b069e00dc6ea80b9002e1cf40538bb1010a389c00e85eb042a07a40ca8191028e1efc03480c50916349a00ec0010e7a2ec43f48413254600741a3408580021cf45d885930c620e7c1d8819501d6031408f4017907600dc1a780131baa02e405d8085015e00041a787470b2618c4099839f101e17ac0ca80eb0306047c36c80c50c8a12e4781801710d102e61678001006e004c41d834f00fb3b3c11a84131b3a03bc5d6807c806f20ec1a780d1006d026604e8098806f0b3c00983b90043033441c40139076008401b80130172038c41d80939072024c1ac838e81c700040a98b128173000441d807180e220e2009c83b00de2c4c05088391626004c022cfef06b20112009c00100261d84074406f80de02e206ac5df06b2025a05cc83b017220e2037c83b003e2c4a01bc021107600dc03781190176030e41c91610bfe0e3c1b18a1881770004069881517e20a6c8cc4087878e111a037c0010176021c01b806f088d02ee1728036810f00040a98036810b177c1b18052806f008401b80b3059d006e043801a80b3021408d401b800220ec40a8bf102ee04e4069834f1362006c02c40b38002018411a82130036104c6ce895c806f008401b8043808620e2057c09d015d00de01082cf003f007c00040238fca35544144021816620ec1a78021021e008c061816c8043000401a80d10282000401f8035004200da059c001017602cc06a803501bf0c7422340d980020b841738145033a0294933926281ab02cc41d834f01a3000407f8891033e3c3c0a286dd084e06748c182e7025102ee00080b3112220ec1a780d1017600d430d819f1c4e010609180ed00820b8422a83a523062c5448940cf8002186c0cf81f50652033c0c184152306164459e891281a302cc41d834f0866033e0008167065102ee02b80b280d70004069832703ce061c00080bb064a0f5403540b3859e20e4000883b0166033c01a8244819f000401380e4816703340008173016503360008e0901de18e474885671875030e000860b063a1a0a025c97903ca012a039c19f0866186c03986d920760d9a060c0010e8609a205dc0010ba217343868b52813f1cf438893830e7a1c440538891017610dc0cb809f191201a205ac0010e7a09a2058c00113ea460c39e80a700d2035489b40af81ce21ac6c980af075a29ec5428dd314f902be53786e501bd02960008891070204a40cf82e105ce0294227801102fe10dc08d9263019e3412056c001013a039c43583a50d9501ce00083810c36067c6a1807280fb0004109809b042e01f40629318815300043a08b2f1d961c4a053c91b0001011e00085930c620f8c1c28047230a142c2a380f8814700042c987470c62) (ReplayFast.packedGroup 5 0x5c4488015000e002c020803b1c4e036401c801d006a16442139263086e00c401180668077002c2c9839701062cf40a24017801200140408015800a002400b8157002a00f400dc08d005d0056003815b0029005e00380b1002b02340028009002e055c00a807e802f02b40044007811a001403f8007001f003c0ab4007800a005c07d800701ea167c065809d029a00f4022817100360a347534007800a001c021818900fe032c031813f051a0fdc0fe8333069e01aa00bc08d000a005c002803b000e010c0c480cb013a053401e804502e2046415b4045800a002465680f4807700ec00340338012011c32886530879001e0468006804b434c0044007800a001c00bc15700fe003e04e8005001200f48694007811a001400b80f5000e032c06486e3004a04fc146800f0312094400280cb006635640a6400f800a0094146801701ea032c06486e304a2003c01280cf000d0096003801b803e034200bc045000f02340028009008e05c406580c90dc601fc01b813f051a001c07a801709a200940c481fd09ba20d467687250b42006c3ef84b0802f0014004804701ea1924064810104ce35a430386b11986016c3cd85a3076e110c46680170b85006e002800901921ac40028009008e032475e8f730851001e0028037027e01fc06480cb000e06240fe807701f60a2487785db1789001e0048047000a00dc146813f00fe05c420b80c90196089400380fb23260a242d386b11ee63cbc214845709022414100801b1401001e0028009008e08942d580cb01921b8c2ea809d007a001c4344037800a0024064801f013a00dc0a64047800a05a2004c00508d1001e435814f0e0201b4299800908ba001c0d488348003035c0004045863a0002021c243000100fe0b78000807304a40004025807e0002004c009004900de8768000806b460c000402b899a0002014cbb10001009e5c18000803f0dac000401d87aa000200dc00906d1005e00480be8027079c000400f86fe0002005c38100010016046883b069e003c0028b130016004c061807d0001004e41d800f000a002c061883b001e00140598b128017000441d800f000a2c4c1a780d317e2205414d8177021a05640058089232e389c02c400b800220ec00780051626034c005834f1362005c05e8012802f000441d800f000a2c4c40a8bf1053604340ac817701a60d3c3158d170ba613fc009c80f00350016009883b001e005c0498013000a20ec007801705de011441c4005800220ec0078017001600141ac81a322020f8c93b91491499005e000800f0016005c4848079042246b45ee84130fe61cec99b844700022fc440a817723a9)) (q (ReplayFast.packedGroup 4 0x1fc0098007013a000c0028015002e00642f18011020232040b8800d003e00040268d9501c2067c032802080230034003809d000a007c3a08029002204f200cc007013a00340028015000600040c485e300c633140ab401780060024002807f006e004e8698156801f0274002814c801b001403d8005001e001400a80cb0fa202740a686eb002e062423a8005013a003408080cb0032004c07d4019800a002400a800d0196040404e814d1b3604640b84017800e001400a8009008e032c0068101013a05341ab82a70dd61f4409d802700fe32142bc80910eea143c6f684610b59004e00280151c2e0532006c08d000a001c00480150276005c095809d029a032c37580f5001a03ec2cf87d11fb201fa001c00700120014001400d8012005400684330fa221a432287fd0ade2252006c00700120014016813f0efa0d5c42f800d011e00d40c481fd00320d3c02780130055005e0028171002e02740038009000a0d5c0224019800a04fc03f828d1619005e0028007011204ea00ac007000a045a003c08d000a0024003803d002a00bc0ab4007800e056c00b4015802a00640038017016a1cf4053819d0046389c04f87bf003a0292011c03b003300140b880050012005400c401b8036055a00bc005002e055c04e803d004a01ea00bc009000a) (ReplayFast.packedGroup 3 0x12000c002801b011a001c04e800500120054001800f008e0044000813f0bc601fc146886908c237b41db801301ea00cc795865109e6110c48a80170312002c08087fd059a46942b9850f08e21dd4379849b01b643bc11588fe801700240078015013a001c00680111bda0e943a0800b0152013c014815d0e1e00fc55e9204802f03040064013800e0274004800d000a003c02380150006178c6f683b708c221a400885ab05060404643852d0ff90046002807b013a00240238003002a00140078007050a03242f18fd910d23724231852b260e3dcc1db80551232143c2a787fc800302340018009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473542 : (runProg 6 (evenMask 217) (s2473542,get4 s2473542 0) p2473542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h45 h52 h58 h59 h63 h64 h76 h122 h125 h191
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473542 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2883 u64 64) u184 184),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z4006,Z913,Z913⟩,Z1561,Z2228⟩,⟨⟨(R u71 Z308 71),Z3302,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),(R Z4093 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1718,Z2382⟩,⟨⟨(R u76 Z557 76),Z3583,(R u76 Z557 76),(R u76 Z557 76)⟩,(R u57 Z1232 57),Z1846,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u76 Z1413 76),Z2034,Z2755⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2904,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z4041,Z949,Z949⟩,(R (R Z1611 u64 64) u160 160),(R u76 Z2259 76)⟩,⟨⟨Z368,Z3320,Z368,Z368⟩,⟨Z1105,Z4110,Z1105,Z1105⟩,Z1746,(R Z2431 u127 127)⟩,⟨⟨(R u76 Z577 76),Z3706,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1312,(R Z1900 u69 69),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z789,Z3954,Z789,Z789⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2072 57),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z4058,Z981,Z981⟩,Z1627,(R u125 Z2322 125)⟩,⟨⟨(R Z443 u12 12),Z3384,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u71 Z1155 71),Z4128,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,Z2466⟩,⟨⟨(R u6 Z641 6),Z3900,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1356,(R u70 Z1946 70),Z2676⟩,⟨⟨Z847,Z3970,Z847,Z847⟩,Z1499,(R (R Z2142 u58 58) u170 170),Z2802⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 (R u121 Z3150 121) 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1006,Z4075,Z1006,Z1006⟩,(R u1 Z1656 1),Z2360⟩,⟨⟨Z493,Z3472,Z493,Z493⟩,⟨Z1198,Z4147,Z1198,Z1198⟩,(R (R Z1824 u52 52) u164 164),Z2487⟩,⟨⟨(R u70 Z679 70),Z3918,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,(R u71 Z1997 71),Z2692⟩,⟨⟨Z882,Z3990,Z882,Z882⟩,Z1529,(R (R Z2194 u59 59) u171 171),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4010,Z926,Z926⟩,Z1566,Z2235⟩,⟨⟨(R u71 Z312 71),Z3306,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4097,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,(R u63 Z2390 63)⟩,⟨⟨(R u76 Z563 76),Z3632,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1271,Z1850,Z2579⟩,⟨⟨Z749,Z3940,Z749,Z749⟩,(R u76 Z1417 76),Z2043,Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2909,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z953,Z4045,Z953,Z953⟩,Z1615,Z2263⟩,⟨⟨(R u1 Z377 1),Z3325,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4115,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,Z2435⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3756,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1912 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z800 1),Z3958,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1483,(R Z2086 u45 45),Z2786⟩⟩,⟨⟨⟨Z190,Z3098,Z190,Z190⟩,⟨Z987,Z4063,Z987,Z987⟩,Z1633,Z2341⟩,⟨⟨Z453,Z3412,Z453,Z453⟩,⟨Z1167,(R Z4133 u45 45),Z1167,Z1167⟩,Z1794,Z2471⟩,⟨⟨(R u6 Z648 6),Z3906,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1951 70),Z2680⟩,⟨⟨Z858,Z3974,Z858,Z858⟩,Z1510,Z2161,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4080,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2367⟩,⟨⟨(R u76 Z504 76),Z3500,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1207,Z4151,Z1207,Z1207⟩,Z1828,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z691 7),(R Z3922 u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1401 u12 12),(R u71 Z2003 71),Z2696⟩,⟨⟨Z892,Z3994,Z892,Z892⟩,Z1533,Z2203,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2895,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4033,Z933,Z933⟩,(R Z1583 u127 127),Z2251⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3310,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4102,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2409⟩,⟨⟨(R u76 Z567 76),Z3645,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1281,Z1879,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u76 Z766 76),Z3946,(R u76 Z766 76),(R u76 Z766 76)⟩,(R u76 Z1421 76),Z2051,Z2765⟩⟩,⟨⟨⟨Z88,(R u57 Z2927 57),Z88,Z88⟩,⟨Z965,Z4050,Z965,Z965⟩,Z1619,(R u76 Z2267 76)⟩,⟨⟨(R u65 Z396 65),Z3353,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4119,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,Z2450⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,Z1325,(R u6 Z1921 6),Z2639⟩,⟨⟨(R u1 Z808 1),(R Z3962 u45 45),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,Z2122,Z2791⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3102 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z996,Z4067,Z996,Z996⟩,Z1637,Z2346⟩,⟨⟨(R u76 Z460 76),Z3424,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1174,(R Z4137 u45 45),Z1174,Z1174⟩,Z1799,Z2477⟩,⟨⟨(R u70 Z661 70),Z3910,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1376,(R u7 Z1965 7),Z2684⟩,⟨⟨Z868,Z3982,Z868,Z868⟩,Z1514,(R (R Z2168 u105 105) u122 122),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,Z4084,Z1043,Z1043⟩,Z1698,Z2372⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,⟨Z1214,Z4156,Z1214,Z1214⟩,Z1832,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z704 7),Z3926,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1405,Z2016,Z2700⟩,⟨⟨Z897,(R Z3998 u45 45),Z897,Z897⟩,(R u63 Z1538 63),(R (R Z2219 u105 105) u123 123),(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2900,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z4037,Z942,Z942⟩,Z1598,Z2255⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3314 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4106,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1742,Z2415⟩,⟨⟨(R u76 Z572 76),Z3670,(R u76 Z572 76),(R u76 Z572 76)⟩,(R (R Z1293 u58 58) u154 154),Z1886,(R Z2593 u122 122)⟩,⟨⟨(R u76 Z777 76),Z3950,(R u76 Z777 76),(R u76 Z777 76)⟩,(R (R Z1450 u61 61) u157 157),Z2061,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4054 u45 45),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1623,(R u125 Z2305 125)⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4124,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3895,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,Z2130,Z2796⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 (R u121 Z3137 121) 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z4071,Z1001,Z1001⟩,(R u1 Z1644 1),Z2356⟩,⟨⟨Z474,Z3445,Z474,Z474⟩,⟨Z1184,Z4142,Z1184,Z1184⟩,Z1804,Z2483⟩,⟨⟨(R u70 Z673 70),Z3914,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1382,(R u71 Z1988 71),Z2688⟩,⟨⟨Z875,Z3986,Z875,Z875⟩,Z1522,Z2179,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3199,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1055 u69 69),Z4088,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1707,Z2378⟩,⟨⟨Z526,Z3546,Z526,Z526⟩,⟨(R u57 Z1225 57),Z4162,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1837,Z2547⟩,⟨⟨(R u71 Z721 71),Z3930,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u76 Z1409 76),Z2023,(R u125 Z2728 125)⟩,⟨⟨Z903,Z4002,Z903,Z903⟩,(R u63 Z1549 63),Z2223,(R Z2858 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z4007,Z916,Z916⟩,Z1562,Z2229⟩,⟨⟨(R u71 Z309 71),Z3303,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z4094,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,Z2387⟩,⟨⟨(R u76 Z559 76),Z3585,(R u76 Z559 76),(R u76 Z559 76)⟩,(R u57 Z1234 57),Z1847,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z732 71),Z3935,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1414,Z2038,Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2906,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z4042,Z950,Z950⟩,(R (R Z1612 u64 64) u160 160),Z2260⟩,⟨⟨(R u1 Z370 1),Z3321,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4111,Z1110,Z1110⟩,Z1748,(R Z2432 u127 127)⟩,⟨⟨(R u76 Z578 76),Z3743,(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R Z1317 u89 89) u122 122),(R Z1901 u69 69),(R (R Z2617 u52 52) u179 179)⟩,⟨⟨Z792,Z3955,Z792,Z792⟩,(R Z1475 u89 89),(R u57 Z2074 57),Z2783⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3095,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z982,Z4059,Z982,Z982⟩,Z1628,(R Z2324 u105 105)⟩,⟨⟨(R u76 Z448 76),Z3385,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u71 Z1156 71),Z4129,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,Z2467⟩,⟨⟨(R u6 Z642 6),Z3901,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1365,(R u70 Z1947 70),Z2677⟩,⟨⟨Z849,Z3971,Z849,Z849⟩,Z1500,(R (R Z2143 u58 58) u170 170),Z2803⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u125 Z3155 125) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1017,Z4077,Z1017,Z1017⟩,(R u1 Z1658 1),Z2361⟩,⟨⟨(R Z495 u12 12),Z3491,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1200,Z4148,Z1200,Z1200⟩,(R (R Z1825 u52 52) u164 164),(R u57 Z2490 57)⟩,⟨⟨Z682,Z3919,Z682,Z682⟩,Z1393,(R u71 Z1999 71),Z2693⟩,⟨⟨Z884,Z3991,Z884,Z884⟩,Z1530,(R (R Z2195 u59 59) u171 171),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4011,Z928,Z928⟩,Z1571,Z2237⟩,⟨⟨(R u71 Z313 71),Z3307,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4098,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,(R u63 Z2392 63)⟩,⟨⟨(R u76 Z564 76),Z3635,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1275,Z1851,Z2580⟩,⟨⟨Z755,Z3941,Z755,Z755⟩,(R u76 Z1418 76),Z2045,Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2910,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z4046,Z956,Z956⟩,Z1616,(R u76 Z2264 76)⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4116,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,Z2437⟩,⟨⟨Z607,Z3765,Z607,Z607⟩,(R Z1321 u122 122),(R u6 Z1914 6),Z2626⟩,⟨⟨(R u1 Z802 1),Z3959,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1484,Z2117,Z2787⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3099 u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z4064,Z988,Z988⟩,Z1634,Z2342⟩,⟨⟨Z454,Z3413,Z454,Z454⟩,⟨Z1168,(R Z4134 u45 45),Z1168,Z1168⟩,Z1795,Z2473⟩,⟨⟨(R u6 Z650 6),Z3907,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1373 u123 123),Z1952,Z2681⟩,⟨⟨Z860,Z3975,Z860,Z860⟩,Z1511,(R (R Z2164 u105 105) u122 122),Z2807⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1031,(R Z4081 u45 45),Z1031,Z1031⟩,(R (R Z1687 u105 105) u113 113),Z2368⟩,⟨⟨(R u76 Z506 76),Z3501,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1210,Z4153,Z1210,Z1210⟩,Z1829,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z697 7),Z3923,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1402,(R u71 Z2004 71),Z2697⟩,⟨⟨Z894,Z3995,Z894,Z894⟩,Z1534,Z2205,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2896,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z4034,Z935,Z935⟩,(R Z1584 u127 127),Z2252⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3311 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4103,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,Z2410⟩,⟨⟨(R u76 Z568 76),Z3651,(R u76 Z568 76),(R u76 Z568 76)⟩,Z1283,Z1880,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z771 76),Z3947,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1423,Z2054,Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z972 u148 148),Z4051,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1620,(R u76 Z2268 76)⟩,⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3963,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,Z2124,Z2792⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3103 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,(R Z4068 u45 45),Z998,Z998⟩,Z1638,Z2348⟩,⟨⟨(R u76 Z463 76),Z3427,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1176,(R Z4138 u45 45),Z1176,Z1176⟩,Z1800,Z2478⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1377,(R u7 Z1967 7),Z2685⟩,⟨⟨Z870,Z3983,Z870,Z870⟩,Z1518,(R Z2169 u122 122),Z2812⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 Z3187 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1701,Z2374⟩,⟨⟨Z513,Z3522,Z513,Z513⟩,⟨Z1215,Z4158,Z1215,Z1215⟩,Z1833,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1406,Z2017,Z2707⟩,⟨⟨Z898,Z3999,Z898,Z898⟩,Z1540,(R (R Z2220 u105 105) u123 123),(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2901,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z4038,Z945,Z945⟩,Z1604,(R u76 Z2256 76)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3317,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4107,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1743,Z2419⟩,⟨⟨(R u76 Z574 76),Z3690,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1294 u58 58) u154 154),Z1889,Z2594⟩,⟨⟨(R u76 Z778 76),Z3951,(R u76 Z778 76),(R u76 Z778 76)⟩,(R (R Z1451 u61 61) u157 157),Z2062,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,Z4055,Z978,Z978⟩,Z1624,(R u125 Z2310 125)⟩,⟨⟨Z431,Z3378,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4125,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3896,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1938 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z830 65),Z3967,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,(R (R Z2138 u58 58) u170 170),Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 (R u121 Z3138 121) 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z4072,Z1002,Z1002⟩,(R u1 Z1647 1),Z2357⟩,⟨⟨Z486,Z3446,Z486,Z486⟩,⟨Z1191,Z4143,Z1191,Z1191⟩,(R (R Z1820 u52 52) u164 164),Z2484⟩,⟨⟨(R u70 Z674 70),Z3915,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1384,(R u71 Z1991 71),Z2689⟩,⟨⟨Z876,Z3987,Z876,Z876⟩,Z1523,Z2185,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3210 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4090,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2379⟩,⟨⟨(R u76 Z554 76),Z3547,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u57 Z1226 57),Z4163,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1839,Z2548⟩,⟨⟨(R u71 Z723 71),Z3931,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1410,Z2025,(R Z2749 u113 113)⟩,⟨⟨Z905,Z4003,Z905,Z905⟩,(R u63 Z1550 63),Z2224,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z4008,Z921,Z921⟩,Z1563,Z2231⟩,⟨⟨(R u71 Z310 71),Z3304,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z4095,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,(R u63 Z2388 63)⟩,⟨⟨(R u76 Z560 76),Z3586,(R u76 Z560 76),(R u76 Z560 76)⟩,(R u57 Z1235 57),Z1848,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z735,Z3936,Z735,Z735⟩,(R u76 Z1415 76),Z2039,Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2907,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z4043,Z951,Z951⟩,(R (R Z1613 u64 64) u160 160),Z2261⟩,⟨⟨(R u1 Z373 1),Z3323,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4113,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1749,(R Z2433 u127 127)⟩,⟨⟨(R u76 Z579 76),Z3746,(R u76 Z579 76),(R u76 Z579 76)⟩,(R (R Z1318 u89 89) u122 122),(R Z1902 u69 69),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3956,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R u57 Z2078 57),Z2784⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3096,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z984,Z4060,Z984,Z984⟩,Z1629,Z2329⟩,⟨⟨(R u76 Z450 76),Z3386,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1158,Z4130,Z1158,Z1158⟩,Z1786,Z2468⟩,⟨⟨(R u6 Z644 6),Z3902,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1949 70),Z2678⟩,⟨⟨Z854,Z3972,Z854,Z854⟩,Z1508,Z2154,Z2804⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4078,Z1022,Z1022⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨(R u76 Z501 76),Z3495,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1202,Z4149,Z1202,Z1202⟩,Z1826,(R u57 Z2493 57)⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,(R Z1398 u12 12),(R u71 Z2000 71),Z2694⟩,⟨⟨Z886,Z3992,Z886,Z886⟩,Z1531,(R (R Z2196 u59 59) u171 171),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4012,Z929,Z929⟩,Z1572,Z2240⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3308,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4099,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,(R u63 Z2399 63)⟩,⟨⟨(R u76 Z565 76),Z3641,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1277,Z1852,Z2583⟩,⟨⟨(R Z760 u12 12),Z3942,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1419,Z2048,Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2911,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z4048,Z957,Z957⟩,Z1617,(R u76 Z2265 76)⟩,⟨⟨(R u1 Z386 1),Z3328,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,Z2446⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,Z1322,(R u6 Z1918 6),Z2627⟩,⟨⟨(R u1 Z804 1),Z3960,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,Z2118,Z2788⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3100 u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z4065,Z990,Z990⟩,Z1635,Z2343⟩,⟨⟨Z457,Z3415,Z457,Z457⟩,⟨Z1170,(R Z4135 u45 45),Z1170,Z1170⟩,Z1796,Z2474⟩,⟨⟨(R u6 Z651 6),Z3908,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1374 u89 89) u123 123),Z1958,Z2682⟩,⟨⟨Z863,Z3976,Z863,Z863⟩,Z1512,(R (R Z2166 u105 105) u122 122),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z4082,Z1037,Z1037⟩,Z1693,Z2369⟩,⟨⟨(R u76 Z507 76),Z3517,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1212,Z4154,Z1212,Z1212⟩,Z1830,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z700 7),Z3924,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,Z2005,Z2698⟩,⟨⟨Z895,Z3996,Z895,Z895⟩,Z1535,Z2214,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2897,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4035,Z937,Z937⟩,(R Z1586 u127 127),(R u76 Z2253 76)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3312 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4104 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,Z2412⟩,⟨⟨(R u76 Z569 76),Z3661,(R u76 Z569 76),(R u76 Z569 76)⟩,(R (R Z1291 u58 58) u154 154),Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u76 Z772 76),Z3948,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1428,Z2059,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z4052,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1621,(R u76 Z2269 76)⟩,⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1924 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z814 u145 145),Z3964,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1490,Z2126,Z2793⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3104 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z4069,Z999,Z999⟩,Z1639,(R Z2351 u45 45)⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨Z1178,Z4140,Z1178,Z1178⟩,Z1801,Z2480⟩,⟨⟨(R u70 Z667 70),Z3912,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u7 Z1971 7),Z2686⟩,⟨⟨Z872,Z3984,Z872,Z872⟩,Z1519,Z2170,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 Z3194 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z4086,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1704,Z2376⟩,⟨⟨Z516,Z3524,Z516,Z516⟩,⟨(R u57 Z1220 57),Z4159,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1835,Z2511⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u76 Z1407 76),Z2019,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z900,Z4000,Z900,Z900⟩,(R u63 Z1541 63),(R Z2221 u123 123),(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,(R Z4039 u45 45),Z947,Z947⟩,(R (R Z1609 u64 64) u160 160),Z2257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3318,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4108,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,Z2421⟩,⟨⟨(R u76 Z575 76),Z3696,(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R Z1295 u58 58) u154 154),Z1892,Z2610⟩,⟨⟨Z781,Z3952,Z781,Z781⟩,(R (R Z1452 u61 61) u157 157),Z2063,Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z4056,Z979,Z979⟩,Z1625,(R u125 Z2316 125)⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,Z2463⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,Z1353,(R u70 Z1941 70),Z2674⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3968,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1496,(R (R Z2140 u58 58) u170 170),Z2800⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u125 (R u121 Z3148 121) 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z4073,Z1003,Z1003⟩,(R u1 Z1653 1),Z2358⟩,⟨⟨Z487,Z3469,Z487,Z487⟩,⟨Z1194,Z4144,Z1194,Z1194⟩,(R (R Z1822 u52 52) u164 164),Z2485⟩,⟨⟨(R u70 Z676 70),Z3916,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,(R u71 Z1993 71),Z2690⟩,⟨⟨Z878,Z3988,Z878,Z878⟩,Z1525,(R (R Z2191 u59 59) u171 171),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u63 Z3231 63),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4091,Z1057,Z1057⟩,Z1715,Z2380⟩,⟨⟨(R u76 Z555 76),Z3551,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R u57 Z1229 57),Z4165,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1840,Z2560⟩,⟨⟨(R u71 Z726 71),Z3932,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u76 Z1411 76),Z2028,Z2753⟩,⟨⟨Z907,Z4004,Z907,Z907⟩,(R u63 Z1552 63),Z2225,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2887,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4009,Z925,Z925⟩,Z1565,Z2234⟩,⟨⟨(R u71 Z311 71),Z3305,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4096,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,Z2389⟩,⟨⟨(R u76 Z562 76),Z3613,(R u76 Z562 76),(R u76 Z562 76)⟩,Z1269,Z1849,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z739,Z3939,Z739,Z739⟩,Z1416,Z2042,Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z4044,Z952,Z952⟩,Z1614,(R u76 Z2262 76)⟩,⟨⟨(R u1 Z376 1),Z3324,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),(R Z4114 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1751,(R Z2434 u127 127)⟩,⟨⟨Z580,Z3749,Z580,Z580⟩,(R (R Z1319 u89 89) u122 122),Z1905,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,(R u57 Z2080 57),Z2785⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3097,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z986,Z4061,Z986,Z986⟩,Z1632,Z2340⟩,⟨⟨(R u76 Z451 76),Z3390,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1163,(R Z4132 u45 45),Z1163,Z1163⟩,Z1789,Z2470⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1950 70),Z2679⟩,⟨⟨Z856,Z3973,Z856,Z856⟩,Z1509,Z2158,Z2805⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3178,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4079,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2366⟩,⟨⟨(R u76 Z503 76),Z3498,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1204,Z4150,Z1204,Z1204⟩,Z1827,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z688 7),(R Z3921 u45 45),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1400 u12 12),(R u71 Z2002 71),Z2695⟩,⟨⟨Z889,Z3993,Z889,Z889⟩,Z1532,Z2201,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2893,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4032,Z931,Z931⟩,(R Z1582 u127 127),Z2250⟩,⟨⟨Z315,Z3309,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4100,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,(R u63 Z2401 63)⟩,⟨⟨(R u76 Z566 76),Z3642,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1280,(R (R Z1874 u5 5) u45 45),Z2586⟩,⟨⟨(R Z761 u12 12),Z3945,(R Z761 u12 12),(R Z761 u12 12)⟩,(R u76 Z1420 76),Z2049,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z4049,Z962,Z962⟩,Z1618,Z2266⟩,⟨⟨(R Z391 u137 137),Z3352,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1132 u151 151),Z4118,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1763,Z2448⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,Z1324,(R u6 Z1920 6),Z2630⟩,⟨⟨(R u1 Z806 1),(R Z3961 u45 45),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2119,Z2790⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3101 u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z4066,Z992,Z992⟩,Z1636,Z2345⟩,⟨⟨(R u76 Z459 76),Z3417,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1172,(R Z4136 u45 45),Z1172,Z1172⟩,Z1798,Z2476⟩,⟨⟨(R u6 Z653 6),Z3909,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u7 Z1962 7),Z2683⟩,⟨⟨Z866,Z3981,Z866,Z866⟩,Z1513,(R (R Z2167 u105 105) u122 122),Z2809⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,Z1696,Z2371⟩,⟨⟨(R u76 Z510 76),Z3519,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1213,Z4155,Z1213,Z1213⟩,Z1831,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z701 7),Z3925,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u76 Z1404 76),Z2011,Z2699⟩,⟨⟨Z896,(R Z3997 u45 45),Z896,Z896⟩,Z1537,(R (R Z2217 u105 105) u123 123),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2899,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z4036,Z939,Z939⟩,Z1587,Z2254⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3313 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4105,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,Z2413⟩,⟨⟨(R u76 Z570 76),Z3665,(R u76 Z570 76),(R u76 Z570 76)⟩,(R (R Z1292 u58 58) u154 154),Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z775,Z3949,Z775,Z775⟩,Z1433,Z2060,Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z974 u52 52) u148 148),Z4053,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1622,Z2270⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3375,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1146 71),(R Z4123 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1925 6),(R Z2643 u113 113)⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2128,Z2794⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z4070,Z1000,Z1000⟩,Z1640,(R Z2354 u45 45)⟩,⟨⟨Z472,Z3443,Z472,Z472⟩,⟨Z1181,Z4141,Z1181,Z1181⟩,Z1803,Z2482⟩,⟨⟨(R u70 Z670 70),Z3913,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R u7 Z1978 7),Z2687⟩,⟨⟨Z873,Z3985,Z873,Z873⟩,Z1520,Z2172,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3198,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1054 u69 69),Z4087,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1705,Z2377⟩,⟨⟨Z519,Z3545,Z519,Z519⟩,⟨(R u57 Z1223 57),Z4160,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1836,Z2541⟩,⟨⟨(R u71 Z720 71),Z3929,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1408,Z2022,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z902,Z4001,Z902,Z902⟩,(R u63 Z1547 63),(R (R Z2222 u105 105) u123 123),(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2903,Z35,Z35⟩,⟨Z948,Z4040,Z948,Z948⟩,(R (R Z1610 u64 64) u160 160),(R u76 Z2258 76)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3319,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4109,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,(R Z2429 u127 127)⟩,⟨⟨(R u76 Z576 76),Z3703,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1306,Z1895,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u76 Z784 76),Z3953,(R u76 Z784 76),(R u76 Z784 76)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2067 57),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z4057,Z980,Z980⟩,Z1626,(R u125 Z2318 125)⟩,⟨⟨(R Z442 u12 12),Z3382,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,Z2464⟩,⟨⟨(R u6 Z635 6),Z3899,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1354,(R u70 Z1944 70),Z2675⟩,⟨⟨Z845,Z3969,Z845,Z845⟩,Z1497,(R (R Z2141 u58 58) u170 170),Z2801⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 (R u121 Z3149 121) 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,(R u1 Z1655 1),Z2359⟩,⟨⟨Z490,Z3470,Z490,Z490⟩,⟨Z1196,Z4145,Z1196,Z1196⟩,(R (R Z1823 u52 52) u164 164),Z2486⟩,⟨⟨(R u70 Z677 70),Z3917,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1388,(R u71 Z1994 71),Z2691⟩,⟨⟨Z880,Z3989,Z880,Z880⟩,Z1526,(R (R Z2193 u59 59) u171 171),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3301,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4092,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2381⟩,⟨⟨(R u76 Z556 76),Z3582,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u57 Z1231 57),Z1841,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1412,Z2033,Z2754⟩,⟨⟨Z909,Z4005,Z909,Z909⟩,(R u63 Z1553 63),Z2226,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473542 ok2473542)
