import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8855234388183685070992) (lf 139103053717709) (lf 1106040)) (node (lf 1712273) (lf 106115557187757) (lf 130857655943338) (lf 109963242962996)) (node (lf 12684861589) (lf 117111478853827) (lf 141304157569248) (lf 15033417824)) (node (lf 1384489) (lf 14966972615) (lf 3408249) (lf 1384489))) (node (node (lf 1220741) (lf 170428463366166) (lf 141302345490641) (lf 13422960712)) (node (lf 117108525703317) (lf 9298023808194401697964) (lf 62129856897071) (lf 125356808634426)) (node (lf 14966579351) (lf 113812943986883) (lf 3293453) (lf 16107110512)) (node (lf 8560118009301034123400) (lf 8855446076609906966672) (lf 12483338298) (lf 8560118009301034123400))) (node (node (lf 368657) (lf 66524279021593) (lf 1612349146718330950) (lf 16912449553)) (node (lf 2214797333) (lf 105565935485086) (lf 141303419314353) (lf 116561655005256)) (node (lf 11476967587) (lf 1044945627757707400) (lf 3473719) (lf 11476967587)) (node (lf 499757) (lf 8120868937) (lf 16912449541) (lf 499757))) (node (node (lf 1433745) (lf 104466222637210) (lf 66527500738601) (lf 138548666662936)) (node (lf 120407194820755) (lf 7121298999747529801888) (lf 876603) (lf 138552693194836)) (node (lf 125906229502117) (lf 630853) (lf 3375461) (lf 125906229502117)) (node (lf 16040452267) (lf 122060489179290) (lf 13422878792) (lf 16040452267)))) (node (node (node (lf 1204359) (lf 1387141674337476628) (lf 9298167940976408625308) (lf 1106046)) (node (lf 84672462880915) (lf 103916399665309) (lf 8389533803) (lf 125356405981236)) (node (lf 2214846487) (lf 125908377182403) (lf 3162371) (lf 15301804132)) (node (lf 89464347826477860678582280) (lf 1712209) (lf 3539321) (lf 89464347826477860678582280))) (node (node (lf 319495) (lf 3825639449) (lf 1013431976714698912) (lf 15033171985)) (node (lf 7822122132367603810436) (lf 1564735) (lf 132507192090831) (lf 12483231802)) (node (lf 53330676293657) (lf 927851487757353094) (lf 3326223) (lf 1032312)) (node (lf 102815948431523) (lf 121510330671253) (lf 14228168788) (lf 102815948431523))) (node (node (lf 1417361) (lf 106115288604825) (lf 1908841) (lf 92369177608216)) (node (lf 88520954929289) (lf 11806208975238779568176) (lf 1153054011731607728) (lf 128656283091016)) (node (lf 29140078370853) (lf 120410282221763) (lf 3309885) (lf 29140078370853)) (node (lf 11879686309) (lf 8120967193) (lf 1187975) (lf 11879686309))) (node (node (lf 1695879) (lf 1548349) (lf 132506789388457) (lf 105564391079976)) (node (lf 981871590655615122) (lf 9445602264933327044768) (lf 17181941980) (lf 14630568026)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 3359079) (lf 8412526040113556504708)) (node (lf 8781505959783715651750) (lf 139103322218715) (lf 14630838362) (lf 8781505959783715651750)))) (node (node (node (lf 1597587) (lf 103366442524836) (lf 123710025195727) (lf 11275477032)) (node (lf 46732801187861) (lf 106115557138605) (lf 7584129069) (lf 12080578612)) (node (lf 10805829787) (lf 125908377247941) (lf 3350935) (lf 16107044966)) (node (lf 101716705222821) (lf 132505178595529) (lf 3383707) (lf 101716705222821))) (node (node (lf 1368199) (lf 8120705081) (lf 1876069) (lf 835601)) (node (lf 87421443301523) (lf 8523358271) (lf 131957436039342) (lf 119859653066816)) (node (lf 123708011454623) (lf 128107132035271) (lf 3244337) (lf 123708011454623)) (node (lf 129204361715875) (lf 120960574849172) (lf 15301640197) (lf 129204361715875))) (node (node (lf 1679517) (lf 105565532782744) (lf 66528037642343) (lf 109961363914776)) (node (lf 828746454143238280) (lf 141300197744825) (lf 1040509) (lf 13422805064)) (node (lf 99517145063587) (lf 129206509461699) (lf 3440961) (lf 99517145063587)) (node (lf 7449485359) (lf 122610379350171) (lf 11275395112) (lf 7449485359))) (node (node (lf 927837191354318982) (lf 33539064504349) (lf 131957033566376) (lf 125355600674856)) (node (lf 4093878293) (lf 13624713411) (lf 16980345020) (lf 138553095848026)) (node (lf 56628003282983) (lf 6375989319) (lf 3309933) (lf 56628003282983)) (node (lf 97318524526761) (lf 121510733455517) (lf 15301927012) (lf 97318524526761)))) (node (node (node (lf 172037) (lf 846777897163456660) (lf 14967070927) (lf 12483436602)) (node (lf 99516339626131) (lf 139101174472861) (lf 62129856929895) (lf 109963645616186)) (node (lf 10671579287) (lf 8412670172895966150788) (lf 3178765) (lf 131957099724906)) (node (lf 6789194545579406164104) (lf 132506252353741) (lf 1187973) (lf 6789194545579406164104))) (node (node (lf 6198790635083801870468) (lf 35737953542169) (lf 15571132612) (lf 16107044881)) (node (lf 711652314142883974) (lf 106115691405487) (lf 13577312605488242360368) (lf 131954281152576)) (node (lf 7084274890716363292816) (lf 128106595131529) (lf 3522869) (lf 7084274890716363292816)) (node (lf 1053937981860438178) (lf 14899789974) (lf 15704342533) (lf 1053937981860438178))) (node (node (lf 385041) (lf 105016045559963) (lf 57731273269289) (lf 10201382936)) (node (lf 102814874558611) (lf 141300197728433) (lf 1040491) (lf 14227914836)) (node (lf 125906229436579) (lf 1053955576194228418) (lf 3342673) (lf 125906229436579)) (node (lf 12819243183) (lf 999920078253801626) (lf 12483354682) (lf 12819243183))) (node (node (lf 663569) (lf 68723839311925) (lf 131407411765419) (lf 138549740404776)) (node (lf 14832345243) (lf 55531042021443) (lf 141304224686305) (lf 128657893703776)) (node (lf 96218610196643) (lf 16040730831) (lf 3457393) (lf 96218610196643)) (node (lf 106114751766697) (lf 139103322218709) (lf 15704580202) (lf 106114751766697))))) (node (node (node (node (lf 1204357) (lf 8855301943827363070096) (lf 139103053717661) (lf 16912449543)) (node (lf 10134659219) (lf 106115557187741) (lf 15772237994) (lf 116560312827956)) (node (lf 14832345237) (lf 125907571876035) (lf 141304157569216) (lf 15301656676)) (node (lf 57727649128487) (lf 16040714439) (lf 3424633) (lf 57727649128487))) (node (node (lf 1351813) (lf 1515577) (lf 141302345474257) (lf 14227767313)) (node (lf 117110136316053) (lf 9298023808194401697948) (lf 69826438324327) (lf 12483084346)) (node (lf 14966841503) (lf 13490512067) (lf 3326221) (lf 138554572243056)) (node (lf 8560118009301034107016) (lf 8855446076609772716176) (lf 12885991488) (lf 8560118009301034107016))) (node (node (lf 630801) (lf 106115288703145) (lf 1612349146718330918) (lf 16912621692)) (node (lf 88520954929301) (lf 105015844126878) (lf 132506789224625) (lf 119860189937736)) (node (lf 11476983971) (lf 1044949476249747592) (lf 3522871) (lf 11476983971)) (node (lf 11879686315) (lf 8120868889) (lf 16912523388) (lf 11879686315))) (node (node (lf 1695889) (lf 855787295844155546) (lf 66528037642313) (lf 10201579544)) (node (lf 120409073901723) (lf 9445602264933595545776) (lf 745531) (lf 14228111444)) (node (lf 6641602578041397330052) (lf 14027432139) (lf 3391845) (lf 6641602578041397330052)) (node (lf 12819226791) (lf 1810525) (lf 14227767303) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 1387139475112755220) (lf 1826911) (lf 10200743953)) (node (lf 1220629) (lf 139100906021045) (lf 8389484645) (lf 12080431156)) (node (lf 4228128799) (lf 117111747322053) (lf 3187075) (lf 138553766936676)) (node (lf 97318121824421) (lf 101553310987325458780586000) (lf 3187075) (lf 97318121824421))) (node (node (lf 581639) (lf 8120639541) (lf 1153045214564941984) (lf 15033573472)) (node (lf 7822230220957683957892) (lf 4362592315) (lf 132507192090799) (lf 138550948364346)) (node (lf 87046200935750735069642768) (lf 1646665) (lf 3211553) (lf 16912466044)) (node (lf 129204227498147) (lf 14765695172) (lf 14630821978) (lf 129204227498147))) (node (node (lf 1286277) (lf 105565532881064) (lf 62129454243941) (lf 98966247473176)) (node (lf 88520954912905) (lf 11806208975238779568160) (lf 9445818464106941382832) (lf 131954818023496)) (node (lf 55528894308389) (lf 129206375243971) (lf 3350935) (lf 55528894308389)) (node (lf 12685025453) (lf 8120770585) (lf 10200743943) (lf 12685025453))) (node (node (lf 1433759) (lf 35738222026805) (lf 128108474212521) (lf 116559507521576)) (node (lf 981886983952629915) (lf 9445602263833815416992) (lf 17181941948) (lf 128657491050586)) (node (lf 8412526040113757855876) (lf 14832771277) (lf 3457383) (lf 8412526040113757855876)) (node (lf 1450033) (lf 123709890977949) (lf 15033171975) (lf 1450033)))) (node (node (node (lf 1597603) (lf 103366442524820) (lf 123710025195679) (lf 12080021521)) (node (lf 86321931657363) (lf 106115557138589) (lf 8389435437) (lf 138550545711156)) (node (lf 10805829783) (lf 7822338331541218279556) (lf 3449251) (lf 983142)) (node (lf 128104984289445) (lf 132506252353743) (lf 3441023) (lf 128104984289445))) (node (node (lf 1630343) (lf 8120639529) (lf 6778560549) (lf 1187942)) (node (lf 10268893331) (lf 69823350956063) (lf 131407344681134) (lf 125357211287616)) (node (lf 106113677893785) (lf 114912455614601) (lf 3375413) (lf 106113677893785)) (node (lf 129205167055019) (lf 1827015) (lf 15301910628) (lf 129205167055019))) (node (node (lf 1679533) (lf 1531963) (lf 62129454243881) (lf 116558433779736)) (node (lf 828750302635278472) (lf 141300197744817) (lf 1024107) (lf 119860995244116)) (node (lf 125905424130211) (lf 129207314800843) (lf 3522881) (lf 125905424130211)) (node (lf 7449468967) (lf 121510733373595) (lf 12080021511) (lf 7449468967))) (node (node (lf 139273) (lf 68723570860085) (lf 128108407095464) (lf 11275124776)) (node (lf 10805813403) (lf 13624729795) (lf 140754468700348) (lf 14630764634)) (node (lf 6912548903) (lf 7449731143) (lf 3342701) (lf 6912548903)) (node (lf 106114751783085) (lf 139103053766861) (lf 835591) (lf 106114751783085)))) (node (node (node (lf 303109) (lf 170428463513638) (lf 14967070879) (lf 12885426193)) (node (lf 117108525670547) (lf 139100905971885) (lf 69826572574827) (lf 116560715481146)) (node (lf 12819095707) (lf 8412670172896167501956) (lf 3195149) (lf 15704457322)) (node (lf 8560118009301034123428) (lf 132506252353737) (lf 10201636888) (lf 8560118009301034123428))) (node (node (lf 7379382255801213173892) (lf 66524816023605) (lf 15571132580) (lf 16107315312)) (node (lf 1253401) (lf 106115691405471) (lf 141303419363561) (lf 12885884992)) (node (lf 8264866511433774596240) (lf 1044949476249747652) (lf 3359031) (lf 8264866511433774596240)) (node (lf 1417261) (lf 6510256201) (lf 15704563818) (lf 1417261))) (node (node (lf 647185) (lf 103916399583387) (lf 66528037642341) (lf 128653061865496)) (node (lf 120407060603027) (lf 141300197728417) (lf 1040475) (lf 128657088397396)) (node (lf 99517413531813) (lf 1053962173398221003) (lf 3391829) (lf 99517413531813)) (node (lf 16040468655) (lf 122060556427418) (lf 12885426183) (lf 16040468655))) (node (node (lf 1187977) (lf 68723570810909) (lf 15973834954) (lf 11275321384)) (node (lf 10805813397) (lf 55531042086981) (lf 141304224686273) (lf 131956428636256)) (node (lf 783718705347707014) (lf 13893198023) (lf 3482023) (lf 783718705347707014)) (node (lf 132503030833321) (lf 123709890928797) (lf 16107044871) (lf 132503030833321))))) (node (node (node (node (lf 1335429) (lf 1482805) (lf 8265136760400524181660) (lf 16912539772)) (node (lf 10403094675) (lf 139101174472891) (lf 130857655943338) (lf 119858847760436)) (node (lf 14832607389) (lf 117111747289283) (lf 141304157438144) (lf 128658162139236)) (node (lf 89464347826477860678582308) (lf 16040845519) (lf 3449251) (lf 89464347826477860678582308))) (node (node (lf 1613957) (lf 4362543157) (lf 141302345474209) (lf 14228267092)) (node (lf 117110136348821) (lf 9298023808194401632412) (lf 69826438291535) (lf 128655343566906)) (node (lf 8191210140627843104918) (lf 13893181639) (lf 3162383) (lf 16107159664)) (node (lf 102816082665643) (lf 5704818709) (lf 13422862408) (lf 102816082665643))) (node (node (lf 9887797121271134814212) (lf 106115288703129) (lf 1612345848116068390) (lf 1032209)) (node (lf 84122774184073) (lf 1581121) (lf 1153054011731804336) (lf 123158724870216)) (node (lf 93469629776035) (lf 1044949476249731208) (lf 3178813) (lf 93469629776035)) (node (lf 11611234469) (lf 8120967241) (lf 1032197) (lf 11611234469))) (node (node (lf 1302663) (lf 103366643761306) (lf 66528037642281) (lf 98967321215016)) (node (lf 120409073868947) (lf 9445602264933595545760) (lf 2072701) (lf 123159932829786)) (node (lf 8412490009117514285188) (lf 13758980293) (lf 3457381) (lf 8412490009117514285188)) (node (lf 16040452263) (lf 123709890978005) (lf 14228185172) (lf 16040452263)))) (node (node (node (lf 1597575) (lf 11363464596172608667668) (lf 12913153249393756454942) (lf 10201735192)) (node (lf 46732801122323) (lf 139100906021037) (lf 8389533797) (lf 128654940913716)) (node (lf 4228112407) (lf 125907840344261) (lf 3219847) (lf 15301853284)) (node (lf 128104447402149) (lf 114912858317001) (lf 3416479) (lf 128104447402149))) (node (node (lf 1122439) (lf 4362543145) (lf 1153045214564843680) (lf 15301640209)) (node (lf 1237015) (lf 69823350956091) (lf 131957436268750) (lf 12483280954)) (node (lf 106113677910169) (lf 128106595147973) (lf 3457321) (lf 106113677910169)) (node (lf 129205167038635) (lf 14765695124) (lf 15033171973) (lf 129205167038635))) (node (node (lf 1417349) (lf 105565532881048) (lf 66527500755045) (lf 102264782405656)) (node (lf 720660063086346376) (lf 11806208975238511067168) (lf 1153054011328954544) (lf 13422755912)) (node (lf 55528894341157) (lf 129207314784459) (lf 3375425) (lf 55528894341157)) (node (lf 12684992677) (lf 1794139) (lf 10201653272) (lf 12684992677))) (node (node (lf 1695903) (lf 68723839311931) (lf 132506789159081) (lf 119858042454056)) (node (lf 981886983818403986) (lf 4765294659) (lf 140754468700348) (lf 131956025983066)) (node (lf 1368103) (lf 14832738501) (lf 3539303) (lf 1368103)) (node (lf 62126769446953) (lf 121510733455565) (lf 15033491552) (lf 62126769446953)))) (node (node (node (lf 873787397950718084) (lf 101167217803412) (lf 15101321423) (lf 12080783412)) (node (lf 99516071190675) (lf 139101174472885) (lf 13429788193594112835628) (lf 12080627764)) (node (lf 12819112095) (lf 8412634141899923931268) (lf 3482023) (lf 16912449638)) (node (lf 101716168319113) (lf 123709085556937) (lf 1106053) (lf 101716168319113))) (node (node (lf 1122313) (lf 8120639513) (lf 1603338648727093284) (lf 15704342545)) (node (lf 10671562903) (lf 8523341883) (lf 1974385) (lf 12885737536)) (node (lf 123708011454621) (lf 128106595147913) (lf 3391797) (lf 123708011454621)) (node (lf 129205167022243) (lf 1826967) (lf 835589) (lf 129205167022243))) (node (node (lf 918828892453732484) (lf 4228358203) (lf 66527500755017) (lf 119856968712216)) (node (lf 828750302635262088) (lf 141300197744801) (lf 1024091) (lf 123159530176596)) (node (lf 99517413499043) (lf 129207314768067) (lf 3547567) (lf 99517413499043)) (node (lf 11879702699) (lf 122610245001371) (lf 12080701492) (lf 11879702699))) (node (node (lf 270353) (lf 35738221977645) (lf 131957033337000) (lf 128654135607336)) (node (lf 10537361557) (lf 111063963566275) (lf 8523604031) (lf 125359358771296)) (node (lf 6912532515) (lf 14027448523) (lf 3285391) (lf 6912532515)) (node (lf 106114751783081) (lf 139103053766813) (lf 1106022) (lf 106114751783081)))) (node (node (node (lf 565253) (lf 170428463513622) (lf 1008928926708908190) (lf 12886089792)) (node (lf 117110136283283) (lf 139100905971869) (lf 69826572574823) (lf 119859250413626)) (node (lf 14966579355) (lf 1630279) (lf 3244301) (lf 138554169589866)) (node (lf 8560081976655523119240) (lf 8265082710607389065360) (lf 11275378728) (lf 8560081976655523119240))) (node (node (lf 7379454313395251101828) (lf 66524279119913) (lf 15369535652) (lf 983057)) (node (lf 18143619768341) (lf 105565935583406) (lf 132507192074417) (lf 138551351017536)) (node (lf 8265006124671624773776) (lf 936859236700815496) (lf 3408183) (lf 8265006124671624773776)) (node (lf 4094042157) (lf 8120967253) (lf 16107217008) (lf 4094042157))) (node (node (lf 9961593105864873607174) (lf 105015911211163) (lf 62129454227529) (lf 131951596797976)) (node (lf 120409073885339) (lf 141300197695665) (lf 1040443) (lf 131955623329876)) (node (lf 125905692598437) (lf 1679437) (lf 3318163) (lf 125905692598437)) (node (lf 11745452199) (lf 999920078253801626) (lf 12886007872) (lf 11745452199))) (node (node (lf 1319057) (lf 95509714830349899919622172) (lf 15973834922) (lf 102266661453876)) (node (lf 12684894365) (lf 97926090784102505085681668) (lf 141304224555201) (lf 15033368672)) (node (lf 95668787273862) (lf 14966972619) (lf 3252619) (lf 95668787273862)) (node (lf 132504104607917) (lf 139103322218701) (lf 16107233392) (lf 132504104607917))))) (node (node (node (node (lf 1597573) (lf 1387141674337476644) (lf 9298167940976811278492) (lf 1032199)) (node (lf 10403111059) (lf 103916399665325) (lf 7584178277) (lf 123157382692916)) (node (lf 1302559) (lf 125907840311491) (lf 141303352131776) (lf 131956697071716)) (node (lf 89464347826474012186542088) (lf 8781650092566125297862) (lf 3473785) (lf 89464347826474012186542088))) (node (node (lf 188423) (lf 3825639465) (lf 1153045214564942032) (lf 14630920282)) (node (lf 6641530511650192507012) (lf 9298023808193998979228) (lf 69826438291503) (lf 131953878499386)) (node (lf 1318945) (lf 13893165251) (lf 3211535) (lf 16912449656)) (node (lf 129204361732267) (lf 1531274456545656852) (lf 14227767301) (lf 129204361732267))) (node (node (lf 1286289) (lf 101716973658265) (lf 13208364209916567142438) (lf 1187966)) (node (lf 101715094462613) (lf 35738356260913) (lf 1085498367650955440) (lf 125357748158536)) (node (lf 1351717) (lf 120410416455883) (lf 3277117) (lf 1351717)) (node (lf 12684992683) (lf 6510157849) (lf 1089662) (lf 12684992683))) (node (node (lf 1433735) (lf 104466155389082) (lf 132506789388489) (lf 102265856147496)) (node (lf 837756402579759250) (lf 9445602264933595480224) (lf 141304224522429) (lf 125358956118106)) (node (lf 8412526037914533249156) (lf 14832738507) (lf 3539301) (lf 8412526037914533249156)) (node (lf 16040583343) (lf 123709890977997) (lf 14630469639) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 103915996881045) (lf 15101321435) (lf 11274616849)) (node (lf 46732801155093) (lf 139100906021021) (lf 7584129101) (lf 131953475846196)) (node (lf 6375858207) (lf 125908377215173) (lf 3227907) (lf 15704342630)) (node (lf 101716168335497) (lf 123709085573321) (lf 3359103) (lf 101716168335497))) (node (node (lf 1237127) (lf 4362543129) (lf 1153045214430625952) (lf 15302008932)) (node (lf 2080563219) (lf 4362592287) (lf 131957436268718) (lf 116561118134336)) (node (lf 123705863954585) (lf 110514274869385) (lf 3522857) (lf 123705863954585)) (node (lf 102816082649251) (lf 14295793812) (lf 15033475168) (lf 102816082649251))) (node (node (lf 1417373) (lf 101716906541208) (lf 57731273498665) (lf 105563317338136)) (node (lf 828750302635278484) (lf 141300197744829) (lf 206716307046456) (lf 138551887888456)) (node (lf 95119098552483) (lf 120410416439491) (lf 3408193) (lf 95119098552483)) (node (lf 846773498580123812) (lf 122610379350219) (lf 11274616839) (lf 846773498580123812))) (node (node (lf 1695919) (lf 33539064504365) (lf 131957033566408) (lf 123156577386536)) (node (lf 2214830101) (lf 13356277955) (lf 140754468700348) (lf 14630715482)) (node (lf 56627600613411) (lf 990906280989769924) (lf 3178861) (lf 56627600613411)) (node (lf 91880723694654925561987088) (lf 139103053766869) (lf 15301640199) (lf 91880723694654925561987088)))) (node (node (node (lf 1089541) (lf 103366241058964) (lf 15101321375) (lf 12482723857)) (node (lf 117108257235091) (lf 139101174472877) (lf 1957999) (lf 105565599039546)) (node (lf 14966595743) (lf 8412670170696942895236) (lf 3547567) (lf 1032294)) (node (lf 128104447385737) (lf 132505178579145) (lf 1089553) (lf 128104447385737))) (node (node (lf 110512261243017) (lf 35737953542185) (lf 128108474179749) (lf 15704662122)) (node (lf 10671546515) (lf 8523341855) (lf 7584210993) (lf 128655746220096)) (node (lf 123708011454617) (lf 128107132035269) (lf 3473717) (lf 123708011454617)) (node (lf 837765199746654370) (lf 1630359) (lf 1089638) (lf 837765199746654370))) (node (node (lf 253969) (lf 105016045559979) (lf 66527500754985) (lf 123155503644696)) (node (lf 120407194837147) (lf 106115557105825) (lf 1024059) (lf 125358553464916)) (node (lf 125905692565667) (lf 981897982156300482) (lf 3227973) (lf 125905692565667)) (node (lf 11879702695) (lf 122060556427466) (lf 12482723847) (lf 11879702695))) (node (node (lf 401425) (lf 35738221977629) (lf 1925227) (lf 11275272232)) (node (lf 12684861595) (lf 1613893) (lf 1720444884026638398) (lf 15033221216)) (node (lf 6912598055) (lf 14966989007) (lf 3441009) (lf 6912598055)) (node (lf 132504104607919) (lf 123709890928845) (lf 15704342535) (lf 132504104607919)))) (node (node (node (lf 1122437) (lf 170428060712982) (lf 1843297) (lf 13422362641)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 62129856897103) (lf 123157785346106)) (node (lf 12819095703) (lf 56630151012419) (lf 3260685) (lf 15704506474)) (node (lf 8560118005452542083208) (lf 8855378520966094717072) (lf 12080685108) (lf 8560118005452542083208))) (node (node (lf 237585) (lf 66524816023593) (lf 127558718357668) (lf 1187960)) (node (lf 2214797335) (lf 105565935583390) (lf 141303419314385) (lf 12885934144)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 3424567) (lf 11208532131)) (node (lf 401453) (lf 6510256153) (lf 1089656) (lf 401453))) (node (node (lf 1302673) (lf 104466222637226) (lf 66527500738633) (lf 10201530392)) (node (lf 102815008776339) (lf 141300197630113) (lf 876635) (lf 14228062292)) (node (lf 125906229469349) (lf 663629) (lf 3342687) (lf 125906229469349)) (node (lf 12819226795) (lf 120960977551514) (lf 13422362631) (lf 12819226795))) (node (node (lf 1450129) (lf 106115557187765) (lf 130857655943338) (lf 105565196386356)) (node (lf 14832378013) (lf 112713432342723) (lf 141303419248833) (lf 138553498501216)) (node (lf 95668720124038) (lf 16040714443) (lf 3375481) (lf 95668720124038)) (node (lf 132504104607913) (lf 139103322218653) (lf 983047) (lf 132504104607913))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d401b80b30342067c0fa815300e20054192882e898f11ac36f847f0d0602b42b486530452133c2c0857f0b1a164429a853b043e05b426385e5102a02e408c82608ad311fc341846b006e1b7c11584cf0b0215fc2c685910a6a14ec10f816d0342067c16f81470ece0352263c26905b21db223fc15f0a51044e2f286250dae1b7c2b4847f0ca608d442186e1091a1b740ff846d098e0b8c0898283106204ea421c28505ca205408980b890832104370848d0dba07fc23682e30346068413f8281027e05a2420c0370bca18942d4828505c60b940fa81f9026601c402a8325071a0cf417f87d509dd15a636b86df08fe194c2b4883f8dba13fc41ac3c90da9131e23681ff099e161c2bd856b0b02163429a84c705c2125c134827f08861a0c0b6876d840e051c0cd45698dc620d4142881509b61b4c2f280b9083604643b6826288ff1b5c37185e50b5200dc059883f0dba07fc23681a30342051c0b6813f002a05fc19181dd03ca0d0417b82a3086a11fc2b086db0b22128c2b48442907f02cc05a86d70c4a16a424686e1050a097c130848709e21b6c07c81ad0eb603a23b6c5e50c4a16a426c84db0db61b4c0d6875b0eda0f5a41ec8350db920ee08880f302751efe01b87be907300dc3e74837890e1b6a41ac48d0dc120ae36e882b0dc120ce1a882f4899713fc1cd84ca898f18942d482e105060a0402a8397098d20c61cd84cc905f0c0c1a040d981b20982416c30d087120ae24686d6857f127422142bd857e01ac15e48298806100402a43ff87fa0ffc02a482780a2014c14f4825889a133c3bd8444904708b4155821a8f6700c43d94821804200941d7458b83b21322292c58b0a49207e17883588eaf1d5c10d481d836a120a3ffc7ff0c7d1fb618e87ec903712ec23d481989a2190a2aac4a30b09150e2aa85428fdb1fb423d481784920b823ffc7ff0fde0fa41f788070c5520560438260902708c42674811889a18ca407c4510c6520361e2862a901715ec2bc480988ce1cd23e2c7c505951fa600880e50fd1201e1de8624900b02b410e48038c1a028c12280d4900312c423d47f18fe21ffe32184d10c8d1ff6154826905c11fee03e807b044608ac11a86150c1a028c06a47f18fe2018c02f83ef07f210723fcc3a906791fde1e4860c8eb3022c3ac47f58496028c12847f3829610d23f8c7f10c5618941de863e8b0b05cc221453f8b0a14fa3f8c40f0fdf189c26d86468fdb125c22047eb84d213c23f4c35907c1154e03f807b089211840d186108a2f145c2a947e78946110a3f2c2ab04391f8e0b984448fc30fbc274451b8a3601723efc26b05951f760b684428a3308ec13582068a17146402245098a161422151c2f106ca0c62150c2a3009e0a823edc4fb0f1f13ac3c7878287330e64266478385321e0a3ecc7d907fa13a23ecc4e909d60ffc3c1476f8ede0d5a3ebc36d06251f561b683188fa713a427582970eb51f46089811f05cd1d6e1fa875a8f9f09243dfc13701a514b614a82128a2b14b428a8587099d1e2609b87888a7314e43df84ce8f9b07fc17147cb82a610ea3e4c179033d1f1e0e680548f8b09a427547c387de13c23e0c3f909e51efe28b85888a5309fc108451180ba144429447bd81ca0f823ddc28b09e114be28b852e8f730154188843c8037007400d84348f6f127422047b5893a112c22147b383c601c22a2c54504f91ec62c685348f5f0e6c23684cc8f5b16342b1458386160eaa2a6c53b0b221532289c5130b051eae2c185850aa11ea61fc84e88f4f12dc16647a582460b023d1c1ff05d11e8614582608f3f057c235843a8f3b161c3a984428f3713e427447998a2a14b23cbc41906a60f823cac40f07b51e4e14284ea8f230c141d5478f880213a23c6c39b08591e2e0af843a8f1307fc175478786aa0f823c2c5170a711e0e14b80548f0316042c685350415156e2c6855a8eff159429b477d861e10fa2c7c5910b1d1dee3ba857e8aef12e42c185850aed1de618e84408ecb1d9429a4777852a13aa3bac5910ad11dce1b680548ee302741d6476f86ce13a2242c1b509091db61aa81b50029149e293876b8df2136438047698ac61d962c685808eaf15043a9c57b0ad5149e38087650dfe1d4c3ab81b3036a06b431585ed0b5e136c29386e506aa0d4c1a6801500e2015407283f50ec51d9e045820a8ebb14643ae476589a21c023b1c26102460f6a3b0c0e507b51d7e15d82608acb14542b2475d892201123a9c757036606b431585ed0b5e1d4c38084d109b61bfc37280e301ba01c402a847b07e60e141eb47538eae06b43a9862b0b5e0f7c38084d10dfe1d741fa80548ebb0fcc1ef475b87e601523abc7010eae120c132852789a21bfc14785268eaf1d5c07b87010a4e120a3acc2f7075d1d5e12f847d023618ac2f681e700e21d561bf84828ea71b943a8c4db0e01149e31585af09a2136c37f86e5051a0d3402a451b8a4e1436022850d0a351d3e24c84428e9b121c37c45098a1200023a5c35509051d2600080450a12162c28c474784361d162bf87438b2214ea3a0c28d09e11cfe13f826086430c841a782f48e7b149c02e473b85e211ea39cc451099d1cde22d84ce8e6b0c3c21c473381460eba398c6d908a21b72397c22b046219fa396c72d0e121c4c22587208e5b1cb438184510e0d1cb6226845b0e21) (ReplayFast.packedGroup 6 0x218604882088e7b20d426e873d0e5500c600680090061217e1e4866090bb177423e485b89461c5239ec7e10dc5129e0a584a70e792166243872090af052c23085398a72081a42ac08b0759214e1be82a290a30ef4394484f877a1b4a137c23d04dd1cf621a873d06c214322b9c495008a15ca426c6310be6146a425c4570e051d663d687b1086a1d641054849878a1b0a423c701108b0f143684843905e133a0f6c1ed059109be13781498292081a3b7c76f108320a4274476f89d607340e3843d08fa120c184837f0edd20fe18786d08c4f189c00680090016148a2a6c1ed0a9920ee2438722906b137427186f2906320c411f823b0cc920c6334823d0cfd20be119822b0cc9207e26e84db0d3920561bb838106851f8e2be848b0b49192611a82330c911f6638684610cf51f5e0f081e502891f560da847c8f7f0df423d47b787020df417a4731823a039a360c71f09161c32300c6010e32122c38346518cf61f8c38b46098046008410a460589ae134435643c7878e18141e283cb0cad181636283c90ca10f1e37e865f078e1b3201ec07b00791806244848d0e0917f61d78103075517e610085f5838611f22f8c43d0bbb05042ee45ed88ca133a2f4c215042607340b245e58296081a2f0c35505e917760e281628a9b0aac11681730436153416445d989fa1f622eac44b0f6d00562de80148ba316a42f245cd8b4617722e1c5c30bd917262d785e88b7716fc2f045ab8b8e17622d2c5bb0ba916762d285d08b33167c2e645958b3617222c8c5b70b2115f62d9857c8aeb16742ba454b8b42152a291c5ab0a4501c62cc80708a3f166428f402d803e00b22b1c0230ac500f600f803c8073007c01c403b803e00ea038c59500e1003600680708017002c0384009801201c200ac5fd002917962f280148bbb177400a45ed8c0a00522f4c5ed0029178630080148bb3182400a45d58bf200522e8c5e1002917362ea80148b93173400a45918bea00522bec5f1002915d62e880148a97176400a45238bd2005228fc5c90029019e033801480cb019400a403380660052018c031002900b6016801480d301a400a402f805e0052022c54b0089143e2ba850e800315f400040458a46011228ec51d0089143e28f80448003143c000458d89f61f4a095c07502550e2e03c838a8ac707142b1447f848611fa2bdc0250fad10fe01287d4865300cc1944317804a0c5a01ec02d00790e8e04083a2873b02041ce43a181020e821cfc081073d029e01080a68153008405440ab804202aa100c07f0401080e03f8202827301f409c4039805a00e201dc02d007504ee03e813a817300bc05c417d806205f2189c025062505ae011816a827b01f409e417f806205fa0bdc03102f50c660128318862b009418a431b804a0c6a0b4c02302d10596011816482cf008c0b341638046058a151c365103d08e601282a2825304a411c82ca85fb014c153411389f61e4a06cc0d9087e0bf206cc0d9059e044a2b4c353090515761c6833c8a7710641eb4535826e10ba298c4c506f21332089c0d90dc6179431282b9057601c431285a909b2134426d86db0dc21b4c1a9848309e206b43ad40d981b21b0436c811308aa1b7a292c40b0851131e01b80d481b3044c22486250b52149406c82830502015436f873103fe131a292c1130dbe1cc427d853a81b31b6408986df089a1b5c22485e50c4a16a421c843b01b20c340ae805481b310e421d830302a6036400a452182ba10ea0c8c1ad04bd044e36f81130d82148429886d50dc6064431285a90a4a07e426885688a4b1b8c0c882e3050a1db202ec52500b914c636f8113078a1b02290c2490796194a0c8c6df02261b0421f86e109fa064221fc4d10dc50e26022855d0a410bb60818428857f1b040c8c3c50da9044e0898249057e064436e81ff08da1894298883105d9064608982230dbe09241218683057e1b8c31284cf0b02163429a843f07121b5c23581910af60bb20c8c191087515ee31285a90fb21db2298c6250b5214c221fc2850dc2123436b846b087d0bb617682e6857f044c36f8249057d15e60d9825e8ad709a404582088ad31b8414283ff09dd158e0a081688aaf050c12f42df806e034a0c0c1c504bd044e36c8113030211ac23f86830dbe08ac16f86e3099e16042c68535087e134427586e082eb05d4221443f8c4a16a413482830502081c02a8147061a10fa16fc46b0dbe11fc341822b099e16042c6853505be0afe32982bf0a771db437142df806e0344069808b05be082c0a381a2830318942d486d703020e2436e81ff08da0b8c298c28305020154263c39709990e2624682fd8f261b82176c83b04c106060c086df05da20fc32942ed8ca61b5c24686e1057f13f441a41ef836a097a0c0c6d7022616a401b80d3025a210401b80d30bca0b7c16d818108da06840d1813f02fe077412f41818b5200dc06880d301f60b6c36f82df025a1efc16286230b4e189436e86e30a02060439b822b0d061cfc04a825f01d214a40e2875b09e1060624e832b030216042c3858d0af6123c24885630af215ac15f87b702da05dc18e8199028e10d417b82ed05fa0cf42ab83890afa12e429881ee8227179431285a9015a044c23f86830dc61b7c263822b099e15fc2c8853b043e05b42b488430edb1344370476784d2051c103456988d6)) (q (ReplayFast.packedGroup 6 0x186431387ff07ae0f6c1aa80e50a3e06d43e9825f10ee09a4319844d099e012c2c381470ea61f740a246158c7e02043fc45258116082405186148103191c40c808100fa1fbc3f884f90c7e149431d480f86aa0f5a31dc4fd0c3a191c158863a8fdf0fa43f7463b8c8e13f430e863b1042164c2898231101d2086030805f00c6136427b863709ba136c24b86190c4e11f41f484f104b61e52407c80f099d1fe61de862a837f06fc16444b7896e237a3efc0e504c90836134820c8aaf03941ef417b8aae05ea3edc0a307591f4e145825e8f9b1ab42aa86a48f8f08443e2c287051201523dcc26507aa120a3c7c26104ce04140e380548f0713a41ff8773851a13aa3b7c39b09fe10ba3adc8cb07b51656306800b001a00242ca4609844a086a001c0030ee5176600188408b8f000c46245bf800622ca2dec0030f1d16de00187c68063000c01845b380061ee22d7c0030edd019e001806680cb000c032402f800600ba034c00300d100ce00180328b53000c41443ff80060ffa2d1c0030fb5168600187d28b3f000c3c1458d800616322cdc0030eb5015600180548b2f041407c82628a730d941ab442581ee039a09dc0030eee16ec27e85c9052a019403484f1027609f620e8275800600bc01983b883a3040c3fc840482e307140db413b87de0ef42e8404d81fe04ea025c22b0a71008e00185d8804305c40e88442803f0b9417084c10a01005e1c2847a800f038c1ed40058516085a001c0170b46000c15885c68007000c00f859f04461822001c0030a86162401085be8007001c002800304ea154428985bb0043007c2cf8021000e00140018023042a012c2cd82470aea01342674275843a007c2cf80170b460084011821704d223620a4c2750291007e00380050006234c0018005000e007c2d783bd0b75007e2e38003000a001c00f802589a2170a00fc0170b46171c158827d0b36000c0038005044a008400f802509f216ec00a88cd099e15fc2c487430a2e087405680cd024e109446e4025802e168c2e382b104fa166c0018007000a0894010801f0b76164401284cf0afe16243a18517043a02b406681270f8915260f382c08a8f09dc430450f844a0aac3ef427d800e001400185bb0097208447040178b7e16840108023002e167c13f8216802f171c2d08007000a000c0258575002e227c2d9404d88ae16da00bc253000e001400184d10b860a140a584610456133c2c087b10416081c0788003000a001c2e182c50b2e005c0e0827d0a920e24247850e8097012c26885c68097168400380050006170c025804d0b29143e2de84ed89f613aa026c003000a001c2e18285009a0f242d7404d8006001400385c309fa0132038c27d0a1e151a026c4ed07f22382025c22b000e00140018249009a005402588cd099d012e1248021003e012c068404d8b420a1400f8005004607fc0268199057205fa026c4fb0f99012e2bf8743049222c42d785a1050a08ac026804b003e00140018023015a087410f82a902da098412f81990232075407481b900e210641a983d707de16a22d0c5a109ba171a458c021003e22c22d4c3bd0b5123861e185a8919b11442db4025804a008c466479d82e608cc3ce85ec91b3236416548df8fd60b2246ec7eb0595236e0d9847c91b3049c0568021003e02fc066859a91af0ac410d48cd889a233246ac123023a098a469c8210ba123460368328919f121c00a4749891a005217dc2fb05f21d22466c43d0b65232e1be83de9193045c09e48c78146084a462c29b053a01523b9c4eb09d20a6c14e87728f8f13ac274843b020a1f1a420c28d1081230e13081c704cd23060888428917f149c34f48bd8c56002c00485c89177046405c48b9806e0d0245bc43706dd22d623084ce9167002c006802e916304dc06a4857847a215a3d4c4f90f5122be0fe84c88f8313e43e048ad89f22282455c76504110006046800091530cb41778314914f0f941d641878296061a452c07900ee12e244ec6c907821b6a3f8c89d00fa02043f8842e91470fe41d648a187d213a244fc023004a10f244ec07d010210b244dc3e9081e10aa44cc23d046e1aea44bc3f910cd21e61f484f084ab095443c416f82de110a43ac3ab10db0bc41b2831484ab135c12a451187de0eaa12ac4dd0e021ca412a83bd0dc5095626e87010cf61ca411e872b0a22095427d88750b021ec433d8729047a1afc135886c912b1c04447884484ab095426e87290cf608f43928465099e15fc3a1821b02e61c5a449c4870e3d095626e872904aa1c9242ac14b10aa082a12ac4dd0cf608f423284cf0b021ec4380825510d922461f783ac911f0fbc43343e387c613c2446c3c90e01222e24686f4910b22141eb4889887a17742414887890e1c6a442c11d07bd220e07a8085014d220615a874690ff0ef4377487d8b0e1d4c223487b8792192a43cc6950d22199441782b50d161d1e22b81730e8e133a43bc61500120034005859890eb133c22b871690e7115c37448718db2127436e486d90ae21b4386486f889e10d2436c209011620fe1e2883f075d21ae005857490d3002c2dd4867861e0eaa432c30907551cf642887008a23144412986048abf0ef434345118e7a2192206c5110abe1032432c4dd0e011cf639e84dd10a1074e15586be83a307440e9818490c706ac23e427184e2) (ReplayFast.packedGroup 6 0x24543ad825900260f5c1a3837b06a60c5423680b89253134426c871c817313c412982f70171248e38d870909161c9a05cc06d001e0ee41d680b9014624742688920922b106448a8922924f1ca4492c8f90dc5248e11c853a8a4f136438d41298b12145c26c85270d6e1a34094865a92431b04395491f877a1b6248ec70b0c06190438a8679021a1a4a48dc4870e1d24660be814491fb1344269871e901b01b4406843712321d6c187831104ba096406e814500aa23f40e781f908e9246620c880d122b10dc037801307ae0f6c1a3825d06260514235817c901b1d6c12c880d06a62452406c75b04b213c4406491789e213a41428506922b13c430049138422085c12380a892231d3437a490f8dae1b6c24386dc921b0f7412c84f0921708ec3a3480d903a180630086208d1f1a3c406868c92131c24390848d0e4d241e02780ff02060034004802d0b7e03342ca83c30792174443f85c8920b03741ed840f0836002445e82c700120ef42e883ad01420f242ca47498e9215f2481c05512030d3423d48ff823e046413348fd83c60b02216c4ff085923ee22684430ef6133a47cc3bd0e0123de1de840f0e0123d620b841511c7002c471442f86d20db421748f38eb60a8c1ef48f1895212ac2df433f85fe0cfc477c36305e9232e02a8291119523b60d5848291d70db414848e98e66028c1d6836d0b4616f410cc15b043107b611f81ec88cb19bc23286fa814f0ebc2fe80a691cf07d40cc48cf8afa233c2d248e58b3613ca470c8e10e49238e004800d0b55238638f84870e192376245870291b3123438a48d780aa0c441d548d383920802466c3250771204620988109197027c10948c58456133a149c4c1039d0a46149829100a922ee1ed83d701ba0d3402a4191851a0642327c2350462193a459c4eb09d210042de41b18362002a458c4f1059e13a244fc265023603a2435c28305020152434c4f110970a3c3fac28d00a91f1e275828d0b451f1610887f5042d176627c85d8837f07040df478f81d2015408d828d0352097a3c2c4a909560022339c673109619c2339c44d08c219ca023c0470f1d1e0e02387c68bb3011c3c14003808e000a2e3c0470bb116f602385c68b6f011c2de45b3808e16da2d7c0470b6516a602385ae8017011c0054009808e0022006c0470019168e02385a887ff011c1ff45a1808e168a2cfc0470b41008e02380228b37011c2cf458d808e16322b3c0470b3500e602380388077011c01d4055808e015228ec207041610d407883610a3905360a681c1040d151602383f107da0152297c21502a200ba1b9c23b0e7105a60e68168858f011c0068868837b011c3e24185808e0034435410d844e05cc227814b086a15842b387750e8614bc3c28443088a086c10f8021030a081c1058373021a06f416380f100ba151243fc04707ee0fec02a486187da0f7a42cc2b109ed135642c872b09aa1bca42cc4d109b61bc242ac72309a21c92414c82909d22084275828b109b207c3564841890611ec0f081b69077011c0058009001a152a414c04709d2208427184eb053616a41ff86d310fe1b92410c04707e6171c275481986f60bcc1ab4811808e0d3402a83eb01ae0f6a3f7c1190fdd1ffe0d6847c8d131a24347463b88da18ea344c7ff0d1120362438688885b04dc216480783fa0baa401c11f0111088615a82208fff12343494381870202022c9c4a30b251ff61b383588ff708943f247f98d42052c33347f7809e10223f8c6a7091a1a823f7c08701cd16fe02380090b7d1f7605980ab01a91efe3d983e107ae03e41b584088f670dd41b183a08f4308e41f083d701f20db4204479d82020a9a3bcc1df08f9191e023800b001a00242e1464386820d0c1b483188c7f00dc0d1463b806e068231bc1e50063011c01846218c421c2a257c04701ea0152256c4ad00de12ba2dac4570f3908de2da884c829308dc0a44633870a1efa317c37b0c7505c60a081708c57021c45d4625808e002c004800d0b211736023800b001200342e6462190761c7230ec8590e35185604b80888103011c3d94031801600c2023c0810c5618fc023880689df058c21e407d850a13ba023c7ff00fa188402388670c5d184615a821a8c1b09e42a9c225040d1496134804a8a3f141c274407d80fa18fa03fc00f014d01f6040880c80f7091c10a4047808e191a031c14102c901863bc833c80bf028c10b4049801e02aa023c63f010218ac3fb80490afe1d0c2c087b100c6018402f861510ee18fc023861d010218ac1de87ff0c4a1fec03d824910aa184203dc07f00fa01ec06980d5015a14943fe821c809318fc040862b0792183402483bd099e1fec31240498c2a18fc023861d0862012422484610c22092428f85528c2b18fc023861d0c2a1894040862b00fa01ec1e488028a3f147c0b44619847e22d22c9c22d089e05cc221856b8ada150c46b4047808e18fa28fc07f00f6068c09f81a0808f164c24b82310c8615fc3a185810f6218cc25186371032017c030806309b6189c15882c5058211ec23e8355008e137410e8619015a06d43d0851f10ee02242b58260808f017c02387dd001e06d407347dd80c2012428f80e5036d18ee17983288b2718fc118863b0b26144c321c811099d18ee11882b100c2017c16282c100c6134427b84d909ba136c321840b0c6e))) (q (q (ReplayFast.packedGroup 6 0x25442c087ad118d27262a28281134a0dec0e2826507a2271e31583b8938b02e41b68315066e22a431983ef07ca14142c587729357120c1a984d111c51dce160811f02460ee2319c0b9057a0db4224843f0af610dc196846b08ce18cc1f580550ee626a63bc81ad08fa120c4a6c35309611dce1f489448c6718cc3b98779129a26a41a9848304ba0f824d4c779077224b608f85be8ee71dcc3c1c5270e511dce42185870ea626441de89ba8c670db44dc87830812000c1688506859f1dcc2b342bd81720af43bc892d059e18cc091800c925b0af43bc89a9125925361e7847b070a12c2496c2bd13561de405c894d061e24b4161811f06520ee24a6c57b065a253416149c384661d1a167c01106aa0b3a4e0c6df0d9a0eec37e49bf87d60152495c3c50dfd0af64958123017226ac21b836d128e159c15e82c30b3e166c16981df039d26f620c800a925702e4495801105e20b3a4ddc6db09b21b8a4dcc103020a085a495c9ab017226e41f8830f125a0ca449549b9817215ec19689b907ea24aa4dcc9b907d624aa4dcc36d081203e41dc811f07c20b0c03782a2936f051403349b58d36137437149b3870a00322b4c1ab0ad2002a139c00b136509b6139826d0cfd26ce32380090e9126c638a87270e8e19e24d5c96d017226ac09183cf060e0b0a4d5c96d01720db445483b9023e26aa4d3c3ef1289267e14882128b17079c2c5488b91161bfa495c93907720a8c08f892a92730ee43f783e08f7301b408d82a307c10b3e16783e087b3122c33a42cf81f2046c07340b981720b3c4d38939086e1de43dc830907b20c3c4d88999133d26c63bc876111760f6c03481ad04b211f40e784bd096126be1b284828f730b3c49c8779134e02e44d7812313620c3418187b8936326bc09189a7059e1de44cc80b9132a11ec1c2800d133b26742ce49a5837a085a49cc93907b2269c4d789a5059e02e44d8830b06021ee64cc80690582241402a81ad05021ee24d8c86d07be097424149af934e0b3c05c89ad901e1d8413a4939934e0b3c05c82391272155c1eb89ad08f60e1400685d100d20b1c20783bd117926b60f3873b00cd26ae3bc82c2933b00244ce49a982460b0a458c99511620c4a4d3c9a507b20b0a467c8cf07b526963bc82ce9347082433e49a18e2e1c9434a88ab0e71266e4a589878d5a135c39548b180a62102183c1e708f50b3e05c82cf086e22c4183898713360c2418788f3131603944cfc59d133b01a42dd83c5081e22f24cdc0b9059e10dc4588307130e262c2078419001a00242e4c5bb0ba20ef42e4498b8ec226041eb430780de077c0ec82a30aae0f7c033825901ba0c1c4c5499980120df42ab48b1857a22c44a349978e5225fc267471d8e3a1c542aa86788f9b1a8c3e68666932b0d94178831293271aa426e872893231bec37b86f90e9e19ba4c7c291042d263641884ce9317073c02a49898d561374395498780da0a8c49c498584aa1ab24c1c71f09121c924bec4d90d6d25ce371866307861ca2167c0b907b225f447980e504b213c44c083d7059e0ae420c8972859f0b3c4be80b911e603944c083d704b213c41ec82c10a9201bc0ec80670602103c49e8505099211ba4b9c00d12e5260615182f100d11fe63fc867c92ff08ac34a497d859e0f641d6893311e5216e42d871c92f7091c109493d866e0da41ce48cf92660eb2167c2cf0472251449e80b912f6233c486c28509e1233e48684e91272141c20888ce92f708e44a284e9127a24e427d82c082cf059c0e74979801200524bbc7490b85233e0068009119d1f8e3f185c28e9f05cc3a7493d859e08e40f382b903b20f7c1eb825909e224f24bac72f044a1aea49ec967127a18024b9c7e30c8d0b3e4a382bd0b3e0b3c2784971884a13c24b7c0f70fdd25b6270896b89ba136435244e18d5a138438f4933810a24ca4b4c6e1077a1bfa4b3c33706d20c6a4b2c93f0dad258e0288053054905ae19682ef062d02e605c83d900161de40b54961886e256a4afc155039d05ae0b588f304b213c44a2416b81720f640b5800a87b3048c08d83da82d71de40b5806b07b125762368600926f0f2433143d9801e0f6249ac37b078d0f6649a88f282d702e4009893702d610dc4ad800b01c6048c1ec82a3069a06d4189847d08ce12c24adc1e312af06bc0a2416b926e02e4009831904720c5c02983d70246002c15c81af010225543dd814502d611b44ab49598c9e133a4abc40f07be141c12c84f292ab20744a249538e42221c384495189b21c124a4c91b0e21251647e8944927719ec30c86be926f02e449d832d129210dc49b82a30ef2002c09187790016253608f83b89297181426e86aa8c9b1aa434d83c30c991de60f38778926f24dc4a681231295253e33d87290d2a08f433d87170e8e1ca24a6c3d901ae252e005808103be05124a4c013063208e4028893692871cac4a1870c928f18144a2c9290e55250e2468724928313fc264493f877a1bd247bc8f70dc524f6264840f0a0924ee009831300a20d9449bc9371273048c08d83d8926f003c07383de926b0eb4499c0f501cd24c606880d301f602aa497c4990b6902e605c892d80da24ae03782c2922b166c278480d90be1bfa05cc06f101a1d6c12e80b9086e11a448c48c7886a122c346814b0ce902e620c80b886f7091446340b9901a) (ReplayFast.packedGroup 6 0x36e4b1804d086e036c18982a112c6268c3b884250eb606da155c0671361036e2818269009a0c3c23582ab084e036c35486770e260c6c39040db81b6252c47c496f87b625bc1dc49a380da1e14467c41b07b5109e207842691830c3c235830d052222ae4da82551326229e1de869e8a9b12f4209878507b512f61a9841107ad06de19c81b1038e06da19cc47d0c6e26dc258431b8a9a1aea06dc4d70d35026604c898e809f013c06d81b780ce06da026c4bd0636013419c806d110a0a8c1a6886d09e2166c19b84e90a0e104c46083da8e6322ac2674339897a0c6c026844912da1cc44e384f1119e09a420888a70116215c080834d10da01542de8339039607340e3847108fa18dc0cc822313262684267858109ba1ec44d149c78e6212f418d89bb847226ce20783d68e6325b425e831b009a11bc398830b134f13a448a85069313020c0174731863608e439883d68bd309442f443dd906e1b5a073c0e703620e141ee495f83c20d340c2847d034e26ca0f0c47b03c2120a25ec04d0979246626e86a28ff31cbc26747f1834e1fc40334731887e0c6411c805100a60f7c398800f10811fc60bc8144897b12f44c447d1819a0344124813c8f0b01ac25889608c930f5c1a983ad119e269c2fac06b096112f626b87f085c71c2c47d87148263056c108404d809a0c6c09888c708da0d9418b8857112104c64b68473009a0c6c274858d09e212ec4e7830b112216f4080829f038e11f2058c2b10d2d01364b680b905ee1124058813106da10fc1d48545057a22a446381fd0c920a4402682e309760b9c3e8811707710b8e4b0886300ca02dc044404d86da0a4421f854503fa0af44b680b9097a12ec17382e3048a013225ec36d087e15141d4847d038a263a098c0b112da0bdc22485f5110a0d3411c886d118e1e1425e8479026219243fc83ac826304c43b747f9814a0274148805512be01923c2c96d0bea22141a688c704720bdc224896107b60eb42098649014a02743c2464984aa1aa435086670ff219f4351823d138d17d64ea896d137625b423983370162273c185847d075a215c1a981851366069c0e1800911c6189441d89410aea16ec12a87db0c9222020c2c1b108f902c64b682f7089206141b6843f0752151415e8315118e0cdc4eb806b0bea276c1e984791396246403280890bd202c4128491982aa24624edc8ed00ca03841f089d9824202222fac5050be9275e28285f5137712a44dd45f58bea13220c2c18513ab231c2368365062e274e42b83ac92c3035c070878592c201520c2c473065a06144428239075a106c1ed80f504db1fbc1dc418592da09b424b84ab0f0a12a400581850c4a0b1c2e6857d047e27460b988fa84db25b423989cf06160eb442b835304d9273e11c847a939b095430286aa9397095435486a10cce1fe43518831138f133c3b4c76910dd26ee25589b19296238a136c47d136206c44d981a704da191a4d9c055036e026c03349b1814a027402a8863129616aa42bc3d70e760f7a136c009030a20ec16388770afa09b442b49a787b6233c257808512c3218c03247b991ee1ca23bac8f311221cee08e89328e3b1bf432f83bf877e1b7a34cc699078a1a7a213c337084d130e436831506da0f5a156c6ab055a1af224dc14b0d250c6e1f7843e85a7002407342bd87ca10fa155c6ab0e4e19e435e8233055626c212ec3bd0df1059e0b3849d09361c3a0b3c71109461c6205cc2bd0172059c178873b0f720c6c21b87750ace0fa414684eb0e3a0034261850705a6073c12e841907c1130e0b382bd0e761ee418d843701721dd42b3828d0e3a003417782f10832130a3bac167057a1cec4a2471d83be07640e746338db60f0c32d44c387c2097412c81cf098618ca18dc2bd02ce1cec05c831b0e3a0fbc300473b85e2120c3bc873b04ba0f8409189b28e3b02e44b3831b02ce0bbc17882bd0f721c7425687750572003420c83868eeb159c146877387d2141c275471d8c020c6e0b382f1057a02e418d85450aca0c6c4d380b887b30f14380431b82ce0bc415e80b907b2159c18d8565835a120a18dc3d9057a02e42b383e906da0c6c236816705de0bdc2c6828d08921dcc0ef81d9039e051c2b287090e521c6c33b87130b27164c35d4565924a254421a85650b0e26ec4be86190c2b0ef433743d981720db418d82bd02ce0bc4177896708da0bdc22486150f420f841f5825d00aa1d2c1ec46338526073c2c584bd0ac30e1c00643d984b209741ec842d138d0f6649189210ee625440ec81cf028e10d42b085650eea161c4be871d0c320f6230ac167024625143bc873b095200320b3c2bd01720db431983e507520fbc2a28167118e14044e58437061e26a44b088d105760a040fc81cf04ba06a40bf861504920f1a30ac2eb0332013406486150059258615e80b906da01bc4b0806701ca02241da87e8939702e4319836d02ce231c15e83ef0a8a26a430048c788d211b418a416782ce18cc463830f08e91ee609187b8918f11c40b3c0b90c660fbc2a282bd02ce10dc463828103fa073c4e4c1ad1289271638787470ce9231e05c863307de059c18783e50a0a231c468c77311a20b02463c06f127a162a0b3c0b90c660fbc2a283a9057a0db417b84491152271415c82bb050207f44e48253123a231c0d6856902cd231e49189211086)) (q (ReplayFast.packedGroup 6 0xf441b6875b11520b9c178830112721594490892309b21f9e36483c50df115860d2856085cf0f4412d836d0eb60fbc2a280b905ee112400182e7118e094c02380e507a609d42b281a91242097c13488808eb7096c1f283ef0a8a0f441b680b9086e11a418480030fe60f8407280e304ea06a40a287e702fa1414037875a8fe70f4c02347e783fa21ac0e74741838e120a35cc86b04c517e648783bd0dea1d3437d45938e12164c33b43d184b60db42fc83d10172011c4b646b387a2230c2a245f98d66096c1e781e10bf11ace12d83d106da02e402380028bf3106420d800c898721ac2fc805484b7096c26182f107ad130e12d82f10022130c3a083df110a25c231bc6b30d6e121c35c42bf8c6e0afa3a0c25b09860bc419c89468987130c3a087e68fc71a0c0a5866a8ed313c418287f48e83096c17884c306721d0417f83050bb2270449284d911391d0612d82f107be03743a084c28bf306942fc46c585621aea31bc3bd07821b120c6c1a5031a073a2e3c231046619a2261c25b05e2251419cc885084e0c5e0f0800c84b70c5c00180b90672096c18b8003017207bc19c8003017213c4261425b84b60d94425857b84b60f542068267035a06cc02a8101004a27644cc44c38986155c012c0250b55149e29d84c387aa098212dc3df04b6120a19cc317000602e41eb83db11760d941a981ad0986231c12f81ad01c61d840e683388987130c1738317000622ec0d683db01c60f5c1a980b905ee112412f87610502073429387d50fae002a293c5bb0b3215f42c88575131a052c3b444c3862e000c1eb835307b6038c45d81ad08fa18dc21b87e30ec2199c2e1806713550c5e41188010af6000c05c84c310a60f7c44289450a4e11b418b84f10b8e096c25d84c1137a05e40f44527928a000c261885307be03742bd82e7089211cc27882f7051a0a1402a830b0f72149c4c685810f5a1364382868d0fe619d2261c823000620042bd825305ce02e417b84490986206c23681a904be09a414689211103254448e848b0ee11f9e20789168af7000c1738449086e2004007882308d2119c01e89450b1a17642788269051a0a3c2d7881b1192265405583df04b605140b6824b01aa25cc29388430b0e04a43a9857b0fce18ca41dc3c30cc51d6e49e875a9047000c4a2891709e20a34207881b87ae0f6c1b280dd00a92006001898b10a6155c2d284d90b551d063a080548fc7000c3a088ba8f0b1d844bb47718e361c1434686750296012a333c1a90289172632286070e1a19ec0868694831b06340f4449b893619e22bdc2b10d6910360da826685cf000c05c82e7081a0db41d48545030306f40c089a489a709fc1bd440d80060b9c05c87bb0fb60eb4052809d081a134c2bd830b078d15ee0de805504be06a40d687e289a70c3c1e3440d85ce000c3dd80b9075a1034269886d1365134e1d680a5061606f402a89c904bd103604e80a5062206f402a825f035a06a42e184d30b490b9e00180b905ce0db421f857b037a119c13080e508190b9e00187bb01720b9c2ab866712aa17223adc00b0eb61f5c0eb84c88eb7255c0054667800602e417389b28c932074034853b88f6078425844478dc20f04367440d886e11ac18681bd134a097c13084af035a06a42dd85750b4a1644497801485cf0d9411c81bd086e097c13089a501ca12bc0d681a913010b4e24e8446815301b4499404d83c2109c400401f91161bea001c04d086e007c4cd83ef0af60cb4235846713260fa41f78003010726d412a88a680070fa41fa856707de0db4001829b0a0e263c10882450152020c1dc841908360f3c00481e112d90aae268872684a3137434a424f82e6208a00fc01f12d9039e41880db099e162428b84dd0cce1a5c15881ec803f013400f84e909e20944155846901ce0c44213859b0652093a155c4e909e2094421b84750976206c23e8995038e16bc080889084a30cb418684670b36093e1508506810f0954043884283b71374354410f821e10320e9c3bd0ded007e00f89468363211c39441178e4a1ca438f8717125e19ea06dc4dd0d4d024e0ee81ce810f1dec3e6404f83a61ab200fc093009a021c00f8467086e013a049c04d010e0c4400f8469086e024c4b088ce812701ac0be888508f2233c070814500c9013e213809308fa061402783db075a257c04cc0091339013e02785af034e0b4a049c4ab107613744714087809a007c2338995116211ec24184a9110a06c200fc0db009a10dc00f80e70622109c4d1808700120eb40f0809b12be015423c81db039d021e32482aa803f109c05c804d086e036c23582510a7614041868117010e0ed4173800903c20f54044869900aa026404980fb049e007a34cc1a70bf307cc0e742e78c9216442d5854b0b7615d41198880822f01b40358785096217e4173811707b514ee20784bd010f021c026425184a2109e1a9853a84a30134186846b084e268c06d8437139a084410b8251013e025402a89b1034e0ce2043c30d13460cb421b83db0772021c017864983620ce2213c503084d005e1a98016884b1a5411d86be836f095434c899281b7013421b80db01ce0c442128649078e0eb44d18419012e06da212c4bd06520a8218dc22b0e61039e4ca8313116211ec24181e100a2003c073806d0961036e06d804d065a2304150c40f12dd) (q (ReplayFast.packedGroup 6 0x1b4445683d88107005c0ed800304b211d421e8087002e020c0a9815d1082159c1a684f109d22454283834d00aa03dc2b387948107000c12c8475087a021c00b844901ce020c14a84be8107008c2ee8483069a24541f7808281cf04a413480e7039a05642de834d108112fe0b0856709e112b61f78003075511d600b896c82531dcc278408784b2000c00b8087025210f4210c16102b2159c42081ed89e20d342de4129802e25aa043c259115a005c23480030892021c21e812909d213ac0e68566810f021c0f64259802e09644c343d5881e0ee21dac22b0d0d0d1e1158680856b08ac3414259802e252a101c3e50fb507b6389871b0cee1a4435482270aaa05cc15a875683d3215426887150d7a127442c417b8d8a1ca208bc54507b500f629f8608802f000c00b803d087a0f4408b81290b3205ec2b384f1051e01541a685570c9105ee0e689a90eb613c2094c4690976217208bc2cf09d102661e086e2807b026439480170006112421e814707a21a5401e815d0ace1494278403d813200f408b4099807a005c001843d02f602640a9815d0ace13a448b84f1051e01540f481ed0b7502660bd871b0e26005c001843d07a200f422484750bba04a448b8567039a055c27587df0a0e02642dd41298cee0f4434883e909d213f409486ba82f7005c001843d07a2051c01e844902f6054c0ae856709d2245c2788269051e01540f483d503db103c3b041e989860d2421088b682f7005c001843d07a200f4256844908ea17740bd8157027e159c274891709e213f4134828f1062080c02a84cf072a16241b78517068e07a415484d912fa1c640f6867482f710f41e885dd02ce058c0e684f109d61f7c1f48507013200542c885b50ae902662ee8163039a1f7c0bd809905760ae4006403d807a005c2ec872908ce211a01ec017000610f41e8858d08d2112401e87130e3619dc35d8691025322640b9856b0aa900f62348003002e10f41e885dd0bb21634233803d0892149c0078157027e159c27484f1097e12ec2608269051e01541b7834703d20aa412c83db076a092c1d58931025225620f4c26703d2038c005452788d2005c001843d07a217642338163039a13c41f782be87a31eec0b085668133058c0e685dd04bd005e0018099128a15e42cb857b0b3216ac1e880170a4e1de409188e28b2f165c00b85270ef2048c1634579903a06d42bc834d06a611f40ab8055096203743bc840c8b2f16641e885ba8af7251404c80030af610f40b081590b32165c00b853b069a0f3c0de8055070e24122cbc59907a222ec324806900ca019c1a78545069a241c204457b928a02642cb80170a4e1de409183f08a4f005c29d8355079e0d342bd85268b2f251404c8003089217c42c3875310aa134438a849d088605b42cc83d10c92170c1a68353036a165c0a245f1813211244a280030b320f4421e827502a6210a2cbc15708fa22ec02a84b10ef2165a1e8c0e506521d841f089a90ef20d341a9805507a200222ccc35505ea11ec1c1853a8af320740da814506a611f40f284b08ac30c8c17a44c387b60f5c06e834900a90f560258598865303943b088c304c20f842a2834f020a0d9c2044321869e10aa0bdc32100d102660018469128a0cdc1d1809911c6106c19b83a311c6038c0bd843d02c205641ed83e1069a0d5402a804707a216aa0bdc3370746238c0718329081a05ea194c2a9129d05ee21e85dd02f6058a04cc329128a119c234800307aa10f40ac841b07460cdc0068098886f091446543d587460cdc2f8848307aa0fc4091826687e313443234329928a0e8c19b846900060ca416380e307e210f40b0815907b60f844088545069a0d5402384090b760f4608f83d087e30cdc1d182c7087a038c2ee848307e20d3445d85dd07e20154082826487e3073413242c780120b1a194c94508ce000c194843d02c222ec2a2834f057d0f460818088865325142338469000617c419b874b08fa0ca41dc88ff11e10e8e25588da870f1de42bc434f87ce26fa19bc353095211ea120c2410cc10c4e00182e787ca0eaa149c34f001909b602987f684b7098413281df037107c638a86790e4e1af44858692831b0734153417b839a098a05cc00d01c60f82001c2e7000608e412d836d07a205ec1fa88a912720b9c001823904b60db418c83d102f60f842b38967115202e4146856501c609b423884ad070e00340f8818c84db0b9c001823904b60db418c83d102f60f840718567051a259c45480b904da13aa086c5ff0c7a1c4c33b810d0e1109b625d856104bd05ee12d836d05ce000c1e887a107d608e445487f3127103e615a804e800705ec00182f107a2096c17783e101f209b20bdc293086e0b9c1e8825b06da02e43f9856707ea0fa414684eb0a0e130c189832d066e1d6c25683f10fd211ac181843704ea05ec3334313932a0c4c1d1856505de12b41f0838701c600323f9c25b06da02e43f9805501ba011a1f8c3f1070d1fce05c87f304b50a4e21b82e707a2096c1b68467132a0c4c17783e101f2038c02a8801051a13ac25f84bb0ac20a4a400c2e704b60db4233899507a20f8407c80550aca25123fac1ad0e950b9e12d83ef01720b9c3fa846f0602000c300875b0a891fd612d83ef0a8a02e418480030fe725143adc56507e30f4c46142e784b60f941f7854507e2) (ReplayFast.packedGroup 6 0x11cc000867b000e1c5c3948449004205bc11f826f0d2a248411e820d099e21ac2c380030ea60acc20c841b074509be38084d3126d08fe00380010f7105be0108001002e11cc395800701731044209839b11c607dc19486c08043005c000867b0e56001c38687290d7e24ec11f85810f62000c010870111ee0f2433187330d2a09e42f2402185ce1ee2003c0070b1a0082043c00104aa1c0439483c9010e198a010c001130e00043958007002e0084360876102de203c435817b0b550086000872b000e005c05c86e30a8a1b0414081ad004211d413240b98002001c39480b905020d3c47c40b98002005c39488f90e560e2436040078002001c05c80030756001c00088ad124d02e639483ef07d22492003c001002e1c3438b872b088a1814395826909161c7c394846704de07340e5828700421a5421280070e52112426785810f621cac245871f04de008402983e50a0a1cc4103808b029619ec236847507c20d4c1ce84c9092e12ac47d88e3017205b4333806488eb0f4c07288ed0b55119e39486e308ce1cac245871f101e001e3b085ab000e0612233c72b04d2122c38f802108ce06f41b3881d0f7a16aa233c4490d2a109426785810f620f0410386d1029611b433d444580021cac2228604888f0f043684445802e0004222872b0d8205be3b0880f0b5606d40b744458e561ca449084d70d5a0e240108445030a0e8c2d583530f7911160718925022e0e960d682648747061447185ab03661f7a1c4c34f071206b425484ab11c6038c1324389835a008443187df0b550d8621a877f0aa5077e0ef8260865312ac4a042ab801a22f200dc24302b60662000c01b095a0004236801b05560ca219bc4d90d910ca636f86cd077622b437e43218ace0f3c2b242ab80360004001846d115a144415f401b8556006c19084d11255006e189801a8643000423684d10d9d006e00d82aa85f31fbc31783b8856f06b43ef814f0b7504be0978932830b0cdc00584ab03090ace1aa87ed05e9053e0a781ab039d074e124813705d501ee13a809500f505ee1a6881c821b0d34081805481730ca4401800880430d5419b83a30171006e000846d09a2111a000c0210b1a005c00087130036164c38d401b8042000c000801708e6074c00d83ef09e20ec408084dd00aa0a34354401b8042163400081db0002008400b84730006074c00d869104a6139433b88990e12052c35d86df0e2605ec08681730c1214f43d883a50415006e2de81bf09d6159c25d81ad10c61d2c00d42ad81ca0ca43cb8267083606cc0044259903a07bc1a6886a80430004155401b8fbe16ea000c01b002e11cc0108001041a0ab41f788ad037e21a412c42ad802e006c09a426f8a8a22ea120c3550ac1006e00084ad003609ba0a4c3c90cb1006e01080010626000c00b8473041a12d42248149058a252c26e84d10b82190433c801b0d26126c11e84cf0b021eb43d8886f029a082c103836101e201c200dc7330482006a0b2c86b02c9052623b84d104f6170432086790d7a09dc349849b029109de399885e841b0d341cb830b07da0dba094c07500ee0b32000c0010db204a41374001802e00842398001041a1b5c456893e84b30954350420d915a0adc456800303a6139423b84b509ba0ab431185a70d36083434187e30566052611f86190b021eb43d88207029221bc13b83610ae508362de81bf1052159c25d81ad09020f4c13241d3869a0e5c1f9836e837f16f42784001802e000409ac4d10e150006000825c8037006c154874680030964119840f0001006e148801b0e7d000600b8449099e161c3cc802108e608340008449099e161c3a9839b037e134409a86bc82cb098400dc25f01ba074a000c76d0892133c16285870ea606ec2c087ad00360e6c0df8477096a1344000869302ca1d1a15bc6150cd50ace2c686ae855b0ef413dc4dd117d09be2688714837f000c0df425d89a219e212cc4d112d104d62248135092e16120b2c2a9055a06f412f81ef04c206b40b284af042d083603b8073089206260b98188826b0e6c27f88af00aa04d419041d3835a01520dfc34d07ce0dba0ddc02b005211120b7c1ef066e0e8c132811b0015054e1a6836e8043008426c815300061ccc32d82e707921be20a9c6db128a22b412e4063838a018a094c8ad03a5021e001873280fb13fc09b878c8043005c25a8449010e139426c86350bee16e4382870f0d1a19d40a5823d099e000c2c087ad0f6210d409483610db6000435b84fb004206ec137856700fa1a92010c23d092a15c41c48091041500060a5823d099e16043d6843506c2161c3a987990042162428b87b1000212940a982b3037e12542b885470711054e11e805d0ade053424a4001829608f426785810f5a10d417c85870ea61ec40b781490a3a0004105412987de0ec4278808b041903ce0798138810f005c04387150e1619e442d8693047a2742043c0170892021c33a868d047a133c2c387530b021eb438284930e1e16e42fb86350ee2271413d8585056e1294253408791ba210c2c387530946122c2c2867081070c8c01940178106096400180870b3e13f423a8017087a10844c2815d02a6159c42080e7869a2452043c0830e521c5c12c80030d7e021c3928475002e10f4356814708421a541b987650a31026604c86d0810f020c394825908ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab413589a0810f1c9435f871707d2000c0a981bf0d2a0dcc2c485170afe1d0c2c087b1084a0b9c371841f0e1a171432280bb009a1ab4138814d091e1434295850f0ff604240954021802e0004237800700421c2404386f501b6000c1de83ab0dad036e1f7816e810f021c4a840b789fa0fa4001815311c9021e26e86a1009b0fa4001815310d1008600080210e42221c02680070002000c06d808707de0ec448b8915069a215a043c0870042197c02683bf0df9013600383e90042000400b846f0006054c11f84f08043021c0008003004202dc07983ab004b0094026865281e70b9c0a484870c6502de0008021010e001c1f783e9056620dc1e1804d877a195a012c3c907861b52010c007010e008432c802500060eac1e186d8804b0fa401240218042001c00080b7122a0d3402640b7802e000423780070042021c28f80030482054c207854d07b603cc2148331041901863d983a106f211ea010c00104de001c1f982030b36005c00084710ace07e40a7846f000609041f483f5010e0084224827505660a841568061066a065c1dc89390d3202dc1a985be855b133c115887b0d0d0a860d687de84df10641e7853a8407000400383ef07d2141c167808709ba1932043c001010e1c84101888683bb07740a1817e8407005c000846f010e11c40038203049200dc001826f055a000400b847108de001c1018087000613c4137c24107e6159c2cd81f9056e076a043c017000211c423780070406021c4a482a10dee092401b826f09e20ab6142859b05320d341ef88570fde0342137c3ef123d021e0038203010e09bc00182a10e9a0c4c1d582ac86270fbc156c3bd106d09be00b800108de001c101826f0b360fcc1a6800306de0e3429d426f84de005c0008471000e080c1f783f30ace0fd40fc814f0006021c00b800108e211bc0038203054200dc01084490482018426782b5077a0ed2030c5870ea61754030831d0f660e841bb83e11272039403440878002001c10182a1010e12b436e42a189fa04dc44d42038002036c30e80010542141c10180db000e01ec26e84e907e6212c24386a48543000406d807b1236005c000846f040611c401080db00f600dc00384870d6e1a341b985870ea6018426e839510961a9206dc007002e000423780db04060a8428381db10960fcc27442a187d2000c0a9823f9096076a101c0010406141c2758006840721e400340db8002036c283820309d2001a06dc017000211bc06d823f0406008400384490006054c42589190ff2161c3a985d5063a0a8206dc23f0406001c00b800108de000c28f81531096036a137c4f1000d0186224849d0006018211fc00709e2080e00383ef0ace0fa411f828d0405096637d8243877a1b7211fc0010ee6001a101c4dd02631a7c1de869a80430004003801708e204c400b800108de00843908007110e080c11f85068043001c00b800108e20084098c2950261024e049817e826313c412182950262159a11fc3e9000613c41f485bd02a70e540a94021800e005c000846f08e2008400380010a0e080e41084e8804311241f4840f07b6008410182e7065a083631583d48043103c1f483db136608e40108149041a2564315858707aa13643a9831d0baa1c3a106c3e903db07b44d94149841a1b72010c3e900421eec4b6413582b6015203dc4d90e31008620783e907b626cc1a685bd00f612bc4bd4007802e00044a18017026a00040108017121221540038312804b052437b4007802e00044848007004208fc42a8449091a1a4c4628017000211c42378909000e008411f8855089209642468715093a00dc2c3857f0ea6163c00185d509ee0c74494894b05520cf412082ad0f6620740124259891a1c54349822b099e161c2bf87530e86175418e826e847f096411f810f062508fe11f82598df6096400183bd0e661b72189c48d10190ace37d82598792197211fc48d12d1043e39987db11d60dea010c017026a000411f80070002005c484846f08e21124268810f04b2133c207802084b31c8c24e857f0b1e000c27b892912960aa412082ad04b225da087c40b000213440038017121211c4224810f099e008611580210d2505e60bc88e6821f00042688723000e005c48484710b0e15fc3a987430baa1ed418e837105661a4c3208603083e0f341ea80ad04e605dc08742b38816008612184dd0d56008429442778ac60662139c22b043908361e1865c83d306d40a240078002005c4848007041a04d40f4823f91b21c420f4c4d10e461af411f869304760dcc2c3857f0ea6163c3a185d5063a07a4137c40b09ea20141dc423f89a21bfc0018276841b001c000801703df242405cc0b912c905be1de86d6817320f44b4848d010f0ef437d40078626103c0008017010e001c00b81350892005c00089090ff2161c2bf87530b1e1d0c42a84d10baa1af4349831d04760f540f480ad09ea0872043c71111b21c0a003c007129501ee0ad824100f6003c47688630fe22532003c017000211c42378503000d00860ad8151069e130c3c240078006180412080070ec210ac1ed88bb097a25dc088828702b609cc4ad81ee800f0fac1f3834f037a056c0d687df1225000600080030a2208fa000c0010e52008423686d107b2103c003402180021cac003801708e605bc35680210172021c493416f802e) (ReplayFast.packedGroup 6 0x110c02384f6805b00b411885cc805b088c005800d001200b42df82330aea08d4115859510ee03443e7801b01460afa018c031001a002c004800104fa189c005800d001209d426d88f480630b1c018800d0016002418983c5055609d447a840f09b6189a018c2c7001600340048033005a0d041a1839b05560ef413a85d10c4a0c3c018404d801600340048033005a112431282c7089a11542288153009a0c4c1a08343061e0e6c2e883bd0555011e23e81ad12060aa4006800b00a20374023890480630aac47182c7083a119c163800d001600242be844d006600c426780db046608ac11a857510ee024c2ca4031858e003400580090afa113417b85810b121eb428b843509b21374221854b07e2051c00580ff058e0034018800906421eec43b822b029615d40ce819f03d605e42e682b111bd05e614282dd09e505ae158821d09ee02b42058389063a0ee20afc36d042e26e41d4840481f304141b682f10e820152058c0210669013e02780f901610546461879d04c104fe35386a10baa1a8a09dc4d909b61baa09ac48f0eb902ce38083c90929020e20a88cc805f07fc31d401f849200dc09f81a08037007c124803701a20b7c04a812d003600bc05983b9064609d2017c01b003e233200dc01b003e00dc12480d101461f3c017881508d611b40f7402f803e0b7c09680370492034404a80b3010600dc124801f05be04b405987cf05ae00bc04940b382a205e40054093803600dc124801f01a2025405185c3012611ac23687488127057c321402f8026107400081d7067e04d200dc01b003e00dc12480d1012a028c16b8219064604ea00dc0370492007c068809501460b5c10c813b052a00bc02a815b003607e4049402f85fe0cf41b584f0803f092401b818b08d6000408780b305ae007c14a8219005e0c8c29682110186056c0c9805505c20bfc0cc816b0679007e00f8363033302d4059818b00020b5c0748249006e0b0c0fa81e30332006c0a88055005e0bfc1a58560858716fc161832504fe09940d681b500aa00bc17f855c86c7062c235895c85af092404f8133098d05ae4b382f506c60dd41ad401f816a02cc1248037003e05ac191833d11de092416b84c70266085216bc249013e030c16b416b805e05440bc85bf064a0cf41c682910421007e05a80b3049200dc00f80c3026605ac2df821505fe00bc0a8817882d701bc297801305fe05fc00d8054803f043c0c5846b02d602d42368249006e131c04f82d705fe26240a881790b7e20ac48483b7077a007a1dbc415072a0cf421f84288433054414a8912831702d40c58249006e028c04f80c3076e262410c832306810ede009815104821f2400583250c8508664c482ff052201540fc821885af0a440438054843302040bf81a0810301bc03581f50342020417042158522086402a418b849200dc109818b03420b5c263418b8492131c1248215031605441098037026e0b6c1db80d08937131430043b7806e05fc03781e5098a0edc1b44337818a0ee2156c783081e0ab419b4499861a117219bc8f704f6042e1de84d90db50426085810904390ab64a282ad093209ec1e2888f066d126644a82ad92a6188420785f907de245c15644958fb6198a22fc3ab061621a2117c22f0cbd054e006815288a714841a74443801a002400585a4871311043bd881284e3038c1c44177894205da09fc271027e05fa0dcc1c5037105de0bb8442888b1114390870708be1b2a222c453088a1b32229c45b08a507ee0fd81ce892700dc066448b806e0672243c24d03350a96152872f0d2111de11582350c950b7e12482de88eb10e421e8449028e11ce3c084ce88cf0f14189446388a21154365445d80aa13c40e6843a82af055c21d40e181c20e22229c4630d8d111622e8708885720c43984423825a205a208c8f3075504f64d28287038a099207fc009001a00b207dc13d01f603fc1d6432980d60ca21e8c2b10d790ca6194826685fb014417e43bf835209921dac82d00a90a4e037806d05260f5a1d1c30d10950e8624585b90bee18d428d439d8b6217bc316851a83bf077c132436986860d041b483a087130f843fe83da844b089410e434989e20d2442543778a42159a1b8c1cd070d0dbe1a983de8673058421d425b837a015406e825a866b155c2d5433187a20cb621e800308750ca646181b883af068c0cf81d702fd0c4e004800d00161672177c4990db50b9e0fc815d04e10b3e01b87d081db003c07642ad87de0ab215ec4530e9d0ade12388e8832f12d40cb42b38fc216a2076c78f01d90ab63ba85108303014c0c0401b83f2006a07cc25301f10a96102897485430bc429c4271849218fa137c4cd0a620e720afc24102be068c0cf81f502fd09060ac843a847f07840b88482841b108c1a2834305de0af2101c06d0be9065e0b384990e3d054e0058978809b0024026414f844e1a420a6c4f107b6073407b8054825714ac09540f384d61cc206dc8130b9902de23e81c70549023e08a811f01a5021e0fc82e0809b002c006857c80430d5419c4017816600ba003c1ad05421d2c2d54001804200043948007000623e428886e28003005c010870d00021c94003846f009a02dc449404d802e008438680010e4a224c010801700021ca4003846f0d7e0fa400182e702a61b8c0df8695084a021c331804d011e)) (q (ReplayFast.packedGroup 6 0x64c039860f00ee016c02c8057008600fc03c80410c460ef41e186290c16036c11b863903131274228802f8aee1ce2005c6450562186c0c980730c1e016c02c8057008600fc0208093073a002c32085a10c721cdc22d85871016062411b400b8082010c02b805900b600fc039860f01260e7432282b10c36002c31483c90c160924246802f0c71002e020804300ae016402d803f00e6183c049839d0c8a0ac430d848d001618e210ac00b0c3d064e10a81930456184a0c9c29303260856118861a8327088c039860f0662187c1e583c10c16188c115861305061f6c0c983f704290cc6039860f045608d4309801b0c15087e10f876e831301dc03c849d097101ce31e823300ae0164020805b007e010c11b863d08ae145402b80590082016c01f8043046e01dc039863d08ae0622174c3c50c510a8618083aa85070f041e58282852718a41de83c90c46043c305417188760a4c19c8439047e05c41b289950b4606fa149c33108410a0e31180a30c15059619a832d0e1902c603283ac800f139430288fd09aa0a4c1418165103a02c4003834e850713541f580dd05060c82003c281000d0a4e149892682cb0d34435805502ca0c3c2b480068527139426a88fd0c0a0594149834d06a621ac1878008852720741ba40b1903a02c213cc2a10755081627e85b683fb07dc27f81370b160ba201cc00100720a4c395403983fa1c942728039069e122438f832d02ae0734003836083fb1ca40fe869506720d3c2a2892483fb1ca413c820503fa0e24371834506ee26121c4c27903fa23e213cc6bf04f20e243718729077a1c0438b8453087619ec0a3845700950e2638b8809068a10ec368867b028e1ca422c804a85270a4c21c41fd87ca1b8c1a784ff03fa13341cd844686ef151421c828108760c240ab81c5015609921a2c5210a890a4e001856702ae0fa41968377067207340e2898504ca02ac18487290dc60c0c223426d84da0a4a187c0e30ebd058e000834480731c94395848d0e561c344c181b1124e1cd4000830f087a024c39583ab0bfa101c029836702c6056401c416386c220740b140398e660eac1d785fd0072019402a832307110ede00b808482cb0ae40f0834d02c903e61db86d101f21cac39487250e02123438683bd0dc61cd400084d4876f0f6439440f981f2141c39e88b30dc503e61db86ad0a0e1ca439287010d2a109442886e307a213ac41382c30e521afc1f885810f6209ac104808b075a0ebc07c85a3038e0d8a1f8c7390e2d0f4627083b78a0e1ca40f1892481af041408080d706aa02121c6c3e501c6104c1ed436189ae1ab2197c01306c505ce19780cc82e310ec11f843905420c34181806f02e20d8a01ac2790e1a1c5c33d844f029618341b0853705ee1e643a981730ca200d418e834087130dac19e437d875a0eac050876886eb061c0584369870e12c21b1c47d09060dfc1ab434b8fae12c20cbc1970e2d04fe2c387530ca2137409f4335889a1c5a190c32103be0f6c1ef837d00110c86071876286370a540ec82108537168c14d85a302c2085c2d18161075210f2189c05309dd0386332869101c2270c34542ef83ce24b20cec32303390bae191830111710b96071873e85bb105420b800885af106c20c800883db19f418d86a881b704dc27f80da829b266c4b686ad103e0fa401182d709e205340f6867c829b0814413814c85af228440f42c7865a1d9c278414d89ba207c4a583e9037e19f435484fd09f21a5c353823b029a1a8422d87370afe163c3a186a302d712740b5414d87d20cb4207814c85831374353896d103e252c1f782c10d3e008c27882c7065a09f445142c787de13c413480230d2e1a8422d889110ae0b5c1a6823b058d0b5e04588570e620d34163c1bf0cf90b0640f894b058225b2161c3ef134d0b061f7841f13a60d344d342ab82ba0ffa0ccc8a307f20284432819902ae025a0bbc205085502ce059872881cb037c194409d889605da032c09d00c9037e06f8064812f025c0324095812a0192055c0e500c9004600880aa81d30044074400f801e03a214bc6d907861962113c3d10e55076617581d905c9013608185a307de02740e2804c83b3076446941878aca15120b9c173044e113c0c340e18cfe0ac434a40a781c20f844c080a681c3004403680e084fb04040e6820f053d09d61d5831110d1093e35b84d90d7d078e3e384e8827704ec38f84df0de505f60f1817c81eb0ff42cd408980da01ac259408581120192002c28b000a099404280f50099087e1ff8297100d08661ff87ba84030b9417581d9040107d625484ab0011019e036806682a711b40a941ef8eaa11f20e0c26504be046c160409b813601920d0c7170d7e19ec12786ac833f06d4132419d86020cea0ccc87f11ad064e05283fb07590096012871c83170aec12f41798576002206bc0d707bd054e2458486806300dc01840ff8146228a078c0270052087a06dc2490f45024e235873480e313a421c836d0b6501a617786dc80cf01bc160406580d2019c0328008809b0a2c44f87d2808f20541b440338416081c07881c100e100c61cd846d068500b61ff84f2802b13f4279400d83fe11b4265400b83fe13fc3d74009858e00b40058009001a00c400a804d04ea102c31288e309621274006800b0012133c2bf84dd09b613642c7854b0a46) (ReplayFast.packedGroup 6 0x91401e804705220164031807500e6016c03b800900ae266a03bc10f083209b421b407380b200f4023829100c6043c122801304820c6419d8073133501d605a841b077101ce187805705ae00241c887be80c7266c1878062808f00f402c801b048a014c0238501040209fc4cd405b812a005c067404780a609140008397133609fc187805700c60b5c19d836d103500f602c803d003604b4023800100e6016c18e832300ea02541208673099e161c3a98651030a13743e64075848a267c0968325001207dc0008245072e01da02dc00100e604b4122805b03ee01d41cb8343019601de26682db042501d6099810f048a0a4420480550426032c1a083390472215a039c12d00c601cc02dc2d700120e4402d407384fe091415c81df04be06940d981af04b6084c05580cb067d018e13f8323064a002415c81df04be06bc055405b877200040648342808f091402c8047021e000405c8213105a0a42023c10f0196030c000805b008e0c8c04a82410171016e00083b90f7e0c8c0b1809504821e8202cc03d0036091414a805b0b1a016429680cb0186000403a83b904220c743bb84bf05aa018c339825f00e501d61d9804680b309142968295007a01642788295048a084400d84bf0ace07240aa82e1012a0aa419183b90ce602b4267857f0e86087202cc58d052a139412282ad05ae01642b383cf03e60c1c170405b852a13b402d4073827e133a02dc01b021e0a5412284f10a5a084404f840506d60db41b3805b0a7604ea02dc32506760cf406288cd08e205643db809480b30a5427840578572097c0ea82e0807b08cc01e4043872a0f9c2144041826e0914108821302c2056404a843705fe0c8c1ca82f506ce10a201ec01b0cf6006c087866b077a19bc014825c80570e6c21681fd05b900a609b801b048a13f410f831a804f17cc2ff86070052009c01585fb00b2010c2b6822b046208cc11a85430ba6176c2e785cb0442006c2eb85df09a60f042f1402b8056172c11a803d0b9e115c039403d846a01042f7807308aa177c23487350786178a015c03d0bd600ac11582310466174c2ed85cf003601da015c029005620942f783bd078a178c40485de807b00f402b8449089a17bc03884d10c05015e01e8029004e016c2a085870442175c2678223045608c411985d30bb6173c13f8788808300ac0148824807b00a401385ff0082174c03a80f1007a17bc303805900ae15b42a182330b9e11fc11085d6807b01d402085d30bfe02dc078807509fa00f2078c0750082174c2ff85fb09fe02de2f583bd0792178c08785ca80ef0f142ef40758bb617fc014802b00ea08c441240758bb617fc11885ef0bfe01042e980750892115c3c585ce80eb17fc039c4cf0b0e016e3a981ba8083181c2ff822b00810166014802b08a20b4a020c0410bb6015c2fd84ff0bd601642bf874301e1016601580290bfe20942f784cf077a0f1422485e30e6a177a02bc5ff008700a40158451093a21f439c4041808217ac01580290bfe08ec41285ef01e214f42a187b10b12204c1b984490bf613e421d8603028e1832020c02b005217fc11d88250bde0b1420f850501e214f43d884db077a179c2f183ef058d00fe23e81b5016d00f62468602805f1df40ae85a2803f01ac0e0400d89f613ac14286a90b1a138c377400b8c7a0104021805700b2016c01f800d073a002c22686308017007c31c8193099e19142c4851700ea186c2bf8743001600bc0898640805f0104021805700b2016c01f800d073a00bc1d0400b801605b40c9803c805f064c267857f0e86002c0b6802f007b185c3088644805f0104021805700b2016c01f800d073a064c005816d046e23ec24b87d511b605fa00fc193099e161c3a986310082010c02b805900b600fc006839d001605b43da8644801b064c02d805900ae010c01f8041001a18e411b84510e72161c40588a5093a1912006c645001a186c039860f08d2007c3c58612801b191403b800d0c4601cc307846909fe07fc1cc802f0b361f02006c07700e6183c234800b07820f0c30f860b001a186c3cf86130c8a007e005816d00ea0ac401e8550801b07fc00681e5003d01de31480730c1e11a41de8623078a1cd430f4075832601dc03a82b1059901e60ff82828017191400584dd0c2d002e02d805900ae010c01f80410016188c1de8629046e191403c81890c71002e00582a900b6016402b8043007e010411b82150c360a4c30f845502510a4e039860f00b6016402b8043007e0104049839d089a04a60c98128842b015c02c804100b600fc0218237001601cc30782b90576002432280790c720a4c3148415072610b430583cb04290a4e039860f03fe0f141e4861f0c160a0e124863a8017064c03b805b00b2015c0218075007e010400582370c8a01e431c82930aa20b3430d82830c461684017428380ea01dc0c9864505261544166861b077a0a0c3144293852601cc307864500f218e423681930a26133c226862d0e6a188c1de8629031317640174079832601dc03c81888527187c174861f0326016c02c8057008600fc0208645046e1154141861b0253204c3d581288507008c017c4d10c81002e0c980730c1e01dc02d805900ae010c01f807900821914158861b0506002c30f83c5079618a430580db046e18e4231849d005d0a0e32282b10c36))) (q (q (ReplayFast.packedGroup 6 0x26e1e9847b1336031405583d301c60c5c4cd80c501560f4c06e8383013503161e9881d1335026e2f0836d0aca015203ac72b018a1c942d086bf0cc61ca411880cb0e1a039c34a80ef0b021ec406f808b00ea082c104867b028e09a43e184f10b46026c09d40ef8e520cd426740df8e560ebc06287250e52176438080df0602211206fc72b0cc60eb404a83af05ee100c20080c50e4a039c06585d904a6005c18a808501be1c5c16785c881cf032c38685d90b421ca43ed8733051603941f782f702be1f6449d81470b021eb421a40cb8e521764380880910890316331872b0e5212d4065869512fe031438680e70e0203e4142883f011613c41d4847481cf228c0cc83f90116112406140cb89a603fc07c40c58d2a1ca422d8431096a198c39580c507f203e402388e0818b1ca41d6808b01871fac39840bd828206e205cc38506f210a2053c105054d026e14681ad03f502462d1809a8113039c1d6405b8dde02f437280c30d620244378805b0d0a20d411d80ef0d3a160409d83bd078a0f2405386d30d8619540f180890a0e20243738759029619b423682eb012e005c2498085022203ea02dc6ef01721bbc05e86e50196024437880c50b461004201805b0276060409e81ad023603a41b140c58dde02f437287db018903461d88311037d029e05e86e50dde0f1436183bd0da6034405340ef8dde030c358823b017a1b941de84cf0da60f1406886c3014f19b401780a681cb028c4bd40cb81460312061c6ef017a1b9442780910de204ec2d086ef018602f43728047018902e605e80b90da5030e05e86e50dde030c00d80c4818702f4061409588060252044c4d501960224241847d06fe09e2065c1b500b502f607280cb0dd1027e0ad8218805715fc3a182250b12145c2c087b104d2212c1658209013e0d7405e80ef00550396376809101ca1bc2065c0cb0de61bbc358823101db1ce42bf87430b1e02da04dc2a1013502c615080b081cf0df404b40e5906a176434e40d783ce048c1c2800881a70ae40bc40d190e61bba065c09100461bc2064c3f7135e0eaa063c791016103161e4865481871b9442486ee81730ef437240b788a205aa053c6e7089a1ba204dc3ab075a0c2c04d8054813f162428b857f0e860abc08482ca8123139426a402b805604aa046c84b010f13c4155843a8023004400b403d871600f42ac40738f2e0022014c08d012200a2030c061052a081449a4005852a08142db85a10f86245c2d181ad03220014168804d0a59018610285a1008e0f1a02dc8351099011e2db820500b601cc2d1840107de139c0308047036d01860d685650ffe0d8c1a8836880b716dc1028087122e0a142d1840107de02240d6805b012e005c12f82d505a2033a02dc301064602e41d7806100b60cdc19e4087816e029c4264073840a13c41d6891704d2022c04f804704aa07b2023c2490b6e011c27883ab075a0b642cd830506220d9404b8483047e050c237819a808f092405382050b6e100c2d184010112139c0fc80470752025c05c8073001210743bc81e1010e206406183b880e702d4211812300e60ee205cc3271065011e0fc8249075e011c07583b706120bc4241823f08de07740cd40b784a6029c10280b7049200dc05c84f10b06166a05cc4010112018405c83af01a20c0400b40b9812e0c8c0e840b7840a0952053c3ef01ce274a04fc4490e5a081421d843906220c242cd82c306c613c40e285a2812b10042d183ef109603b41df40898802168c1f781ab065d01d611e807480ef1134398407588c2052c239404182220464069400b8082002a039c2f3064e14ea00ac59b0029018e091838080b7235420e402f88d600bc4334035820213c2009c0170199000e13e843c800300d400083ef06922212000c05b00260e3400180e300d6141416b81170112000403182650386126a031c05b0006004c1c680e300d60b5c0008089022e14140e5849a80b700d41aa81871109004e01a801301c60aec172805b0836018c09680a680db1c6c115868c80c70aec17280e308360f6c1f686b9022e070c02d806d07c20a8c14080350026049417080a7018e0eba02dc2bb006a038c1aa888510c215140d686b880b3033c066818f049500d6071805b07b60fbc001811711860aec02c81ad003e072c0e6838d023e0fb4036850508fa125c01a814502da00041a5817d099a09bc1dc83330346088c02e84d105c61c9a02ec7290e1a23ec38b403580b2038c02d8117035a0f6c46182bb003e11f41f78003050e072c0e682a900d62344000817f0406054c07081f109a200d435f405b80b2048c09086b300b6221202cc06d04e2048c35980e30821000e071800300b2230c1338545022e2214090805b01ca0504196405b81c60984461834d081a035c02a405980b21d2c01081ad0a890166009800301c60ca2001c059075e038c0918117023e000c184815701090166071812307b60ea4000843880af02ac1ef4043905e053c33b4029808600a2022c1ad070e0702005c00b0269009e013800b05f500ce00580328087009c28440418016009c02e403d80160112015c00b0a1900a6005850a8037091401e802b005204dc087801b00ae103c00080430522010403183d50426084406281d9068208344dd4057807a00a426a4047825a02d4067403d807a016426a403d8002) (ReplayFast.packedGroup 6 0xfe422288a30116030c34740178006001e1fc88a301ae220c0824003800e16f420087db000e16f406083c7000e16f40608007002e1ea42de840100060a7414580531145005e003828b12d9001e0138041000e028c10b88b309e20fe407885a3080610042838155075e01ac1808017010a047407583b9022205ca013c4f101e20fe4028875109b624da003c00709ca013405d80e5004e016407884db0e1a01d40d0874501dd01663ed804d809a009c02f80590b45017e1d6804d8082017c27880f100c625b41d480f10182025402687c500ca11b4191819d0722044c17a406389b603e202fc0a500820fe43e088970162238426d805e803f06a41df801f001d017e1fc83ab0182015406b80a9077e043431580830545010627885a3008222cc14d8401080603c41fc850700c6028c035873310da08fc02f406b832206b4065801f00ce03a40878042808313c414d84010806168c078806301461ccc18a896d134a0104065406389e20fe41e34059842e055410b815b0bd1000e2de828b0622000c1d8405384fa0eac063886d08f60d2c101813901710146394805109b603c2028c7bb03b5009e14d81bf004e13c40288053041e16ba021c1f50901010603580e8800f001c15b80358232171c35d403180aa168c01a83ac805b00c43ea80aa80230a940168011001a0002018c0cd08f500b600082a500e6166c2788011054a023c0318059054a01cc021808f006200b4111807d008601cc07f8055054a088c0478031006e07e4040809b00820a94008806d132601bc0f78008805f07bc017406f81fe0154037802e80fb0454099807c81030a94039859b0086023c0188223018a015409984f100fb040c263406d89b201b2039c07d054a01cc04780430062088c02880c101020b6c278409b83ba09da040c0370fba0b7a03ec05909b6039a039c0730022264a039c793054900b627e802d01ea14d41ca859a8063004400080310dfa008c15240318022000401886df011e0a94031c0470f0500c60088122805f06b42b280d301f61ae2010c285002b03c4278401180220054115869509a21a4a00ac2a50b4208ac04782a50042026c1e28687026e13f41fc83ab085e0052010c08f008608ac152802f008e1a3a008c0430456023c152822300e6008434983c101360ef434381371072131c008810300a20052010c08f054a08ac0318687026e010c272803100e6088c1e0809b1072131c0088689004201f4040403180e608ac2af807300620f0404d408f88ee04c43484081806e0b7c04780d5001200440808080811f02d416f407d806e11ac1c784c7102a0bb2016c4fd03a607e4016407980720432024c2990769010605a812d011e010406f8124802301240084063877a01ca018c47700860a9406d807d0062018c03c413d81e2245a09dc1970e4904d606887ba826308a432f412b89d213ac073884a8253028c01340bd81fe039c02a406b80d602f400f40cf81be033c004412789f613ac27480e70b35048e1dd86cc823b04740754121875a02a608f80a90755047e086873b00b502a642982a30152041208dc439087a11ac2ee40db88ee036c0214119846208b433b411786be12e208ac3cd0809003e1e6800e81d30f340744113879a0d6a087c3cd06ad03ae1e680ea80b70f7c02d410d87ae016a082c3db00b502ae055805a81ff0fd402d40fb87a6016a06ec0dd00b5038e071805a81e30fbc02d40e787e6016a06fc41b00b5035e207805a81a30fa402d40cf8832016a066c35500b500e61a6805a805300e44c840278536034200cc0190051007e0c5801e803b007401340cb80a604f2062c46b05cd03062008582817f0cd439440a782621aa204dc3470d9901ce15a86de80bb1f9c38d405992fe1ca202bc89d0e3500fe21287288073119437e402188da11ac34440078c9e08bc35d4001928a13544cd8001000e02ac0da847d0002266c00380ab01c6037404d817b084e015400483710fad001e000809b004100064cd800106aa1e1c06583df09a21ca43fa854511ed00064cd800103be0984132819f035a0c840398123023e0f840868084800300044cd8007120206f2003c99b00021f544cd8001007e134400382fd00ae00e41b789ad09a21a5435f872904d21ffc02a8101010a02b409080090366099c15482250a7a150c3d88589040e265c0a38164807300fc26886951336001c02b872904d2029c01c805d11861c3404582a9066a021426780ad0afe1d0c1394057807e13443948057000e109202bc03f09a21ca44cd827f04621afa01fc727017e1af411880bf0002266c02c8287037a0a241a6803f00ad02fe000899b050221ac1a6848500af031402b40598d7a1a4c13480011336089c02c87d5017e021405682250a7e154416580c1002e198205fc72713361cc410485330f621d0c2a7821b04e60b24165816d015a060c09380bf0cf2198406780cd032a07a4042405982a2095c23e40019336125c06f834d06a611e413382650ef20aa406982ef01ae09a40de80090002045415283db020a029c0c681cb00b20214045805d09a21c9c37083c10d9e12c40bf815303e1017639480390d2a1c3419a873080b30a944cd80490cce05b402c84d10072017202cc7270dc20f0c02c866081bf0f844cd80d704ce06cc16b40cb93360d541ef8565018b1c9c1a7854512d1)) (q (ReplayFast.packedGroup 6 0x2400e82be804b002c26d8021003a007c00488ab00060afc062846b0049007626d80f100160074004813d024100760788003003a13c42cd831100722222013c5870ea600a2012c0bd009213c200ec00301260182005c003003e002c00d8009057e000c14a837a8017002c4b580090016007400b801e8017002c03d801f0012000c015800b003e002437d8003008e090a005c00b0012244401283bd07b9002e00f8009000600ac005801f00121bd40b78017808e000a005c01f0012000c0168009003e009c017800309b6005c1de800a805f1cdc2c087b104a6000c16284e50b5a19bc01786870296123c019402f8056000a016c0110057006c00282be804f000c01383bd004a0362013c00904f5009626d8016803f002400f80248043008400180ff01ce01540d6802e80432434001401f80120f1c26d80f108be0b0200bc0210005004e004891680171b6443884dd0b6a1a6c06c866a8013008c00140078db219ac36e80690b69000e004800309b61ca2001c0070006249426d80098012264c0018009000e002c26e89248017001c00180a680130024009801f0026002400b800b004e1de43d240279096098c0d6802709e1002e00b884b074a002a00fc0e7003d002e0058105004f03fc02a401d89ba029a00cc4db1249004e3c180070006249400980030215004e003876a8017039c03c4009800e141c00180f909b6137409580a6800f001c004800b0bb2003e27186ac8017001c26d800981a21e6a003c0070e5200f43c180078016013c00380310e2e270c33d4007801e002c0038009000611ac3e58087087601c421c8269104e139c13e81470606117407e80130c9a052414b845100960942009c0370025003e00380090016003c0b8844908d600d4267857f0e8600c40d0400f92da002e0048007003a010400582030a920064016800f09e206441ff400f90960a3c1868313001e103200ec00700120074008879f0069007601d802b0076059c03d801d004d00ee004800708d600ec38f84df01a2035c08280dd093210e201dc24f00f60076076801c80571c9438b867b027616d2013c6b50b6a19a200ec4d90e1d0066235882d0119002e3ff847d07fe046c1d184f08013002402887288013010c004800b0d7e0a9426d8026801708c4004c0090d7e010c26e803f0d2d0026004800b0d5a1cb4267857f0e86161c3a987e5015a006438b8441063a0ee427180d680331cb4267800900161ab402785890a2e0114029400b80620026026870d0e2e010c00186e30b8a001c39684cf0afe1d0c2c38753101616043d887ad00a60cac20f809d00b216140ba84910cf6015c34a8547003200ec00581eb020e0abc10e802b015a02bc041801d001210d40d98147039e0ffc2784019899e161c3a9844102ea16043d8855b063e123c00c820b041210cc13483e3074d015e00180570dc50166026870d00861cb426785870ea6014c38b809d0b8a162428b857f0e8616043d8849f00b2002c15781090f4d016600186e30a8e010434a40578516027c10882471075014e39280518062013601f8042808b138c06884b68077045c01d404392da2384021872d0f0618dc15284cf0afe163c3a1807b09b202dc387404389b604d201fc4db0059001e01f8729000e136c26e802d0d51010614587bb008a0ffa01fc003007e0262013c0d1004e00e40df403f800e00f626e84db005a053201dc03d097100c626e814c805b034401d8026800f001c3c1402781ae034408640078006015c00184d90131000e001872903b6001c013800300821ca2013c7830007009c0168809000e000c26d88468007000c01f80f1005a13c4413804301be033c4b681f508fa069c0184043820a043407b82f8807f009c01688090086211426d803e808700fc0038750807f009c0788274805b001c01385070566078c4b64027804e00b43868003007e1a5435686bf04d603bc2c087b10412022c1d684e301e100b6016802703b500b626d8003054a009c07883ad0116137433e86a109e21a8c1348076804f001c27280270059010626d8040804f136c01380f108bd010607881e30a0e13c400f884a804f001c0d884db004e03c41d683ab10da047a013c00709ca00b426d800709ca009c016c729111a01d2013c00701e2009c06f80cf005a03c40f181b30a0e010c01dc03910d100b600384d900b9007e01c805b002f00b407181f4800f1ea400b8007003e0fe41d683ab0602025c05080c100aa117c0d5848308fa07bc08780d7020a080c499401f800e0fe41d6801707560c0404b80a10182007c01d8120803f015442581a9003e097c06b806706b2043200bc7a9000e0fe400183ad0756028402084f1002e209c14f81c7009a219424181ef021e0e7c06b8429025e0412026c86d090501064b683f9000e02ec272827500ea136c06b802790ea043200bc3f909e2212c04481b50191001e00b800307f2001c39488a3004e076a003c017000600441fc88a310ce001c045802709b61a5435f870d0d5a02fc079403b90ce136c470402789e20404146807f0121005e3d48003002e1ca426d8006802f0fe400b802711460eac01d84f110ca0c440808055038e120c0f7810e8077022c01d8003049a11142788269020201fc0b4846f03ae05dc070402787f2009c1d583110082212c4b6404187f213c2013c0030022) (q (ReplayFast.packedGroup 3 0x1400185a1000a00640938002800f001439484db0042076a002c0050012001c4924005800a002c0048007053602ca002c00700122494001800b052a0054003870d002219ec11988b50b0e1d4c392800b00061c5c15e871f000a003a008c0070012249400380090e0224dc15b800b801602ec003800909ca249400880751309004600380090e02004404988448023001c470800b000e002400b89248017001c331800700122232003c00b003e001c09480090006006c15f4007803a002412c8011003a004c01283bd000d004600980250022002433780270bd9004e012896b09b6007c001800b0052031405e80128053) (ReplayFast.packedGroup 0 0x8003004600140018009001a001a004c783000b))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h61 h64 h107 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1212,Z2372,(R Z3974 u124 124)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1509,(R (R Z2750 u118 118) u125 125),Z4051⟩,⟨(R u70 Z676 70),Z1721,(R (R Z3311 u124 124) u127 127),(R Z4146 u127 127)⟩,⟨Z951,(R u71 Z2002 71),Z3859,Z951⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2469,Z3992⟩,⟨Z460,Z1529,Z2813,Z4083⟩,⟨(R u71 Z730 71),Z1773,Z3378,(R Z4162 u124 124)⟩,⟨Z1002,Z2061,Z3912,Z1002⟩⟩,⟨⟨(R u6 Z256 6),Z1395,(R (R Z2615 u49 49) u59 59),Z4011⟩,⟨(R u44 Z540 44),(R (R Z1585 u91 91) u127 127),Z2903,Z4102⟩,⟨(R u65 Z824 65),(R Z1849 u108 108),Z3577,(R u65 Z824 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u44 Z2237 44),Z3935,(R u54 (R u6 Z1077 6) 54)⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1477 u89 89) u125 125),Z2662,Z4030⟩,⟨Z619,Z1634,(R u61 (R u57 Z3123 57) 61),Z4121⟩,⟨Z889,(R u54 (R u6 Z1924 6) 54),Z3775,Z889⟩,⟨(R u71 Z1152 71),(R (R Z2328 u105 105) u125 125),Z3956,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1292 u25 25) u58 58),Z2381,(R Z3978 u127 127)⟩,⟨(R (R Z417 u89 89) u105 105),Z1513,(R u54 Z2755 54),Z4056⟩,⟨(R u7 Z691 7),Z1727,Z3317,(R Z4150 u124 124)⟩,⟨Z976,Z2011,Z3864,Z976⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u27 Z1378 27),(R Z2483 u108 108),Z3999⟩,⟨Z469,Z1534,Z2835,(R Z4087 u124 124)⟩,⟨Z758,(R Z1795 u115 115),Z3390,(R (R Z4166 u124 124) u127 127)⟩,⟨Z1035,Z2161,Z3918,Z1035⟩⟩,⟨⟨(R u70 Z272 70),Z1418,Z2647,Z4015⟩,⟨Z558,(R Z1609 u64 64),(R Z2909 u118 118),Z4108⟩,⟨Z856,Z1883,Z3603,Z856⟩,⟨(R u70 Z1095 70),(R u44 Z2242 44),Z3942,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z310 71),Z1481,Z2686,Z4035⟩,⟨(R Z628 u69 69),Z1638,(R (R (R Z3205 u118 118) u122 122) u125 125),(R Z4134 u115 115)⟩,⟨Z896,(R u70 Z1944 70),Z3784,Z896⟩,⟨Z1158,Z2358,Z3962,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1317 u89 89) u122 122),Z2410,Z3982⟩,⟨Z440,Z1518,(R u54 Z2766 54),(R Z4060 u124 124)⟩,⟨(R u71 Z714 71),Z1736,Z3328,(R Z4154 u115 115)⟩,⟨Z988,Z2043,Z3881,Z988⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u27 Z1382 27),Z2541,(R Z4003 u115 115)⟩,⟨Z501,(R u27 Z1541 27),(R (R Z2857 u115 115) u127 127),Z4093⟩,⟨Z775,Z1831,Z3547,Z775⟩,⟨Z1043,(R (R Z2168 u105 105) u122 122),Z3925,Z1043⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1426 u91 91) u124 124),Z2652,Z4020⟩,⟨(R Z577 u108 108),Z1620,(R u61 (R u57 Z3106 57) 61),(R Z4112 u127 127)⟩,⟨Z873,Z1890,Z3616,Z873⟩,⟨(R u7 Z1120 7),Z2306,Z3946,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1487,(R (R Z2695 u115 115) u124 124),Z4041⟩,⟨(R u6 Z650 6),(R u65 Z1673 65),(R (R (R Z3209 u118 118) u122 122) u125 125),Z4138⟩,⟨Z905,(R u7 Z1976 7),Z3816,Z905⟩,⟨Z1190,Z2362,Z3966,Z1190⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1321 u122 122),(R u107 Z2419 107),Z3988⟩,⟨Z453,Z1523,Z2807,Z4078⟩,⟨(R u71 Z723 71),Z1744,Z3372,Z4158⟩,⟨Z998,Z2051,Z3902,Z998⟩⟩,⟨⟨Z188,Z1387,(R (R (R Z2588 u113 113) u118 118) u122 122),Z4007⟩,⟨(R Z521 u91 91),Z1562,(R Z2884 u64 64),Z4098⟩,⟨Z786,Z1841,Z3570,Z786⟩,⟨(R Z1053 u69 69),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3929,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 Z286 7),Z1457,Z2657,(R Z4026 u115 115)⟩,⟨Z612,Z1628,(R u61 (R u57 Z3116 57) 61),(R Z4117 u115 115)⟩,⟨Z880,(R Z1901 u69 69),Z3696,Z880⟩,⟨(R u71 Z1144 71),(R Z2324 u105 105),Z3952,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1494,Z2742,Z4046⟩,⟨(R u70 Z668 70),Z1701,Z3304,Z4142⟩,⟨Z925,(R u71 Z1994 71),Z3829,Z925⟩,⟨Z1200,Z2367,Z3970,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1215,Z2374,Z3975⟩,⟨(R u65 Z396 65),Z1510,(R (R (R Z2751 u113 113) u118 118) u125 125),Z4052⟩,⟨(R u70 Z677 70),Z1722,(R (R Z3312 u124 124) u127 127),(R Z4147 u115 115)⟩,⟨Z958,(R u71 Z2003 71),Z3860,Z958⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1375,Z2475,Z3993⟩,⟨Z463,Z1530,Z2817,(R Z4084 u115 115)⟩,⟨(R u71 Z732 71),(R u107 Z1774 107),Z3380,Z4163⟩,⟨Z1003,Z2063,Z3914,Z1003⟩⟩,⟨⟨(R u6 Z257 6),Z1412,(R (R Z2616 u49 49) u59 59),Z4012⟩,⟨Z554,(R (R Z1586 u91 91) u127 127),Z2904,Z4104⟩,⟨(R u65 Z830 65),(R Z1850 u108 108),Z3579,(R u65 Z830 65)⟩,⟨(R u70 Z1086 70),(R u44 Z2239 44),Z3936,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1478 u125 125),Z2664,(R Z4031 u127 127)⟩,⟨Z622,Z1635,(R u61 (R u57 Z3124 57) 61),(R Z4122 u127 127)⟩,⟨Z892,(R u70 Z1935 70),Z3776,Z892⟩,⟨(R u71 Z1153 71),Z2329,Z3957,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1293 u25 25) u58 58),Z2382,Z3979⟩,⟨Z421,Z1514,(R u54 Z2758 54),(R Z4057 u115 115)⟩,⟨(R u7 Z694 7),Z1730,Z3318,Z4151⟩,⟨Z978,Z2033,Z3866,Z978⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u27 Z1379 27),(R Z2484 u108 108),Z4000⟩,⟨Z472,(R u27 Z1535 27),Z2836,Z4088⟩,⟨Z761,Z1799,Z3470,(R Z4167 u127 127)⟩,⟨Z1037,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3922,Z1037⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1423 u91 91) u124 124),Z2648,Z4016⟩,⟨Z564,(R Z1610 u64 64),Z2910,Z4109⟩,⟨Z860,Z1884,Z3613,Z860⟩,⟨(R u70 Z1097 70),(R u44 Z2243 44),Z3943,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1482,Z2689,Z4037⟩,⟨(R Z630 u69 69),Z1639,(R (R (R Z3206 u118 118) u122 122) u125 125),Z4135⟩,⟨Z897,(R u70 Z1946 70),Z3789,Z897⟩,⟨Z1163,Z2359,Z3963,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1318 u89 89) u122 122),Z2412,Z3983⟩,⟨Z448,Z1519,(R u54 Z2771 54),Z4061⟩,⟨(R u71 Z717 71),Z1741,Z3333,(R (R Z4155 u115 115) u124 124)⟩,⟨Z990,Z2045,Z3883,Z990⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u27 Z1384 27),(R u54 Z2560 54),(R Z4004 u115 115)⟩,⟨(R u107 Z504 107),Z1544,(R (R Z2858 u115 115) u127 127),Z4095⟩,⟨Z777,Z1832,Z3563,Z777⟩,⟨Z1045,(R u123 (R u107 Z2213 107) 123),Z3926,Z1045⟩⟩,⟨⟨(R u70 Z279 70),Z1428,Z2654,Z4021⟩,⟨(R Z578 u108 108),Z1622,(R u61 (R u57 Z3110 57) 61),Z4114⟩,⟨Z875,Z1892,Z3619,Z875⟩,⟨(R u7 Z1129 7),Z2311,Z3947,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1488,(R (R Z2697 u115 115) u124 124),(R Z4042 u115 115)⟩,⟨(R u70 Z661 70),(R u65 Z1679 65),(R (R Z3210 u118 118) u122 122),(R Z4139 u127 127)⟩,⟨(R u27 Z907 27),(R u7 Z1977 7),Z3817,(R u27 Z907 27)⟩,⟨Z1191,Z2363,(R Z3967 u115 115),Z1191⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u107 Z2421 107),Z3989⟩,⟨Z454,Z1525,Z2808,Z4079⟩,⟨(R u71 Z726 71),Z1745,Z3373,(R Z4159 u124 124)⟩,⟨Z999,Z2054,Z3904,Z999⟩⟩,⟨⟨Z189,Z1388,(R (R (R Z2589 u113 113) u118 118) u122 122),Z4008⟩,⟨Z527,Z1563,Z2890,(R Z4099 u124 124)⟩,⟨Z787,(R Z1846 u108 108),Z3572,Z787⟩,⟨Z1057,(R u44 Z2234 44),Z3930,Z1057⟩⟩,⟨⟨(R u7 Z287 7),Z1462,Z2658,Z4027⟩,⟨Z613,Z1629,(R u61 (R u57 Z3117 57) 61),Z4118⟩,⟨Z882,(R Z1902 u69 69),Z3708,Z882⟩,⟨(R u71 Z1146 71),(R (R Z2325 u105 105) u125 125),Z3953,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1500,(R (R (R Z2747 u113 113) u118 118) u125 125),(R Z4047 u127 127)⟩,⟨(R u70 Z670 70),Z1710,Z3305,Z4143⟩,⟨(R Z947 u115 115),(R u71 Z1997 71),Z3830,(R Z947 u115 115)⟩,⟨Z1202,Z2368,Z3971,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1269,Z2377,Z3976⟩,⟨(R u65 Z399 65),Z1511,(R (R Z2752 u113 113) u125 125),Z4054⟩,⟨(R u70 Z679 70),Z1724,(R (R Z3313 u124 124) u127 127),Z4148⟩,⟨Z973,(R u71 Z2004 71),Z3861,Z973⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u27 Z1376 27),Z2477,Z3994⟩,⟨Z466,Z1531,Z2823,Z4085⟩,⟨Z735,(R u107 Z1777 107),Z3382,(R Z4164 u127 127)⟩,⟨Z1032,(R u44 Z2132 44),Z3916,Z1032⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1413,(R (R Z2618 u49 49) u59 59),(R Z4013 u127 127)⟩,⟨Z555,Z1587,(R Z2907 u118 118),Z4105⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1851 u108 108),Z3598,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1089 70),(R u44 Z2240 44),(R Z3937 u127 127),(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1479 u89 89) u125 125),Z2665,Z4032⟩,⟨Z625,Z1636,Z3158,Z4132⟩,⟨Z894,(R u70 Z1938 70),Z3780,Z894⟩,⟨(R u71 Z1155 71),Z2356,Z3958,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1295 u58 58),(R Z2404 u43 43),Z3980⟩,⟨Z431,Z1516,(R u54 Z2764 54),Z4058⟩,⟨(R u7 Z703 7),Z1731,Z3320,(R Z4152 u127 127)⟩,⟨Z981,Z2038,Z3875,Z981⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u27 Z1380 27),(R Z2486 u108 108),Z4001⟩,⟨Z474,Z1538,(R (R Z2853 u115 115) u127 127),(R Z4089 u127 127)⟩,⟨Z771,Z1828,Z3512,Z771⟩,⟨Z1039,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3923,Z1039⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z1424 u91 91) u124 124),Z2649,Z4018⟩,⟨(R Z575 u108 108),(R Z1612 u64 64),(R Z2911 u118 118),(R Z4110 u124 124)⟩,⟨Z863,Z1886,Z3614,Z863⟩,⟨(R u70 Z1100 70),Z2276,Z3944,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1485,Z2692,Z4039⟩,⟨(R Z631 u69 69),(R u1 Z1644 1),(R (R Z3207 u122 122) u125 125),Z4136⟩,⟨Z898,(R u70 Z1949 70),Z3792,Z898⟩,⟨Z1181,Z2360,Z3964,Z1181⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1319 u89 89) u122 122),(R u107 Z2413 107),Z3984⟩,⟨Z450,Z1520,(R u54 Z2777 54),(R Z4062 u127 127)⟩,⟨(R u71 Z720 71),Z1742,Z3335,(R Z4156 u115 115)⟩,⟨Z991,Z2048,Z3898,Z991⟩⟩,⟨⟨Z141,(R u27 Z1385 27),(R (R Z2565 u49 49) u58 58),Z4005⟩,⟨(R u107 Z507 107),(R u27 Z1547 27),Z2859,(R Z4096 u115 115)⟩,⟨Z781,Z1835,Z3564,Z781⟩,⟨Z1048,(R u123 (R u107 Z2215 107) 123),(R Z3927 u115 115),Z1048⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u61 Z1432 61),Z2655,Z4023⟩,⟨(R Z579 u108 108),Z1623,(R u61 (R u57 Z3111 57) 61),Z4115⟩,⟨Z876,Z1895,Z3620,Z876⟩,⟨(R u71 Z1139 71),Z2317,Z3948,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1492,(R (R Z2698 u115 115) u124 124),Z4043⟩,⟨(R u70 Z664 70),(R (R Z1687 u105 105) u113 113),(R u61 Z3227 61),Z4140⟩,⟨(R u27 Z913 27),(R u71 Z1988 71),Z3823,(R u27 Z913 27)⟩,⟨Z1194,Z2365,(R Z3968 u115 115),Z1194⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z2432 u127 127),Z3990⟩,⟨Z457,Z1526,Z2811,Z4081⟩,⟨(R u71 Z727 71),Z1746,Z3375,Z4160⟩,⟨Z1000,Z2059,Z3906,Z1000⟩⟩,⟨⟨Z190,Z1390,(R (R (R Z2592 u113 113) u118 118) u122 122),(R Z4009 u124 124)⟩,⟨Z528,(R (R Z1582 u91 91) u127 127),Z2892,Z4100⟩,⟨Z789,(R Z1847 u108 108),Z3574,Z789⟩,⟨(R u6 Z1071 6),(R u44 Z2235 44),Z3932,(R u6 Z1071 6)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1468,Z2659,Z4028⟩,⟨Z616,Z1631,(R u61 (R u57 Z3118 57) 61),Z4119⟩,⟨Z884,Z1905,Z3756,Z884⟩,⟨(R u71 Z1148 71),(R Z2326 u125 125),Z3954,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1505,(R (R (R Z2748 u113 113) u118 118) u125 125),Z4049⟩,⟨(R u70 Z673 70),Z1715,Z3306,(R Z4144 u124 124)⟩,⟨(R (R Z949 u91 91) u115 115),(R u71 Z1999 71),Z3854,(R (R Z949 u91 91) u115 115)⟩,⟨Z1204,Z2369,Z3972,Z1204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1291 u25 25) u58 58),Z2379,(R Z3977 u127 127)⟩,⟨(R u65 Z405 65),Z1512,(R u54 Z2754 54),Z4055⟩,⟨Z686,Z1725,(R (R Z3315 u124 124) u127 127),Z4149⟩,⟨Z975,Z2005,Z3862,Z975⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u27 Z1377 27),(R Z2482 u108 108),Z3998⟩,⟨Z468,Z1533,Z2824,Z4086⟩,⟨Z739,(R u107 Z1783 107),Z3384,(R Z4165 u124 124)⟩,⟨Z1034,(R (R Z2142 u41 41) u58 58),Z3917,Z1034⟩⟩,⟨⟨(R u70 Z271 70),Z1415,(R Z2619 u59 59),(R Z4014 u127 127)⟩,⟨Z556,Z1589,(R Z2908 u118 118),Z4106⟩,⟨Z845,Z1880,Z3602,Z845⟩,⟨(R u70 Z1091 70),(R u44 Z2241 44),(R Z3938 u127 127),(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1480 u89 89) u125 125),Z2685,Z4034⟩,⟨(R Z627 u69 69),Z1637,Z3200,Z4133⟩,⟨Z895,(R u70 Z1940 70),Z3783,Z895⟩,⟨(R u71 Z1156 71),Z2357,Z3961,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1312,(R u107 Z2409 107),Z3981⟩,⟨Z437,Z1517,(R u54 Z2765 54),Z4059⟩,⟨(R u7 Z706 7),Z1733,Z3321,(R Z4153 u115 115)⟩,⟨Z985,Z2042,Z3880,Z985⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u27 Z1381 27),(R Z2487 u108 108),Z4002⟩,⟨(R u27 Z486 27),(R u27 Z1540 27),(R (R Z2854 u115 115) u127 127),Z4091⟩,⟨Z772,Z1829,Z3515,Z772⟩,⟨Z1041,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3924,Z1041⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1425 u91 91) u124 124),Z2651,Z4019⟩,⟨(R Z576 u108 108),Z1617,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4111⟩,⟨Z872,Z1889,Z3615,Z872⟩,⟨(R Z1105 u118 118),Z2304,Z3945,(R Z1105 u118 118)⟩⟩,⟨⟨(R u71 Z313 71),Z1486,(R (R Z2694 u115 115) u124 124),Z4040⟩,⟨(R u6 Z644 6),(R u65 Z1670 65),(R (R Z3208 u118 118) u125 125),(R Z4137 u124 124)⟩,⟨Z902,(R Z1952 u118 118),Z3810,Z902⟩,⟨Z1184,Z2361,Z3965,Z1184⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1320 u89 89) u122 122),(R u107 Z2415 107),Z3987⟩,⟨Z451,Z1522,Z2806,Z4077⟩,⟨(R u71 Z721 71),Z1743,Z3339,(R (R Z4157 u115 115) u127 127)⟩,⟨Z993,Z2049,Z3901,Z993⟩⟩,⟨⟨Z187,Z1386,Z2583,Z4006⟩,⟨(R u107 Z513 107),(R u27 Z1553 27),(R u54 Z2863 54),Z4097⟩,⟨Z784,Z1837,Z3568,Z784⟩,⟨(R Z1051 u69 69),(R u123 (R u107 Z2216 107) 123),(R Z3928 u115 115),(R Z1051 u69 69)⟩⟩,⟨⟨(R u7 Z285 7),Z1456,Z2656,Z4024⟩,⟨Z610,Z1627,(R u61 (R u57 Z3112 57) 61),Z4116⟩,⟨Z878,(R Z1900 u69 69),Z3635,Z878⟩,⟨(R u71 Z1142 71),(R (R Z2323 u105 105) u125 125),Z3951,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1493,Z2700,(R Z4045 u124 124)⟩,⟨(R u70 Z667 70),Z1693,(R (R Z3236 u59 59) u64 64),(R Z4141 u115 115)⟩,⟨(R u27 Z916 27),(R u71 Z1993 71),Z3828,(R u27 Z916 27)⟩,⟨Z1198,Z2366,Z3969,Z1198⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2435,Z3991⟩,⟨Z459,Z1528,Z2812,Z4082⟩,⟨(R u71 Z729 71),Z1758,Z3376,(R Z4161 u127 127)⟩,⟨Z1001,Z2060,Z3908,Z1001⟩⟩,⟨⟨(R u6 Z255 6),Z1393,(R (R Z2593 u118 118) u122 122),(R Z4010 u124 124)⟩,⟨(R u44 Z534 44),(R (R Z1583 u91 91) u127 127),Z2902,(R Z4101 u127 127)⟩,⟨(R u65 Z821 65),Z1848,Z3575,(R u65 Z821 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u44 Z2236 44),(R Z3934 u124 124),(R u54 (R u6 Z1073 6) 54)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1476 u89 89) u125 125),Z2661,(R Z4029 u124 124)⟩,⟨Z618,Z1633,(R u61 (R u57 Z3122 57) 61),(R Z4120 u124 124)⟩,⟨Z886,(R u54 (R u6 Z1921 6) 54),Z3757,Z886⟩,⟨(R u71 Z1150 71),(R (R Z2327 u105 105) u125 125),Z3955,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1508,(R (R Z2749 u113 113) u118 118),Z4050⟩,⟨(R u70 Z674 70),Z1720,Z3310,Z4145⟩,⟨(R (R Z950 u91 91) u115 115),(R u71 Z2000 71),Z3858,(R (R Z950 u91 91) u115 115)⟩,⟨Z1207,Z2371,(R Z3973 u124 124),Z1207⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
