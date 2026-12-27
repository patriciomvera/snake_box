import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2471394 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203907735727) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 3457383) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 999920078253867210)) (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 14630821978) (lf 128105521225897) (lf 128105521225897)) (lf 55531042021443) (lf 6510338141)) (node (node (lf 87421443301523) (lf 3260685) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688749) (lf 15302008932) (lf 62125695688749) (lf 62125695688749)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 12684894365) (lf 3391803) (lf 12684894365) (lf 12684894365)) (node (lf 8120639541) (lf 138551887888456) (lf 8120639541) (lf 8120639541)) (lf 1728595) (lf 9150666052579047833768))) (node (node (node (lf 1089541) (lf 13577312605488510992464) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3391859) (lf 125905692598437) (lf 125905692598437)) (lf 8523341883) (lf 53332555767885)) (node (node (lf 270353) (lf 1720444884026638398) (lf 270353) (lf 270353)) (node (lf 12550791339) (lf 1187847) (lf 12550791339) (lf 12550791339)) (lf 56630151028807) (lf 1153045214564941984)) (node (node (lf 101715094462601) (lf 3227927) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959857203) (lf 119856968712216) (lf 3959857203) (lf 3959857203)) (lf 14027432133) (lf 8781695141208057757862)) (node (node (lf 10805829787) (lf 3211591) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 139652607492186) (lf 66524279021593) (lf 66524279021593)) (lf 46734814781461) (lf 130857051963562))) (node (node (node (lf 1368199) (lf 141303419314385) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 3391869) (lf 6912598055) (lf 6912598055)) (lf 139650795946142) (lf 1008927827197264028)) (node (node (lf 10403094675) (lf 141304358904033) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 14630838362) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 15504007363)) (node (node (lf 10404368998033204142098) (lf 3162407) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 131952670539816) (lf 29140480991253) (lf 29140480991253)) (lf 7449731143) (lf 62129454227497)) (node (node (lf 6509830173) (lf 3391829) (lf 6509830173) (lf 6509830173)) (node (lf 105016045559987) (lf 136355548954736) (lf 105016045559987) (lf 105016045559987)) (lf 6510256153) (lf 16980484325))) (node (node (node (lf 630829) (lf 15168323762) (lf 630829) (lf 630829)) (node (lf 89462576903014139050622984) (lf 1187845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570617411) (lf 140202833862875)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 10201735192) (lf 7449468971) (lf 7449468971)) (lf 1044949476249731208) (lf 13134568226422339960868)) (node (node (lf 2214830107) (lf 3211569) (lf 2214830107) (lf 2214830107)) (node (lf 828761849185206420) (lf 12482936890) (lf 828761849185206420) (lf 828761849185206420)) (lf 62127843418185) (lf 136904835915945)) (node (node (lf 3422871587) (lf 3408225) (lf 3422871587) (lf 3422871587)) (lf 4094124085) (lf 52232909905947) (lf 62129856897071)))) (node (node (node (node (lf 548883) (lf 17114718415) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3162479) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 990912328639266970)) (node (node (lf 1302673) (lf 141304224522429) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 15301910628) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926090784102505085681668) (lf 6510338081)) (node (node (lf 711652314142883974) (lf 3211535) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288703017) (lf 16107315312) (lf 3288703017) (lf 3288703017)) (lf 7315497035) (lf 13208364209916567371846)) (node (node (lf 14832607389) (lf 3350935) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 15301640276) (lf 3825541145) (lf 3825541145)) (lf 6107586627) (lf 16040960171))) (node (node (node (lf 565253) (lf 13577312604388730732592) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 3539315) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341871) (lf 68725987057693)) (node (node (lf 1319057) (lf 141304358887615) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 10201653272) (lf 3288703019) (lf 3288703019)) (lf 13490512067) (lf 1859683)) (node (node (lf 828750302635278484) (lf 3244315) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 417827) (lf 131951596797976) (lf 417827) (lf 417827)) (lf 15906480325) (lf 62129454243941)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 136354475212896) (lf 136901614182553) (lf 136901614182553)) (lf 12544200348022960848916) (lf 62129722662957))) (node (node (node (lf 79790579942186610048679940) (lf 9445818464107210014896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 3506557) (lf 127005338443943) (lf 127005338443943)) (lf 4094042145) (lf 1826911)) (node (node (lf 12013723795) (lf 141303956250849) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 15301927012) (lf 15906250925) (lf 15906250925)) (lf 5436416009) (lf 1876069)) (node (node (lf 102814874558611) (lf 3326247) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 102266661453876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 66528037642313)) (node (node (lf 123705863954585) (lf 3211609) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648923) (lf 139654620758136) (lf 103916399648923) (lf 103916399648923)) (lf 8120967241) (lf 16980484269))) (node (node (node (lf 1679505) (lf 17181909224) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 10201636888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624713411) (lf 15101321375)) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 12080783412) (lf 11879702699) (lf 11879702699)) (lf 50032947060803) (lf 130307766132933)) (node (node (lf 2214830101) (lf 3375413) (lf 2214830101) (lf 2214830101)) (node (lf 3422871575) (lf 126456320278586) (lf 3422871575) (lf 3422871575)) (lf 101553901283135817486237712) (lf 132506789388457)) (node (node (lf 11208532131) (lf 3514795) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 12765570287955624935450) (lf 69826438291503)))) (node (node (node (node (lf 1597573) (lf 9372026984762097385646) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 3342703) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 851282596235411612) (lf 53332555817037)) (node (node (lf 1433735) (lf 1153060608667254972) (lf 1433735) (lf 1433735)) (node (lf 1342097980676988962) (lf 16107217008) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907840344261) (lf 6510223393)) (node (node (lf 2214797335) (lf 3326223) (lf 2214797335) (lf 2214797335)) (node (lf 91882494582086001678942224) (lf 16912621692) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 2214846487) (lf 3473729) (lf 2214846487) (lf 2214846487)) (node (lf 3825639449) (lf 16912449620) (lf 3825639449) (lf 3825639449)) (lf 1728707) (lf 16040878283))) (node (node (node (lf 1613957) (lf 132507192074449) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 3424633) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 123709890977997)) (node (node (lf 1543675923) (lf 140754603065534) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 12080701492) (lf 3288703013) (lf 3288703013)) (lf 15503794375) (lf 6913024067)) (node (node (lf 1269787) (lf 3211553) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 98967321215016) (lf 12550840499) (lf 12550840499)) (lf 5436465227) (lf 66528037642343)) (node (node (lf 14966579351) (lf 3391821) (lf 14966579351) (lf 14966579351)) (node (lf 136351858360472) (lf 131956697071716) (lf 136351858360472) (lf 136351858360472)) (lf 14966907031) (lf 68726792429613))) (node (node (node (lf 7379382255801213173892) (lf 9445818463007429755056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583082487942) (lf 3408255) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1441185969645944864) (lf 69825498701903)) (node (node (lf 7748434236364146507923) (lf 1157564758855909600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 16107233392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 59930430971973)) (node (node (lf 120407194820755) (lf 3457321) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996995733) (lf 123157382692916) (lf 103915996995733) (lf 103915996995733)) (lf 16040714443) (lf 132506789404901)) (node (node (lf 1008894837821472912) (lf 3440987) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 105015911211163) (lf 1549304248150851608) (lf 139104396091597))) (node (node (node (lf 1417373) (lf 140754200363192) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 12080685108) (lf 128105521160359) (lf 128105521160359)) (lf 14161600707) (lf 17114587355)) (node (node (lf 702645114753925252) (lf 3547567) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11745452199) (lf 13422960712) (lf 11745452199) (lf 11745452199)) (lf 13893214411) (lf 1062977070778040516)) (node (node (lf 6241361941) (lf 3506485) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973103820822) (lf 139650460008506) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 132506252353743) (lf 136905372803273)) (node (node (lf 11476983971) (lf 3391845) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 122610379350219) (lf 16175194343)))) (node (node (node (node (lf 1335443) (lf 62129856716849) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3457393) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 68725718605909)) (node (node (lf 1695919) (lf 69826438225983) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 16912523388) (lf 11611234467) (lf 11611234467)) (lf 1026932878448541828) (lf 141302345490641)) (node (node (lf 3825410069) (lf 3277077) (lf 3825410069) (lf 3825410069)) (node (lf 1080961229026328720) (lf 98966247473176) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119897) (lf 126458467762266) (lf 66524279119897) (lf 66524279119897)) (lf 6241820755) (lf 130857723248842))) (node (node (node (lf 319495) (lf 132507057856721) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 3539321) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 139103053766813)) (node (node (lf 5570224147) (lf 141304359002353) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 13422878792) (lf 7315234853) (lf 7315234853)) (lf 15503843527) (lf 1876195)) (node (node (lf 50031738724379) (lf 3178789) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824083) (lf 119858042454056) (lf 12550824083) (lf 12550824083)) (lf 5302214727) (lf 66527500754985)) (node (node (lf 2214846493) (lf 3244369) (lf 2214846493) (lf 2214846493)) (node (lf 11584834534455804051482) (lf 131956831289446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14899789974) (lf 16175177957))) (node (node (node (lf 630801) (lf 203416228479026) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 3539327) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 12913153249393756454942)) (node (node (lf 46731190509587) (lf 3195139) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 16912539772) (lf 4228259887) (lf 4228259887)) (lf 1044949476249747652) (lf 13134568226422340206660)) (node (node (lf 981871590655615122) (lf 3244331) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (lf 8781650092566125297862) (lf 136905372803303)) (node (node (lf 2885984291) (lf 3277151) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 52233044189259) (lf 9298240007367613317292))) (node (node (node (lf 253969) (lf 208915598770268) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 13422862408) (lf 101716168319113) (lf 101716168319113)) (lf 8338874188302428700867) (lf 17114587343)) (node (node (lf 1677910035) (lf 3227913) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 14630920282) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 10537361557) (lf 3424567) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 125357748158536) (lf 1515577) (lf 1515577)) (lf 132506252353737) (lf 9150666052579048063176)) (node (node (lf 1351717) (lf 3539301) (lf 1351717) (lf 1351717)) (lf 8389107757) (lf 121510733373595) (lf 140203907735783))))) (node (node (node (node (node (lf 286727) (lf 17114718439) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3539303) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 8191345281055680184474)) (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 15033171973) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 53332690051153)) (node (node (lf 10268893331) (lf 3293453) (lf 10268893331) (lf 10268893331)) (node (lf 3288719401) (lf 15435874321) (lf 3288719401) (lf 3288719401)) (lf 1679437) (lf 61029808365607)) (node (node (lf 14832378013) (lf 3440955) (lf 14832378013) (lf 14832378013)) (node (lf 466985) (lf 139651399532616) (lf 466985) (lf 466985)) (lf 6107603027) (lf 9150666052578913616040))) (node (node (node (lf 73733) (lf 13577312605488510992432) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 3424627) (lf 125906229469349) (lf 125906229469349)) (lf 516143) (lf 68725987057749)) (node (node (lf 401425) (lf 1720444884026638398) (lf 401425) (lf 401425)) (node (lf 12550758563) (lf 1105937) (lf 12550758563) (lf 12550758563)) (lf 56630151012419) (lf 9445746397716005126304)) (node (node (lf 101715631349909) (lf 3277079) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 123155503644696) (lf 3557187619) (lf 3557187619)) (lf 14832771277) (lf 1044962122311188646)) (node (node (lf 10805829783) (lf 3227975) (lf 10805829783) (lf 10805829783)) (node (lf 101716973658265) (lf 125359358771296) (lf 101716973658265) (lf 101716973658265)) (lf 6241820741) (lf 1941613))) (node (node (node (lf 1630343) (lf 141303419314353) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 3416479) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228358193) (lf 1135030266232520860)) (node (node (lf 12013707411) (lf 141304224751857) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 15033171975) (lf 15906218155) (lf 15906218155)) (lf 5436416071) (lf 15504007331)) (node (node (lf 87421711769747) (lf 3211559) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782372) (lf 136350717116456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449862223) (lf 66527500738633)) (node (node (lf 6509830169) (lf 3424597) (lf 6509830169) (lf 6509830169)) (node (lf 105016045559979) (lf 138554572243056) (lf 105016045559979) (lf 105016045559979)) (lf 8120868937) (lf 15906676941))) (node (node (node (lf 9887797121271134814212) (lf 2039929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 1089553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644392003) (lf 123710025195679)) (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 11274616849) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 130307766132963)) (node (node (lf 1946378261) (lf 3244337) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 119859250413626) (lf 846776247694688404) (lf 846776247694688404)) (lf 62128917192781) (lf 128108608430249)) (node (node (lf 6644097059) (lf 3440993) (lf 6644097059) (lf 6644097059)) (lf 4094124077) (lf 12765570287955625001034) (lf 69826572574799)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114718383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 3211631) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 999919527894007962)) (node (node (lf 1433745) (lf 140754468831452) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 15435874309) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681079912863791333380) (lf 53332689952801)) (node (node (lf 1253401) (lf 3244303) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 16643981329) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 13208364209916567371814)) (node (node (lf 8117414157133615939732) (lf 3375425) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120639529) (lf 15435874388) (lf 8120639529) (lf 8120639529)) (lf 6107586579) (lf 15906660555))) (node (node (node (lf 1122437) (lf 141303419363565) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 3252619) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341855) (lf 68725718556749)) (node (node (lf 1450129) (lf 141304358756543) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 11274616839) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 6913040483)) (node (node (lf 828746454143238280) (lf 3277083) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417811) (lf 136349643374616) (lf 417811) (lf 417811)) (lf 15906611405) (lf 66527500755045)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (node (lf 101716906541208) (lf 138553498501216) (lf 101716906541208) (lf 101716906541208)) (lf 14967005383) (lf 68727060930637))) (node (node (node (lf 79791760533807327459983364) (lf 8892402629997261095088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 3539325) (lf 127005338427555) (lf 127005338427555)) (lf 11806195463340117327904) (lf 53332690034767)) (node (node (lf 14161207443) (lf 1157564759124410608) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 15435874311) (lf 12684992677) (lf 12684992677)) (lf 99135754491495030974873608) (lf 59930430972003)) (node (node (lf 120407060603027) (lf 3375401) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 109963242962996) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040730831) (lf 66528037642281)) (node (node (lf 123705863938201) (lf 3227993) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399583387) (lf 139654889193596) (lf 103916399583387) (lf 103916399583387)) (lf 6510157849) (lf 139104396091621))) (node (node (node (lf 1286277) (lf 140754200363192) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 11274616837) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161584323) (lf 140202833862863)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 12482723857) (lf 11879702695) (lf 11879702695)) (lf 1486230763086635074) (lf 130307766132901)) (node (node (lf 4093911069) (lf 3391797) (lf 4093911069) (lf 4093911069)) (node (lf 4228177943) (lf 131953878499386) (lf 4228177943) (lf 4228177943)) (lf 101553901350691461298487312) (lf 136904835899593)) (node (node (lf 11476967587) (lf 3539297) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 12765561280206010400794) (lf 13503521126143398363182)))) (node (node (node (node (lf 1204359) (lf 1974385) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3375473) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913260) (lf 68725987057755)) (node (node (lf 1695879) (lf 139104060407996) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 16643981317) (lf 102816082665643) (lf 102816082665643)) (lf 918844288368394372) (lf 12986944728738600452128)) (node (node (lf 1677910025) (lf 3178773) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849705) (lf 17046683665) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 128108608643271)) (node (node (lf 4228128799) (lf 3522881) (lf 4228128799) (lf 4228128799)) (node (lf 8120639541) (lf 17046683732) (lf 8120639541) (lf 8120639541)) (lf 1728659) (lf 16040878251))) (node (node (node (lf 1105927) (lf 132507192074417) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 3449251) (lf 2751782947) (lf 2751782947)) (lf 8523341871) (lf 139103322218715)) (node (node (lf 1812111379) (lf 140754602934462) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 12482723847) (lf 4094042157) (lf 4094042157)) (lf 13893165251) (lf 6913024035)) (node (node (lf 17044376608787) (lf 3244321) (lf 17044376608787) (lf 17044376608787)) (node (lf 12148170915) (lf 102265856147496) (lf 12148170915) (lf 12148170915)) (lf 5436465223) (lf 62129454243913)) (node (node (lf 14966841503) (lf 3440973) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 14899888326) (lf 13429734148748914294828))) (node (node (node (lf 7379454313395251101828) (lf 811091) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583015338118) (lf 3441023) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1441185969377509408) (lf 69825498701855)) (node (node (lf 1220629) (lf 1157563659344281824) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 16643981319) (lf 1433647) (lf 1433647)) (lf 128107132035271) (lf 59930430971941)) (node (node (lf 120409073901723) (lf 3522857) (lf 120409073901723) (lf 120409073901723)) (node (lf 99517816152213) (lf 125356405981236) (lf 99517816152213) (lf 99517816152213)) (lf 14966972615) (lf 136904835916005)) (node (node (lf 1008894837687255184) (lf 3490139) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 102816351084699) (lf 1549304248956157976) (lf 139104396091565))) (node (node (node (lf 1679517) (lf 140754200363192) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 12482723845) (lf 101716705222821) (lf 101716705222821)) (lf 15235342531) (lf 14967070879)) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226795) (lf 688145) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 1062977070778040484)) (node (node (lf 6241624093) (lf 3522869) (lf 6241624093) (lf 6241624093)) (node (lf 1396146674166186006) (lf 13422461000) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 123709085556937) (lf 136905372803241)) (node (node (lf 12013854883) (lf 3424613) (lf 12013854883) (lf 12013854883)) (lf 4094074925) (lf 122610379350171) (lf 17114734831)))) (node (node (node (node (lf 1597587) (lf 62129722695729) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3482023) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 51133398294557)) (node (node (lf 927837191354318982) (lf 210015244632158) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550774955) (lf 17046683653) (lf 12550774955) (lf 12550774955)) (lf 1026932878649892996) (lf 141302345490593)) (node (node (lf 2214797321) (lf 3293461) (lf 2214797321) (lf 2214797321)) (node (lf 1080961228892078224) (lf 102264782405656) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3195205) (lf 6375596059) (lf 6375596059)) (node (lf 3825541145) (lf 131956025983066) (lf 3825541145) (lf 3825541145)) (lf 5704933397) (lf 130857723248810))) (node (node (node (lf 581639) (lf 132507057856689) (lf 581639) (lf 581639)) (node (lf 6912548903) (lf 3187075) (lf 6912548903) (lf 6912548903)) (lf 105015844126878) (lf 139103322218701)) (node (node (lf 3422773267) (lf 141304359002337) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 688135) (lf 7315365933) (lf 7315365933)) (lf 8486430125394151096454) (lf 15369789635)) (node (node (lf 50031738740763) (lf 3195173) (lf 50031738740763) (lf 50031738740763)) (node (lf 837768498751226002) (lf 123156577386536) (lf 837768498751226002) (lf 837768498751226002)) (lf 6375989323) (lf 57731273269289)) (node (node (lf 2214846489) (lf 3342673) (lf 2214846489) (lf 2214846489)) (node (lf 11584834534455803985946) (lf 136354877866086) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 122059885166742) (lf 16980517101))) (node (node (node (lf 368645) (lf 1859795) (lf 368645) (lf 368645)) (node (lf 57727112241189) (lf 1105925) (lf 57727112241189) (lf 57727112241189)) (lf 5033730115) (lf 12913288357932668928030)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 17046683655) (lf 7449485359) (lf 7449485359)) (lf 936859236700815496) (lf 13134568226422340206628)) (node (node (lf 981886983818403986) (lf 3260715) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (lf 1712209) (lf 132506789404873)) (node (node (lf 3422855203) (lf 3318163) (lf 3422855203) (lf 3422855203)) (lf 846779546229620890) (lf 52233044189211) (lf 1957999))) (node (node (node (lf 385041) (lf 208915598770236) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 688133) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 17114587295)) (node (node (lf 2080579607) (lf 3178765) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 15033171985) (lf 16040583343) (lf 16040583343)) (lf 13893198019) (lf 1892455)) (node (node (lf 12684861595) (lf 3473719) (lf 12684861595) (lf 12684861595)) (node (lf 466997) (lf 126457259802696) (lf 466997) (lf 466997)) (lf 8265082710607389065360) (lf 9150666052579048063144)) (node (node (lf 29139809902627) (lf 3359079) (lf 29139809902627) (lf 29139809902627)) (lf 8389107741) (lf 122610245066955) (lf 132507192058063))))) (node (node (node (node (node (lf 548871) (lf 16040911055) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 3309933) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 999920078253867162)) (node (node (lf 647215) (lf 141304224653533) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 15033475168) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 53332690051105)) (node (node (lf 10671562903) (lf 3326221) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688745) (lf 15436226662) (lf 62125695688745) (lf 62125695688745)) (lf 5436448843) (lf 56631493189671)) (node (node (lf 12684861589) (lf 3522875) (lf 12684861589) (lf 12684861589)) (node (lf 466969) (lf 14630469716) (lf 466969) (lf 466969)) (lf 5704933443) (lf 16040960227))) (node (node (node (lf 172037) (lf 13577312605488510795824) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3473779) (lf 125906229502117) (lf 125906229502117)) (lf 516127) (lf 53332555767837)) (node (node (lf 663569) (lf 1720444884026638398) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 1187975) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027628456416746422278) (lf 1153045214564843680)) (node (node (lf 6789122479188201341064) (lf 3162395) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 125354526933016) (lf 3557187603) (lf 3557187603)) (lf 15906513101) (lf 1071983720075411622)) (node (node (lf 12819112095) (lf 3342663) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (lf 6241820693) (lf 68727060930661))) (node (node (node (lf 1122313) (lf 132506789224625) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 3441021) (lf 96218610196643) (lf 96218610196643)) (lf 4228325425) (lf 1135028616763637916)) (node (node (lf 14161191059) (lf 141304224751841) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 15033491552) (lf 11879686309) (lf 11879686309)) (lf 5436416069) (lf 1859779)) (node (node (lf 102815008792731) (lf 3227943) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 138549740404776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 66527500738601)) (node (node (lf 87046200935750735069642768) (lf 3490133) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105016045559963) (lf 139654083887216) (lf 105016045559963) (lf 105016045559963)) (lf 5704851481) (lf 15906676909))) (node (node (node (lf 1286289) (lf 206716307046456) (lf 1286289) (lf 1286289)) (node (lf 89464347790445215167578120) (lf 1187973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 97322144410151951708749891) (lf 15101321423)) (node (node (lf 83417800140907063963435012) (lf 3326211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 11275477032) (lf 7449468967) (lf 7449468967)) (lf 43435877294147) (lf 128108474425541)) (node (node (lf 4093878299) (lf 3260721) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 123157785346106) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192777) (lf 136905372803301)) (node (node (lf 3422904355) (lf 3473761) (lf 3422904355) (lf 3422904355)) (lf 4094124061) (lf 104575551798932480008470554) (lf 69826572574767)))) (node (node (node (node (lf 1204357) (lf 140203773452495) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 3285391) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 1810525)) (node (node (lf 1695889) (lf 140754468831420) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 15436128358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 6510321697)) (node (node (lf 18143619768341) (lf 3260687) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583703085) (lf 16644186232) (lf 7583703085) (lf 7583703085)) (lf 6241787981) (lf 13208337187768711561254)) (node (node (lf 1302559) (lf 3408193) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 16107044948) (lf 8120639513) (lf 8120639513)) (lf 12470404363979179180050) (lf 15906660523))) (node (node (node (lf 1220741) (lf 132507192107217) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 3375481) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341883) (lf 68725718556701)) (node (node (lf 1712273) (lf 140203773386943) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 11275395112) (lf 4094009387) (lf 4094009387)) (lf 13893181639) (lf 6778806339)) (node (node (lf 828750302635278472) (lf 3522845) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840803) (lf 138548666662936) (lf 3959840803) (lf 3959840803)) (lf 8707854109071898132676) (lf 57731273498697)) (node (node (lf 14966579355) (lf 3244363) (lf 14966579355) (lf 14966579355)) (node (lf 136351858458792) (lf 139653010145376) (lf 136351858458792) (lf 136351858458792)) (lf 14967005335) (lf 68727060930605))) (node (node (node (lf 110512261243017) (lf 9445818464107209818288) (lf 110512261243017) (lf 110512261243017)) (node (lf 783718705347707014) (lf 3359103) (lf 783718705347707014) (lf 783718705347707014)) (lf 1441185969646010416) (lf 69825498701915)) (node (node (lf 12013756563) (lf 1157564759124410592) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 15436144742) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 57731139264549)) (node (node (lf 120409073885339) (lf 3408169) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 12080283700) (lf 103916265447603) (lf 103916265447603)) (lf 13893198023) (lf 62129453998121)) (node (node (lf 725166411895472272) (lf 3359067) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911276715) (lf 8120967193) (lf 132507057823949))) (node (node (node (lf 1417349) (lf 17181909176) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 11275378728) (lf 101716168335525) (lf 101716168335525)) (lf 15235326147) (lf 140202833862815)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 12483436602) (lf 12819243183) (lf 12819243183)) (lf 1486237360290627659) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3424565) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666500304918) (lf 136351925076026) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 123709085573325) (lf 136904835899561)) (node (node (lf 12013838499) (lf 3195235) (lf 12013838499) (lf 12013838499)) (lf 68723570860085) (lf 12765570287405265141786) (lf 13503584177088541343790)))) (node (node (node (node (lf 1335431) (lf 62129856946257) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3408241) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913244) (lf 53332555816989)) (node (node (lf 1433759) (lf 1153060608667254972) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 16644087928) (lf 11745468587) (lf 11745468587)) (lf 8412634141899923931268) (lf 141302345490653)) (node (node (lf 3825410071) (lf 3195157) (lf 3825410071) (lf 3825410071)) (node (lf 132503030833321) (lf 17046839422) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 6375612447) (lf 3547567) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 123159932829786) (lf 31339638497305) (lf 31339638497305)) (lf 14698569923) (lf 16040681643))) (node (node (node (lf 73735) (lf 141303419363537) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 3473785) (lf 56627600613411) (lf 56627600613411)) (lf 8523341855) (lf 123709890977949)) (node (node (lf 3422724115) (lf 140203706269886) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 12483354682) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 13060754226330580041762)) (node (node (lf 32437673631771) (lf 3277089) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 109962437656616) (lf 12148170899) (lf 12148170899)) (lf 6376005711) (lf 62129454243881)) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064487963) (lf 138553766936676) (lf 33539064487963) (lf 33539064487963)) (lf 14899888278) (lf 13429788193594314162220))) (node (node (node (lf 237585) (lf 811059) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 3473791) (lf 1384489) (lf 1384489)) (lf 1441184869865881632) (lf 69825364451407)) (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 16644104312) (lf 3288719403) (lf 3288719403)) (lf 128106595147913) (lf 57731139018789)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 126455917625396) (lf 103916265447589) (lf 103916265447589)) (lf 16040714439) (lf 128108608659657)) (node (node (lf 1335331) (lf 3277149) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 1794139) (lf 139104127590605))) (node (node (node (lf 1679533) (lf 2072701) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 12483338298) (lf 97318121808009) (lf 97318121808009)) (lf 14161633475) (lf 140202699612367)) (node (node (lf 810733705035423876) (lf 3178761) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040452267) (lf 1187924) (lf 16040452267) (lf 16040452267)) (lf 13758980291) (lf 1044961022799544484)) (node (node (lf 85837127663781805736280084) (lf 3359031) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1396149973103722518) (lf 119860189937736) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 132505178579145) (lf 132506789159081)) (node (node (lf 12013887651) (lf 3457381) (lf 12013887651) (lf 12013887651)) (lf 4094074909) (lf 121510733439179) (lf 16175194319)))) (node (node (node (node (lf 1597603) (lf 62129722499121) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3539313) (lf 125906229436579) (lf 125906229436579)) (lf 516155) (lf 68725718605901)) (node (node (lf 1187857) (lf 210015244632126) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 17046741118) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 1153045214564942032)) (node (node (lf 101715094462613) (lf 3162391) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 1071984270166999238)) (node (node (lf 6375596055) (lf 3227973) (lf 6375596055) (lf 6375596055)) (node (lf 8120639529) (lf 136354072559706) (lf 8120639529) (lf 8120639529)) (lf 51132995625029) (lf 130857723052202))) (node (node (node (lf 1122439) (lf 141303419347153) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 3219847) (lf 56628003266595) (lf 56628003266595)) (lf 139650796044462) (lf 139103322218653)) (node (node (lf 5570256915) (lf 141304358969585) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 1106004) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 15369789603)) (node (node (lf 50031738707987) (lf 3227941) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 125355600674856) (lf 1482805) (lf 1482805)) (lf 7449731147) (lf 66528037642341)) (node (node (lf 6509830175) (lf 3342675) (lf 6509830175) (lf 6509830175)) (node (lf 11584825526706189451290) (lf 138553901154406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6510256201) (lf 16175177933))) (node (node (node (lf 368669) (lf 1859763) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 1089543) (lf 57727649128487) (lf 57727649128487)) (lf 5570601027) (lf 15101321435)) (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 17046757502) (lf 3154468903) (lf 3154468903)) (lf 1044945627757707400) (lf 13134550210374361710628)) (node (node (lf 981886983952621714) (lf 3309867) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163571364) (lf 139650057355316) (lf 846777897163571364) (lf 846777897163571364)) (lf 62127843434569) (lf 132506789404841)) (node (node (lf 6644080675) (lf 3342687) (lf 6644080675) (lf 6644080675)) (lf 855786745484361882) (lf 51133398278219) (lf 69826572574823))) (node (node (node (lf 647185) (lf 208915598639164) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 1089620) (lf 128104447385737) (lf 128104447385737)) (lf 55530236715075) (lf 9371954918371161129118)) (node (node (lf 2080563219) (lf 3195149) (lf 2080563219) (lf 2080563219)) (node (lf 8781505959783715651750) (lf 15033573472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698537163) (lf 61029942616163)) (node (node (lf 14832345243) (lf 3522871) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 131954818023496) (lf 3825639465) (lf 3825639465)) (lf 8855378520966094717072) (lf 8855486620552901755048)) (node (node (lf 55528088969251) (lf 3408231) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 122610245001371) (lf 132507192058031))))) (node (node (node (node (node (lf 286739) (lf 16040911023) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3342701) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 999920078253801626)) (node (node (lf 9961593105864873607174) (lf 141304224653501) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 15301640197) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 6510338129)) (node (node (lf 10671546515) (lf 3162383) (lf 10671546515) (lf 10671546515)) (node (lf 7583703087) (lf 16107044881) (lf 7583703087) (lf 7583703087)) (lf 5167996997) (lf 61029808136231)) (node (node (lf 14832345237) (lf 3277117) (lf 14832345237) (lf 14832345237)) (node (lf 991289) (lf 15033172052) (lf 991289) (lf 991289)) (lf 5704933395) (lf 16040960203))) (node (node (node (lf 303109) (lf 13577312605488242360368) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 3506547) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1040447) (lf 68725987057741)) (node (node (lf 1187977) (lf 141304358887647) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 10200743943) (lf 1417261) (lf 1417261)) (lf 12027736546106405347334) (lf 1153045214430625952)) (node (node (lf 720660063086346376) (lf 3195163) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 483379) (lf 126454038577176) (lf 483379) (lf 483379)) (lf 14832738501) (lf 1908841)) (node (node (lf 14966595743) (lf 3424585) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280857) (lf 131956428636256) (lf 136901614280857) (lf 136901614280857)) (lf 5704818709) (lf 62129722662989))) (node (node (node (lf 40134926082057) (lf 9445818464107210014928) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 3473789) (lf 127004935774371) (lf 127004935774371)) (lf 4228259873) (lf 1135030266232406172)) (node (node (lf 10403111059) (lf 141304224686305) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 15301640199) (lf 12685025453) (lf 12685025453)) (lf 44535120437257) (lf 1859747)) (node (node (lf 120407194837147) (lf 3309863) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 139649252048936) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 57731139051561)) (node (node (lf 123705863954589) (lf 3178841) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399648939) (lf 138555109113976) (lf 103916399648939) (lf 103916399648939)) (lf 8120868889) (lf 16980484301))) (node (node (node (lf 1417361) (lf 141303956185273) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 10200743941) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13356277955) (lf 17114603743)) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 12080021521) (lf 7449600047) (lf 7449600047)) (lf 50033081294923) (lf 128108474425509)) (node (node (lf 6241361947) (lf 3309873) (lf 6241361947) (lf 6241361947)) (node (lf 4228276263) (lf 125356808634426) (lf 4228276263) (lf 4228276263)) (lf 101553310987325458780586000) (lf 132506789388489)) (node (node (lf 6644129827) (lf 3490145) (lf 6644129827) (lf 6644129827)) (lf 8389107771) (lf 12765570287955625000986) (lf 69826438291535)))) (node (node (node (node (lf 1335429) (lf 140203773452463) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 3309935) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971869) (lf 53332555817045)) (node (node (lf 1302663) (lf 140754468700348) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 16107044869) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 53332555735073)) (node (node (lf 1677910037) (lf 3293455) (lf 1677910037) (lf 1677910037)) (node (lf 7583703081) (lf 16912449553) (lf 7583703081) (lf 7583703081)) (lf 7315529805) (lf 13208364209916567142438)) (node (node (lf 2214846491) (lf 3440961) (lf 2214846491) (lf 2214846491)) (node (lf 3825639465) (lf 16643981396) (lf 3825639465) (lf 3825639465)) (lf 1794259) (lf 15906463915))) (node (node (node (lf 1351813) (lf 141303419363561) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 3408249) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 105180088500219139439820828)) (node (node (lf 1204243) (lf 140754603065566) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 12080021511) (lf 7315234859) (lf 7315234859)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 828750302635262088) (lf 3178785) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840787) (lf 139648178307096) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 57731273498665)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (node (lf 136351858458776) (lf 126459138850916) (lf 136351858458776) (lf 136351858458776)) (lf 14161600663) (lf 68726792429645))) (node (node (node (lf 6198790635083801870468) (lf 9445818464106941382832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035920284480454790) (lf 3383707) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1441185969646010400) (lf 53332690034719)) (node (node (lf 14161240211) (lf 1157564759124345056) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 16107044871) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 59930162520101)) (node (node (lf 102815008776339) (lf 3424553) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995749) (lf 119858847760436) (lf 103915996995749) (lf 103915996995749)) (lf 14966972619) (lf 66527500509225)) (node (node (lf 1008894837821505680) (lf 3391835) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911276699) (lf 8120770585) (lf 132507057823917))) (node (node (node (lf 1679493) (lf 16712007864) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 12080021509) (lf 101716168335497) (lf 101716168335497)) (lf 13624729795) (lf 14967070927)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 13422362641) (lf 16040468655) (lf 16040468655)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3473717) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820838) (lf 138550948364346) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 123709085573321) (lf 128108474212521)) (node (node (lf 15235063971) (lf 3375461) (lf 15235063971) (lf 15235063971)) (lf 68723570860077) (lf 122610379350227) (lf 13503584176538181550126)))) (node (node (node (node (lf 1597575) (lf 62129856946225) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3441009) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 51133398294605)) (node (node (lf 1695903) (lf 2089087) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 16912449541) (lf 102815948431523) (lf 102815948431523)) (lf 1026930679425286276) (lf 123710025212065)) (node (node (lf 2214797333) (lf 3227925) (lf 2214797333) (lf 2214797333)) (node (lf 797232803100295312) (lf 92369177608216) (lf 797232803100295312) (lf 797232803100295312)) (lf 100344827939109294114947140) (lf 131407277777063)) (node (node (lf 2080595991) (lf 3391811) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 125358956118106) (lf 66524279119913) (lf 66524279119913)) (lf 14698569875) (lf 15235375275))) (node (node (node (lf 188423) (lf 141303419347177) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 3506553) (lf 3154452519) (lf 3154452519)) (lf 140200551866543) (lf 139103053766861)) (node (node (lf 1812127763) (lf 141304359002361) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 13422362631) (lf 4094009381) (lf 4094009381)) (lf 15503777987) (lf 15504023779)) (node (node (lf 50029859676187) (lf 3293473) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824099) (lf 11274977320) (lf 12550824099) (lf 12550824099)) (lf 7449747535) (lf 66527500755017)) (node (node (lf 1318945) (lf 3211601) (lf 1318945) (lf 1318945)) (node (lf 11584834534455804051498) (lf 139653278580836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14094483606) (lf 13429788191944442740780))) (node (node (node (lf 368657) (lf 679987) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 3506559) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 69825364451359)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 16912449543) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (lf 16040845519) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3211615) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 52233044189267) (lf 139104127590573))) (node (node (node (lf 918828892453732484) (lf 68726792364093) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 13422362629) (lf 128104984289445) (lf 128104984289445)) (lf 15235375299) (lf 140202699612319)) (node (node (lf 1237015) (lf 3211529) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 14630469649) (lf 12819226791) (lf 12819226791)) (lf 14698520779) (lf 1062975421309026468)) (node (node (lf 10805813403) (lf 3408183) (lf 10805813403) (lf 10805813403)) (node (lf 1396149972701069334) (lf 123158724870216) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 132506252353741) (lf 136904835670185)) (node (node (lf 8338730055520019054755) (lf 3506533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107765) (lf 121510733439131) (lf 16175194287)))) (node (node (node (node (lf 873787397950718084) (lf 62129454063665) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 3359091) (lf 99517413531813) (lf 99517413531813)) (lf 4228341791) (lf 68725718605853)) (node (node (lf 139273) (lf 210015244501054) (lf 139273) (lf 139273)) (node (lf 11745452195) (lf 139271) (lf 11745452195) (lf 11745452195)) (lf 56629748359235) (lf 1013431976714698912)) (node (node (lf 101715631349911) (lf 3211543) (lf 101715631349911) (lf 101715631349911)) (node (lf 434227) (lf 10201235480) (lf 434227) (lf 434227)) (lf 15906480331) (lf 1071984270166999206)) (node (node (lf 6375858207) (lf 3342661) (lf 6375858207) (lf 6375858207)) (node (lf 8120639513) (lf 138553095848026) (lf 8120639513) (lf 8120639513)) (lf 51132995624981) (lf 129757540335786))) (node (node (node (lf 1237127) (lf 141303419347121) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 3375485) (lf 6912532515) (lf 6912532515)) (lf 139650796044446) (lf 1135030266232520908)) (node (node (lf 10134659219) (lf 141304358969569) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 14630469639) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 1892579)) (node (node (lf 10404224882845128286226) (lf 3309861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 126455112319016) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 62129454227529)) (node (node (lf 2214830105) (lf 3375445) (lf 2214830105) (lf 2214830105)) (node (lf 11584834533905444192282) (lf 139653412798566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8120967253) (lf 16175177901))) (node (node (node (lf 630813) (lf 1728691) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 1106053) (lf 57727649128485) (lf 57727649128485)) (lf 5033746499) (lf 123710025195727)) (node (node (lf 46731190542357) (lf 3260675) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 10200743953) (lf 4228243499) (lf 4228243499)) (lf 1044949476249747592) (lf 13134568224772871192612)) (node (node (lf 1286173) (lf 3178801) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 109963645616186) (lf 846777897163571348) (lf 846777897163571348)) (lf 62128917192783) (lf 136904835915977)) (node (node (lf 2886000675) (lf 3375457) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 51133398278171) (lf 62129856897103))) (node (node (node (lf 647175) (lf 1711436585126035516) (lf 647175) (lf 647175)) (node (lf 101716705222793) (lf 14630469637) (lf 101716705222793) (lf 101716705222793)) (lf 55530505150531) (lf 1843297)) (node (node (lf 10256524826167014998022) (lf 3244301) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 15301640209) (lf 1450033) (lf 1450033)) (lf 14698504387) (lf 57731273482279)) (node (node (lf 10805813397) (lf 3359035) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 136352864600136) (lf 3825639449) (lf 3825639449)) (lf 8855446076609906966672) (lf 9150634525732254580904)) (node (node (lf 55528357404707) (lf 3424615) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810909) (lf 120410684874907) (lf 140203907735759))))))
set_option maxRecDepth 524288 in
private def p2471394 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb41dc4d3d90ba1e6a69aca7f1a5f163c6a44d2d88ce12ea692c31f068d346620388929a2f358464e4cff82aa0f7208ac1151a3133f63e6807692a723c44a94c118fce226a4a8ca33129d099665589ee822b298452d8951022a106c2138c111535045607b8115153634bc69e8a8b14f617042e28a8314ee21a433387710ed61ddc2dc8a8f150e29ac24e86ab04c9045608a80f71a5e33fc6964951822a044407b8951084e349454d4cd7869631566b5887c84cb009c0118cd7061e099462a870c92a3009c0128cfd153634f445f8d17117a2a2c5418a97151e172c53b895114d6346c53783f7089e353c1a54951804e008c66b823b12a133f66b78a6f1a6a2a0c46288c9152e33f45474d6f804e008c6b78a6b1a6a2a0c4648a8f061e114c4c5898f11e623ac526894f1a7609ac3a68a769adf00a40138cb30e4e1dcc3b68761151e2a1c54587dd0d5622746b6ca4d11e627bc36e4c9d8052009c64e4d458fa235126b5cbe112d935a63ee8d678d561c226b2c6ab0e19358e35587dd0e521c2a6b0cd471299357e33c8d5d901a22ba6adc4b10e39356644d8cab13bd32ee4588cbb1165355e17b809a9aab1d944344d538eb221a26a8c49d0e11353e6a5898c9a9b14dc44d4d03804e008c39387771a05352e521896a9a9319742da4d199a322a4a6a3ca4313e135163e980769a872ff44a54d4197b21f746574d3d94f617042e28a8314ee199c69b4cff90da21a439387710ebe34f45478a8b0fba22724a8c267061e254467f84529a7f1dc44344d3d804e008c5268a5311e623ac4a5897904ce0dbc535831f074a29ba69dccdb113e2a2c69cc6491a6f12c42dc4d358b8229ea699c9751a63293c4c54d2f90d2347c696ca770b8a29ea68fc2311902347a695c8eb146134a644e870110c9349e4af892594762492692c8bf14f617045414d2387be113a690ca311466263a68ec7590ee634745454d1f95161ddc68ec23b14d5346e3bb8cb29a33171c53d4d17917622dc54185cd152534560d984409a27227c2a1889c9a230cc41eb4909810e05044848927947a249a687c727004e008c11d826b15160c3c3ac8a8e982322c4459867b182134363d2872918dd342e68389689a1313fc3044d0791e6293444f4d05880e0f5a681c26714d533f6013802507ee0d2c4b4896b19fa25b2680c951089a33fe476899099fb23cc47488eb149a2634522889d089a205c43d4cfb8cd633da67cc2230ede1bca67bc809115d33d651a8c3d0e1533ce1f3887c99e325bc1338cef91da2542676c85912d2293c50f4ceb8cde33a627e860a99cf19743024ce58fae01da671c87d19c328bc66fca4314813376655896898a7314c5264cdb919222743ee8a8e99b319a42da4cd78e4e1cd45478cd5917a21a2669cbfd12d133464f8870b199f23a44fe4ccd8c9a227a665c6490b69332633385b49937326c4a84cc78ce616ea662c7db0e3d330e1f083b699831fcc4574cbf89fe182a65ec8f112e532ee33d8801013532e64798a4d113932de47789c4996b231443649c194862702659c3a510dd32c6619896e995f2274656ca2d1957293c5264ca98f4a2a1a653cc75145932965188a33142d328e33885ba994323840a04c9f8c2621f264ec6ab0db9326e50d8a349933235c4aa8290928b28ac4a24c978fe21c7a64ac3b712ff23cc4bf4c93864232460138025068d323e3a98868991b1f044464c8b8cd21a92644c4b10e45321e48589a39456268a642c0871212236e46d895705213116622896a92b7160c53d48e1925623844ad8290990723244344c8189621d7c391885b0b6d31fe4958c7d941a256a63dc32107da0d0a63cc31f06fa08ec1a38c778e1a25a463aca4f13f531ce293807698e3121436e4c6f8d561b6a636c8bf10d9314628e8c5098d70c7c5268a5311e623ac4b4898b12f20d14227810d06e131a637a86f30a521f3c03b4c678dea1bcc294849298bf155462f4c6585461e82631c2470ec21c8a630c7f10f41317e17d809a98bb22f44574c5b846207da62cc51f0c11315e385826318ab27ec629ca4f1295314628f888a989f217c1e48604989b10e421b809a98971ffc624c8b9115d311e4f88c45948628ba621cb2301c22d42620c36f0e1630fe4bd8c3d9436280261dc343187307e437b4c37887219ec45a4c3582aa1812619c8ed13e930c611d836e985f14ac3cc4c2d8f262182615c49d0b6530a635f8860984f1fcc4584c258eee21a2611c6f70de21db41134c218e4e21a2601c00b0412300a60fc5970b2a007a60ec63700ed306e2058bf898330cdc19c801e982f1e6c3d082cf0a3e01da60ac4a90b6d304e17b81f69823202c404809a981f242447ec06311b623f2606c8d701b6302e46a800a98131b1427f879e980f1b14363801e980b002c601c06311aa28ec47d4c0186de2ffe5168bfd949e25d25fdc73d0db52fe63e487c700ed2fde27e86750c012fd6216889c97e71e945f8c3f710f52fbe25885b297db12145bb4beb89f211e25f4c23f04822f9e005808711b228f44844be59212021a5f1c87917c323ac5224bdf88da11a43cc4bdd8b22164c00f4bdb848e1c8a5ecc73110c92f5e39e886497ab088c37a4bd396aa1cc45ab4bd197161cc45c64bcf979e2ecc5dd872917812f3e5e78baf0e622ec25e7c72b0e7a2ee25e6c02d018205e40ab808900ed) (ReplayFast.packedGroup 6 0x1aac4f8c23b0e15228658a8e2f15ea192430686950cba2be42c18e31161a21b443489f1160a22845748e4f1ca22b941d487771c7e2b82728cb0516021aac39382071ca22c243b88af118e239564f78e5391e6287c18f88589ca32c1458086ab0e4e1f7418f8ccf847621643858ccf1441393e3b68ae506f2393618f8e4b847639262138d1d1c8f0dbc722ca531c8728cc4bc48a186f234d41d28ae115ca109c4508b010ed61d945788b09008e1f747128c531149228611d84270e4e1aac4508b090ee238fe2e28af091431f74450870b1a63294c5eeca3313fd27c6434872710da02345528a650ebe1d643b0875315e22c245728b0113e21e8c35f8d31063a21846e58bdd0f3e0a8c1938aec9a63160c43688690e4e1d7c578875916121d845728753160227c43d18d309c7b081c1a18cb118e134c61bc888d07be109c187844d1a6238f24f8c379061e27c41038ae91a6a38fa4f8c4850dc227c4474894d142a09ac720c4c9105138fe2e28ae09c7b273450f8a4d0bc6216444d84e30d521f6c3cc4e3b8fba2c1471cc6bf0f3138c632e8af915ea183458a85831c6138de3dd888c9c630e1c3248e311c6b23cc5268d1c9c6338c451689bf015a02a405388650e4e170c57884df09c216c423d81271c67034c2d44e318b8e2b82717c06900ca191c32e86449c5b08ec5724e2b8d6e2182714c0a9014e0de41cf812d15c1389e1ef887c9c4b1c9c3a98765160a2c24711c23b1c430c3c1344e1f8112019406781589c3b022c0448e1b880e10ea70cc0ad01561fcc70bc7bb1099385618788229c271f6c4254e1187be0d0a707c7db0e11383666983709c17165c0ab4e09874a21aa703cc470db53816319888e999b10846664e0391722232700c8b9111537fe52c8993889e23c647889929bfb0c9c1b84be197c227ca6fdc565104137e62b288289bef1f6c3854df586de37ce12b844c9be3120c36c4def883a0dc26f6c7a3112537ae11d870c9bd32ffc1b84de786660cd400f4de587be0d7246cca3d11b1303e60780869bc70adc15884549bc30c7c1b84ddf837a10942294ddd874a0a326edc3e1089d37661c98dd786420f841a14dd58ec61c7247dc8fb00c52f8e5f18a309ba7121436c4c0b864a235e46b8c0a9ba30fdc43e4dcf81c20d12675c58f19d5373604387eb121e276c5074dcb90c211d46da85f51115372621088a09b8f28ec4d4441588d2146c24c4413882a01c42094dc58d561fc45dd4dc390fa370651f8dbf91e629345fa4dbd819204226ddc5250a421bc26dcc24b0e4536de3fe824b0e3d36d662885009b1312e46c44db38a4e124a6d8c01d096e1c7439187fd049936be39d87350e5e2ec42bc8b789b5b149c24c4da19b4236b459a874116f136b63a6873f167936ae01f80430b7536a65c18747176d36866d08bb09b4f1c9c017803114f21cec3a38da5951a2a246d1c6b70de936865be87471681367e6ce8b7b0e8e2cfa6cec72d0e5e2cd26cdc64d1739307631c8c1c92e312bc38e496b92e225aa6ccc7f10e39365e3ad871e9b2b28d44324973883a113a488c973122221926c9c6491a3936461c388649b1f09141444d8d8cca362e25685b89b131fec38e4d8784621c926c2c69b0259360e118836e9b030b2c03b4d7f8d5208c438f4d7d911e223469dc63917f134d61d3886c93eb0e9c43542658d7e1c7208aca93022a0994222c37910d9099608a8a9304ca340c393838f14d61db43b087770ee62a1c5458a77151e32744f889f311d223ac50a8a4517e62a5c45b88c515362a0c3ee8565104e11144fa4d0f99a221e2681c37910dd33466558a3e91df1f7465c4265952604541bc8a6f04ca21ba1b5c7270ed61d7c4a7426586f20e0c5358d1b0ee629dc547836b1a05045654988ef022a299c1328a6f10da009c01283a914d60c7c1a3896b11d22534668886899af1fcc62e4cd1804e008c3938d0e92e3290c4a648ef952623bc1328a6f01ee21bc53d8cd114ee16f454188c5152e0fdc4b886191a69271652789ee92e3009c0128cd691df0454533826514de03dc0138025075229ac18f834712d225ac4b6897111e623a447588ef149a263452289c51a762a0c46288c9117e2a5c5478a9b07ee0c3c213844c9a7700a40128d3b0b6a29ec2c0858f0b52183c53f4d3b8c92347454d88b70ce22a5c53f8d1f87ee327a68ec427113d343e687826699b70c3c1354cd19a3e336a1b5c7270eda1d844fa8a8715160dac35587dd19a2327268bcc7513dd340e54d8c6d150616f453d4cdb8e4e1dac3af8cdb1a05253e6be8a8a84cb045453383a710de1c9c43680f7004e008c1328a9b18da2a0c53d85bd14ee346c68f876b0ebe345c5354265884e1c9c013802304ca230c4628a8f150627d4535830f04d6252c4a788f311d629344c7889f0d12114a4fac7270eda1d845438a8b193a1f74476c9f5113a23b452a4265884e225c393811514ce03dc5308a5b004e008c010826514d6347454788cf061e09ac4a5894f11e623ac526898f1a76114c02981b7025934763938027004634743ac87651a2f099c66dca8b1a2e2a1a132c8970e4e1db43b08773150e2a2c4678c9d04ca336a6becc9d150d35ee11187690de535e63dd888a9aef1ae44304d7584461da46b9c6b91ae31ee43794d4d8a6a35326b7c4b109bd24464788a3891cf021c47389109a93)) (q (ReplayFast.packedGroup 6 0xe1c7838aed015a02ac43c887d1ba21e8c1ef8ae91dba0cc44e2837512ea25f45278995145a2964432889d0e4e384a4e2cb050156029c552808d046208ec57283a305161dd44e24979948a28fc5198a4f12f228c45268d2906e93c1e67983271e0b2914781ce4306e13c064ca897c9dff1ae43784e1d90c21e643cd84ff03ea387277ecc3d0e113aae4748b091cde3aac4748b09114223046604efb9dee227277cc79707b93bde3ee8e669deb02240328ef3819a055a775c7c11d65374e35587a51ba53b263ed879a91d335bc2c788a111d22c1475ec5b309623b245784de794ca2a946f3886091d33ba407b8ee716223af46b7858f114218342d98eeb162a0e1c4328a2d1de6293c3ed8975116a22bc20d8371064e23a45764ef3893a1bec2c78089154a28bc51a8a431436290450087090e1e1aa43558231047621e45808ae50f463bcc6de88609de7163c05580a7154a02340818ef3074637445744ef385160a0c3b78223042e12ec4308eb306753bae3ee8eeb1de328c45198eef94a63bb6213889c9dd71f7424e80ab014e2994552886506f20e2c1c6838115ea2b945708ae90b86040c57884a9003e0854141828d04621dbc3878b0113fa1e9474c4ee99ade163c45085b49dcf35bc3198ee595fa3b8e2df8af49dbb022455281091b7a031c1eb4ebd8e923b3c5784d6f914202b4054806500d235bc58086410c8a1a944638ebd1d8222145848b15161a1cf42138edd113a3b865298edf946628c46c84edd811a01a43ee8e3b160a140423a8ec69db722e43fc88ae995b32b444d4ed39da6227a76cc4bb003600742398ed78676218275aceb50b6938b639387731c59319605680ab18c93b563948d691a62227a71dc7db1c7539863a1872b1cc22bc2768c2470e3d35be03280691ade1912766ccf31d7f33844324eb9866235da74ac7530e3d39b63ee8b089adf228405680a91ade3ae45868ebf161239b475b87671d2a2bf275fceb9161a2be43068ecd15e23afc58a8af50b063b3c2138ed10eaa1dbc5828ae50fba0e7444e8ed3995a2192768c0ad0152029c26f84e1096211ec58287dd0b8e2b8444e8a531466270c51885a917b2034c1bc812e9d9f02b405387270e62398673084de9d7f228405680a900ca01a475f4ecd9d723b2e5868ec98b862bd2763c4b70b653ae66b78eb89d8b29544138ec394362862760c8c50d4938b6716870a9d73022c0338a65011a01a43e086b90f361e64280801d08d211d41528c231b970cc44304d6f9142022c032808d00d23ae435c8d6f161a1f046e588110ea621a446286409c3b30641524dcb80ce019404688b7111a22cc70e841107860f046e5879e9adf02b40538ec1160a2bd476185c31ade2bc2761c7550b862bc2760ceb9114202b4054808b00ca023403486fb10223afe3208ebd91761a9275dc33510c13ae645080ad0152019403486411d6f231c3524eaf8f9602b405588c30eca2142754c6b704461d5c37a4ea78eae1bc2485c90b010d3a963a886f0935328ec4d484ea9c3f200c4574c658fb6385a616c7f11cd5307e3ed884c980f39141b849e793d2279a474c06900ca19145888c2d11523aac45f88c1161a2c241c38c1f180e29044748a2f17b22f5c7578b04980f217442d88a10c1a2a945328c070d720554580860b0f4a1e5c44183df07b5307e5528a651c3e17d46328c1e9c3f22845528a6510c230641e78cbe985b01a40328c2d116e22fc3234c2d91423a9475488a1116a3adc1ea83d70bee387c61645f78bee055475388609d6f228445a8b09161a18341988ae907023adc45d8b111ba2290440188e9160a28bc5ec4eb780d2019475588850c822a945328c1911423aca75ac0f706e13ace42f84ff18120f4c3054ea980ce01944448ea906621062754c889114201a403288b50c8a3aa403480650c8a2a945328c1f0bee3ac615183dc9d5f1adc5804ead8f4a1b62755c06900ca191a754c8611d4e0554305879507b93a9e5528a65180d3a963f988b49d471fcc4694ea18f461bca74fc3c70f3d3a761f6887c9d2f02b40558e969d371e8c3f9884c9d3323a452088789d2f1fcc4274e958b922bc25f1cbd70f4a2f8a749c89b1a621c3a748c6ab1bd53a3e63a8a3e9d1b21f41038e8b949632f41a14e8990423a1e5268e85949e284a741c8110f313a067288af09cff334443e4e7d97c6219273dc74910c939e63638c649cef0c7c1a14e0f893a383a73ac5cb15e139ce20d88231ce31f6c4584e6f91723862717c20718dd27164308473097523ae4e28974914301a403288a10cce19c432048a19c5e2bd44508afd11d62c2473785bf161a1dc472d4e6f8f7602b405588511186397a736c0ad0156213c442884a9cd702b405588c30eb2213a475c8a111d62bf2734c2571045399e35f8b0491d72c5457a864911d539963a988109cc71e8c36c4e6189622c12643c4a5190e021a475c8eb1cbf16fc58648eb91d62c1472ece511cb716f45784e51815a029c479c4b10ebe137a475c7dd1136294c47589ff0b7a2bc447985bf161a38fc43748f38fba226c52688f30b7a2bc451683791ca22ba472c8bd9161939661d38e578b822b82728c3790fba226c52988eb13fe29344798a2d12d202ac053831f17b22c3471f8e49046208ec57283a9050e2b840fc8e4f81c20d1a71fc7270ed61ddc5808ae51c63) (ReplayFast.packedGroup 6 0x129a245c0290915122601484888acf02942b34c638d86318a025c0230095012601180488ad702942b54569814a15a2072c02501c93f363b5886e9a5b010c6964db3806236ca6d6c0311b5936f601f8dbc8977010c25d44978062125a029c03d00a515ee056857a8aff02b42bf457d815a15f2078c02d01e103ce01680f2862f02ac18b431b81560c6a0e6c0a90399074605481d0809f00f402741d38152074a028c03d00a1317e0218c5e821300fc084425180820942126c0410499124e018849281eb00b407a431981560c62117c02f045d073e05481ce849f010412742538082094a24cc031093112560188494893700c424d422d805e08b2114c02f045108ae017822a844f00bc1134f69805a3da220ac0310829235635586b10d66002c10688d5147624e27e5c8550652082c36d4fc98d721f0c3794fc783860e442274fc58312191c7e1c07508313f0627e86009f7f19bc3004fbd89721c927ddc41b11393ee6743889c9f6f13f43cc4fb59092152c42844bf897e20827d9c4fd0d7e20143cc4fb18ec221ba7d7c04d09bd3eb62c785b29f57192434f4fa9809a04ba7d3c7890de53e96745887a9f471e3c3044fa1868625b6519896c9f3f08843794eff89223bfa7cec4b109b13e6e3e187990a361bc27ccc1ad07ad3e5e3de87bf00ed3e565fc888c9f270a6c1ea4f9189721562483c907010d3e3e29386f69f1b199c4594f8b8c523e261ff887c9f0f0b9c172836e9f0b10d47c1c653113d3e0606e83ff06893dfe0b883449207018c4ed89029efb34ac4324f7b96e617245c34a1b8c262e1250cca1914362792799cf3310413de63b6886e9eef1aac5c44f7589621d8c13248d991b2002a7b9c0f7093a16e269ecd3d07a92676515899c9ee312c41324f6f85b20b5c1b74f6d85420f524cdca3d13353dae40188b09ed303040bc80f29ecf07cc0f883d49ecb1e8c7b1c6b90de53d8674388229ebf184c43c4f5d8fba2e2a520ca43148221ea7adc80311693d663ed88b49eaf1f6c1324f55847e1acc3854f5385460f527a8c3df10f53d3e19883d49e9b163c2da4f4b83f20d0a7a4c48d0de13d1e25485b29e8b19c445a4f438b1e21827a0c38116993cfe3b6886a9e7b1e9443d4e858f4a3cd24fdce8513f53cee3bb88709e731ddc4374f3789f611e279ac8231e6721ec798ccdf14293cbe24886f09e5b0f741ea817b182d3cae3d1882899fb1e8c3cd47cf8f9e33f2794c6db0dc21ab424449ff946627fc3854f278e823852792c327085a0ee221fc601059e05ec6288076887b10fc04a843c9d133a245fa4f238e1e3c864ff8a3314a6227278fcb3b174e2eb45b2830f0842113278ecc4506853c6e31d863d00ed3c6613d827909c13c5e039807508213c563958865194e1c32789c36106ba06140784c6798ce32ee01886f4989b313465d808f01222ac47868e1b0f76380a786c8bd184d3c1e1c18efd864e3bee20e836e9db30c744304e198ee6382265dcf0d1c3222f465d8ed905da200445e8e19115e199c7868d3f1e0e3bec70b4a219442216276cce191e1a026c33d8cd69b57085c3794c4d9e223c3445e8d3f1c320cf477e86710b1e22cc4578dab189a200404d81af1db13c4645e8d529aaf01046ab4efd9e1a386445e87bb0fe6380c4588efd078631343ce80171b693c3e400843711613c3633c8c4a9e170c4c400884e9e13163c3024efd917a3bf44344f079092213c3e8857a9dfb22f470c88b1115e19e433d86670ee23bec21d82ed1c2d3bee41c857b0a46222a70cc8bd1c313ba61038e6d1c5d3b9e56a809a9db33b642dd4edd8036007476b4ebd9ac2099a483ca3b120d39b665883429cbb1c2468b86d89a530e1c1b84c1991a622ba504ca3b14112f361908342946322dc4574a01861e20a24f9c60d19e5270e39486d892fb28cc4e143d387a62182474ca3313e517de4748b0d146235bc2c788a1011602245328aa50b6625f445b88b3087617dc43083cf1a5230622fbc08b146223a4586897d116e35bc45088b30b1e0224457843b10ba17dc3c8860a92fb2c544508d6f11d22c34518863315fa163c2d9849d0b6a02a4053808b0112019c0328a65154a01a422084271402222444288c3161225f44378727179a218435487131df63bdc5828e1d9dfa29525e6c0c91b7a04bc079833106662f3400f8d2988de182a4becb09162a03dc2c7808b00ce2994552808d06f234a41b8897d132a296477d8e5d1022387272ece5d15e934a618f832715d22bb41d38edc940322846b7858f11d22c345188af50b6a16cc213863315fa21b44348e5d0e4e0de424e80f701122a945828d2902120e9c1d48ae915ca0c7c11d837112f6286c500870f18ca39b2694cb050e4e127407b8aa5011a006c06480c71a5212ec576876b0ee20c9c5808b0906e230fc6b44eb9884e2712755c44f1a660dc2694c3dd10c229363cb860a946322844748b0d1ade163c2da80f70b662c4405680a900ca01a430686470d4a232445f8b09162a109c4e28ae9146222745288a43148221e467987a515da3ae45804a319612163c3ee8ef7160a12dc6f349c5863e37441bd8f04934f1d9443749798f4a35a4747887892eb28cc4d348e99dce35bc2c788a11d7a3aac58a842711d203dc77448e9960a3aac58a8b1111d22c246b7858f1142022c044860d08820e1c2da85b312f2))) (q (q (ReplayFast.packedGroup 6 0xd1422783b7089a324409c813d03f6080c050830f06060a444ae89591236240c07386110b06178c496846311ba2b1c567876520c542662de8b1ca12f2c7c2e58b72a11f2cdc84790958b7e2d0a847cb39166e183c2c1908ea127170458b50918b7a2cd2847c64d155629ac190842107c2227c5298a5114b2390c4968981136623c41dc83b70bc63f1c09e813b03ce118c46c891f10da03fc846c37906e1422e2c588dca11310841ce8ed2a0f341e443247b58f6a018c503508784ae4092842c5cb1659420e5818acb181d42063a78b78a0fb41f4379507f8b1226f283ec1f91bb132b66568864a0f7376483cc25f089941de37a86f1059a089a83acdbb0af541ce5a19059178141c6187844ca0df0fa4836c203068541ae1878aa2a0d3162c2c4813b17cd419e1f08f1ea0cb1ae43e08799111622346289060a0c71ae43e0888b111a1bc429390618312190282fc8df124541764788a58a0b70c0c6075059861e0e3c22650578ea61dac5bd505594a6294452c896d130223c41a283b91f8e113c0b080b3031e05040739053922e24a2828c42d06e1413e4de8a5111353d8e3b28f62a09b1adc3a9871ca097151c2bd5049886210bc607504781ce237c48c5045864e40b2821c13d1809410648b88fea07f02dc2f6503d8ebe21a257ccaf9002e004c00a89d2a0770f844d4c30f1501266624589a9133140e6780836ea06f1aac4018b98a06b0c844de503391ba24a2818c921121540be7fb902d937a2942815c00b134926b627588dd1359342e2108d0b156940a64938be4a04f0e2c1c08b30956b0f8455a5025864e0dba811c2950f3940865d486131739407e33c867b002d40762a4855309bd406e80184730b6d406620e83e70899405e1518f2ca02b158c2af8c0e871b0e341c58b16a02706b40ac5011976e1d145a3500f85ea0be40fb500d84961c92805c2a31f2e1e6a804cf970f31401e04c854f200b1e8455282a4a007010c01f85b6a0033fdc58d4fff83861a4a7fecb2914022c5a7fdc0970aa604242db4ff9835a055a65dc02f19753fde216889e9feb2edc5a38e91177d3fce2ab867d012a06c440887150b6d3fc6017802d06c13fbe3638fed866621827f5c82f106e1e627f4c6c510c13f9e7f38fe90b92173c5914fe996ee173458e4fe797522cac2e58b7e9fcb1b0438e4fe38e821d2c5d94fe186be0d94199822880a7029c0294fdf87060e1458b4fdd801a003c19d4fdb96862db45ac8db117653f665d18613172d3f5e00e81f51fab14043d04fd38d8a1b1c00f4fd1857a1e6a7e5c9d30c2628a2774ce9d10f21e945a94db187da1e945628d6b10f535a6039815695bb00bc016836495b3010c020872495ab1e6455287d895a31e6c566c6f7153307ac54c4ac98e9621924b9c379074e2ca40e18972958b081c63d4ac18e522cfa55ec36106be0b2c1144ab98ebe21ba55ac321071e2ac61038342955b10741c1844c955313fc23c4aa58f320b0c3d04aa383860e6c22a4a99857e089a540c327083a0e0c11d836f14bf34cc2264a5b840a31ba50cc693143220a2527c31f1f95290e3978ee8947b1b046d84a3b8e5235a200fca91003d28ce53e8a3294572a645154a29950a28a2513ca95144d289654e8a24944729e45114a2194e2288250fca69143d28365468a0c93db2a244f649e994da27a24edca7513b5274e54089d28137299404d49cf94ca273a4e6ca63139900f6015803c80672974019498980422622029c02b00a5013e015804e80a300ac028404b813e012a024c09f0091012e01a804a809300d4024409b94be026a00bc0170135005600a809a8027004c04d401f95a2007a519cabd003d28ae56c801e94532b1400f4a2795aa007a512cadd003d288e55c801e94432ac400f4a1f9552007a506cacd003d27b6564801e93d32ab400f49db956a007a4e9cac1003d273e552801e939b2a8c00f40918122007a047c08f003d010e021801e8083010400f403d807a007a019c033003d262652d801e8127024c00f403f807e007a031c98900c5002e4c4800a929326244a4408793b6021a471c9db11c524de4ed89369237276c48d4901941a2402472ca0d11c9237e50688de92cb28344b248dd945623724e5ca2b139524f6515893c924328ac49049179456245a47cca2b11f11ad651e86b4935728f44d54957947a255a49dca3d1275245651e891492ab28ec4aa49419476250248eca3b123924b6519892c937b290c51045179486145a232ca4308c926ce52189ce9303290c4c0490f949e243a4caca4f139905d64ca8174930b26544c249b193d2274a42cca2910b1265e5138858925b288c42c490f943e2162486ca2510b11ad64f686b48b1b26f42c645179362145a482c9b30a2d11964cb846482eb24b40ba4087921e021a480c90d010d018e482806291ff23fc03148e59202018a005c8e50015238e471800a91bf237c00548dd91ba002a4bcc72912f131ae1bf8c6a9c7b1d1c71e4e5d8d563972712c3831c4936c600b8db097d300e45f44dd38e66374a46ac02711a93c563558f149f371ae47cd4fcf87523cea682c3311a0938be3978e2e9b6f1b0c6db4db98d8636e207fc03701fd318635f8c608623028c18841c581420712073c02501cd083e013820e8417009c1054211804e0842106c0270419090e01c8242894b00ec25244a78076) (ReplayFast.packedGroup 6 0x121437044e589ca081c1d98ff70c9243cc3298d3b21ed43ce03280670bee10444474d3ba1e6163c69d843ea1ef0ecc446888b0c72104444682c7111618e42fb83df1132192410387db076644146a5898d1f8e113487b830f21fe440a882c88d058e222c31c85f707be080c0fd82070fb60c842ea83b321c60d1406d80e121ee43fc881830f0fca11344c68981077232841db510380da439c59450ff8eca212287bc06d21ce2c92272c4e5086243da272c5d509c943c687890ff17e944063b58868a1ff294c6ebc96d1bad43c68788bf4a1fb2a2487dc6b90ded43c61f490f10ca2194c2108a5312da438c10385d521f6296447883e1089e1134050830f20522b1c3e58acea1f7294c4b690e314a2260472183210baa22341ef83450772036c07081411252248487cc0ff06e143c644d8a5911e243c42188516a1ef29644788516a1eb158c34950f38f822a22878c5d507d2226c272ca5314a2260452c88f109c943be3e0888aa1db354c54644e592da438c190842107c211345e6834507720edc181830903f6036c65043e9888a2b9453683e90c92163c21f8c1d0c720c841d984e50fb622641f090e7162e43ae0708fc721d3353c1a250e78b1e16d42d981050206055c305846f20062fe4872c6c705321e6a272ca6d15ca17545718a6b15560fa432986490b1e10fc60e82a70842139444e43e98842227c2228a5911e229444c08a5312da0f842108aab14d62b8c2ea8bcd0a2e0fa427246218842139444f451787c206f422743e987d20c841558421076d1396529896d21c629644788a5113020c8421083e1205211341dc83b7179a0d1404280b303b20504494892b127a23744b288e5041a1204188862109ca1e9c2b18516a1c70c841f590e181c60d1282ac0db03b23282814ca5911e229444c08a5312da0c8421083e107720edc1a2844d0166050416a90289afb246c6be90551721437e00b8013008143761a281630771436e0238268a1b3249c4ab8291077a02cc0a050d792ae2f92868c6b70f72434286ac6b90f8a1bda869c6b721a31d443795055972641545c750678f4e158c4105055966e0e5c55d8af320aa194c32890ad145e28e46a5898111e20c8421083e120cd2446103874512222f32867c2070dc135f648d8d7d1721432e5e187dd1779412e2e58b809afb2e4c19085d515ea29f459b8af31576415432486530ca2163c21f8637183a11146be8b890fae10841f090cb209622744c7898d12da26041a283b9076e02cc0b1890985c22422865c3e10642294c5288a5912da26044789067868a0ee42268fc7089e02cc0b0830301ce245c4854d7d95ea29f482a86490b1e10fc60e86390c6e35f44c78a5317f2412e44683df058e1084226889d061e1f6c5c68d3f109a412c2d9443f911e222c21f86049afb081c53e8af512da2f341ef8d7ca0ab0c842ea842107c20e3c82a889ea0cb43141dc491b92362d745a68b3116a241942df8b58a0cb2d445a7864d169a1114725c5bd10d22d2c3af83271c962d5248dc91b170e2eac59d8b9520ce2ea41cb90c91746419465e8a3910ca1d3c858d0ab16ed41965c38b3b172a43245d18397175a0c8486590b1172a195c32a8b87167643245d183970b062bec5418ac30642036c2e18b77214e294c8558865145e26f483290630fb61d5444e8ba5085e433635886b317cd42ae59d87270e721d2c5d290ab174d429e59d8d2b125a219435487270e721d2c5d290a7174d432e5c38b95167643245d18bad1fee0e5c5298d2b10ca1c9c83150c9872e160c57d8a8315860c84103874510ca28bc6a38d4b137a42dc1a386a90d5a1abc35580e301b62e9446b88fb090e1b842e187a716ee2e9c863c4b10eb63662833c91b170e2e542c18b3b20ce40ee5d188690ea61d945d2903b174d43164c28a58a0cf2cec222832107662ad44b48d4b121e26343558ba51aa6419a861c7530eca43065d287dd174d42c686083449237246c5c98ba1216216fc5e450c187be323285fc7c10ded42c65c98583168e42c485ed0b9176d42ee2e08b2ea17321a43a98765177e40ec5e250b1864221a44368379083a2ad41f089691a96243c4c686ab089a423e5df830f0eb22f1248dd08f123642c432685bf170942de1cb906f864241ba858c5bf216142d61a390b390a6168436e50b1a11e0e5c5c890ad145a42be6558ff6a15b219439387450e721d3c3a58b8917162dcc5c690ab8d6e429e2588d5b0f961ff439186f3214307a4126491b92362e7c5e3864d1fee193452c88f11a162ed4434886d0eca0de421083e1089a0c3c5e1491b92363fdc3268b9d2142429c5cb50a98b822c82853c8690ea61d945cc8b9b214b1f745fa50a18c9a2bdc55f8a7f0ca2194c19090a110da0de45fa842d156a0f844b48bfd12fe243c1b88f8707721ab43578be5016e2362850c6490642160443685b506f203dc216837119a7334c55a491b94a226cc52983210766246c5c78b9d0b06183c326892d0bc61aa42718d0b176641943e0888d11161e7c0c482c105ea1904152852703d61bda48dca551d86246c32690a1172e21a439387530eca1dac5cc8b9b16ea1f74851c565061e209a850ca5312da2ad248dc91b170a342c5cb9063213f1dac84ec5bd16e9426e2c2858711ad246e6858a5911e229444d9898114a625b4190842107c20e3c7e383b9179a)) (q (ReplayFast.packedGroup 6 0x186474e903b1489455e5ca8ba906422e1c30c85831d3a291451f8d2b125a32ac43286a9113a170c39387390fb62ddc6ad8ba4a2a721c48a983e8a2ab1c9c379515386420fb4216915114fe2afc57b8b850c463a7451f897f19560edc44e889f1a260b84329912ca2a3184c3268e9d19a2227a6cdc6231d3a28fc65585bf1b36227a8a1cb8b0fba2e3254fc4eb135e018c54f800a90e321c48a18b92a29f065c05b8140a29b08ec387514b8d561cbc36e5149833244ba8a3c2df0521450e4389143170d451619083ed1d3a21ec28a8c950c5e059c0b883b9068a27564b689828c5f18bc47289d4a28721c41f4842d211e2cda8a0c01513d1437600a8a269c1b04547068c90a11f0df419083ed211e3e2c5228a3f12da25fc86e508f95e629ec2ea832107da423c44f8a5314a225b47218cdf13020dc474e83b9032e189c897508f95762bcc53d85d50642450466f908ea2831944329832107da3a7443d8627192a23f44818be5140a450444e8a5314a225b44c0912f0771450619083ed05c21f941db87b3130625b45624c9586423252820d04101cd44965798a7b14fa2bd42ea83ed171e0e5c4888b89228221942e685c90e4e1ce43a58b1f16e6163c5c591251719450619083ed145e28b466f8d4b130232ac74e8f8b0772227c3138653225d44fe0ec82ab052144f65f0887aa27707ec14850d9a1b22f9289cc5cd171d44d60fd8c04a25f0c84837834511ca02cc495814090e30fa44388bad168e42f61c786231d3a29144b685bf158a42f45e4487187d210b44388b3b225644bc1c7832107da44d444f8a5314a225b466f83450b4a3a7289ac32107da066c1dc8983207725b4562903aa25f44ac59d85d5226a0e3c57d8a8306420fb489b912f113944de19083ed0fca1fa41708ba7174a0edc35f8759130626144b68a4b179a2b1443d81f91d422e8a89acb3b15f62a0c56185d5071e44c2899c321148a28fc4b6892d12fe0ee41db81e705220174101814101b60d22898c32107da44b4689912f94a629444b68cdf1302438c8378e9d077218ac891892511f544b619083ed1202241c495912d1d3a21ec315862d11f6325683782af192a25a2896c321148a28fc4b6897f22460ee2895cb3b06420fb45d4839712222e8c8948a2f145a337c4c08cab10f60edc44e87a3051e1f6c35c879aa2532ea459d8afd150a219439387390e9e1d2c2e3858f174a2ddc5d38b23224b1adc8868d891ab604140818a3d0ffa005401f48718baa0c841f686231d3a291451f896d12fe32ac1dc83b7113a227c17086490ca6194484a85bd224a2b8c5558b351202163c49585b3224612c41bc8b3f10e21f743b88b40a24b29142ea83ed06fa0b844b69124a24f038c1a45125979a41bc470d12303f6238284ac6510ca642543118e9d148a25b42ea83ed0b7e2b4c5858be5124e0df4891c32121c60d1406d8140a1cf1aac71e4e4b872e0c841f68a2f19be352c4c08e9d10f642dc5e690e3068a14540fd80db11f624944aa814112370a441de43e992360fa45ae8b4d16b62d4459890b916b210842228e4b0c92439c88e512196ae1f745aa50e795d229c42c7843f183a18e41d990e70b6a1f6c1938bf5223f03dc603511d8b822c62889c88f111a1f5c60e50b98b7e2d42858c75b1ab534ee35786ad11b10fa648d83e917562e1c5d68b3b15f62b0c2ea8d3b20f22ad481d50a78d7242e283cc3e108420c844b4897f19560ee41db889d113e066c170854313bb239c4ee86589a772cec5d6838f07c210845d48911174642c46ec8d3b14a6296469588f120f134ee5d68b3b0842227c324889d0fb60f84190838f175224445d190b1068a2bf454283b30b1e34ec21f888d183a0b1c2e1859b16ee429c4c78f1f0ece2122858cba9197a28e443285c3216135f6818819d06e10fa648d8d7d07d2444c5e5511b8b822cb288cc5850b0e236288bc6b7209a12dc633511583e20a92889cb4506fa2d1419085bf178e10841f09111156a2ed443487650ea62f0c4d48bbca223352c847c58f199725dc5288371113e03dc66543e99afa246c1f48b47071e423a887c3e121d5423e20e8b470b7e423c5e450b98f821bca847c3e1064242e44348bb7156a25a46a58bfd131a0dbc556823b211d139648789ef0db50fa61f484e5221e409c5a1510f871e1392886c4b10b6d442e04f80a304d544160988604a1ff0a3c3cd50f382620ee2876cd2b130534ee8798d3a89cb17541f4909521da194c328842109ca227419083e121d616fc878c32115a62c2c878896917fa25fc1b89031016e0ee2878c32121c60d1406d90f09beb28b451c8bfd11e237d2878cad3161640c48788976a0630dc47c3903101fd43c64c083b912120eda876c5d509ca3fda82ac3df111d1396529896d20de438c1908a5911e229444c0842107c2145c22683b9076e2f341a2830320a90fa61f4837d09c942be2c0890e9baf42bc4b444e587d243c42728321076643cc87f8649113244146eb8983131e43b444783df077244260988f08a2071a2422750ed9a761e8c3ed8321076618e41f0844d14860c3c8768a9122063072876d0ed1a8944161d990f30fb6223444583df1e2e18e45e684111a960b1c160898d220a1f6c88151078d7e1e6a881cfc7089a0c3c8815105909221343b8857b0a8a1e7287fc3e909ca375c5298ff6a1ef) (q (ReplayFast.packedGroup 6 0x25fc47890e30772113c0cd9079a2f607127b1cafb071e0fb45618e9d10f618643d19079156a31ec5d181f91ec546961c783ed0642294c5288a5912da337c4c088f121c63a741dc844f0c3218ac0c7912ea34718841f480b91e3e233a8d0c3ed06420e548ca8969197a25fc52583b91d3a066c30c912ca33f24ac4ae86b918121e7c27b919903f20d2406d859f028224b4040919d83ce0a42891c96d068937d6481895d07da0c846fa4f1f96762bec56183210766230c21083e1071e3c7c4c7898d131625b44c08cab20de2f341dc83b7113e423e689889d03f6066c1708c848c430c8431083ed211e2b8c5558b370c463a745228a3f12da25fc655842d22a20ee41db889f1a2622740cd82e117ca249c1bd9122a3371afc86c513399be25da847c62107da0c842169151211e188c74e8a45147e292c721897f195623c41dc889f1a2622740cd919b2266028c556519b806e00e41bb5133864228fc4bf83b705c20ee4522896d231a021c4808be512ba24ac8998587223205040fd9126a11f45448478b84a3331bcc37b876b092535ae6b58e9ca32f1dc44375195872a373a8c9cd6b068945262e08af29beb31ec8a48df49c3b1f9c2508e1d1821464666f8ccaa31f0c2c3d68822a31b00940138348a3170a3c3ed87e5052225744819107160544460529014a21f28143d948e18ea621ba310c0b9064223845a28ae3155610841f08b370c42192432686511672163c2da80f706f6332c1b88d4b13023c04871890914b22272846c391221d18861f08421155629ac190889f14a6294452c8e43130226cc47883b9076e461414786211672160c307813d027624b42de85e30d52079c59a84e308c6236448f879f0f822cf43558b3f01fe423455c4621955629ac57185d506f61882814c12b025a05fc0e7462186420f84210889f14a226041db8a5911e2294c4b68bcd0a2e0aac31048e181720c841f488e115ae2c3c5c8842107c20e3c8ab864d0ca619445cf91110b1e438c8148bf5199626044845157871e10841f0889f14a629644b68e4311e22f34843844ca1b31d7c6ad50ad8b7a2e02470c32111862384856842107c20e3c187844d131e26344c5896d130232ac1a28bcd20de0ee444f889d1a26058c0fd819b0c9a1f9455f8af721b142b61908b8d173642b432685830c1e10841f08a511a1626f44c089b317621aa41db85e3051e138c3e0879e91c317548ab8a5314a229644c088f1225223828c4c9a1094945f607b8231190123864b68321171a10841f0838f0a2e11345e683b9076e41bc18188e0a2af175419091571fee194c21083e1071e0c3c44e844d0fca263c4c6896d130241bc1a28bcd07720edc059816303f632828abc5d506422e345678b0708420f841c7889f113a344c2c78ccb1a9626048718908a2571e644428600a253108482cc3e120b14496355892ca15b33345cd50958a8e15fa725cff90c11366e8be8600817302e47258d9aa0fb1ee43785051922e039a6cdcba907da0c842168b8f1b36188c74e8a3f12fe32ac1dc83b7113a41f444f4e4b81720fb48288a8315f62cec1cb8911174642542ea8b87225244ac218842f1c9542562169156a0fb0b8484a5051a2b202e42df842d22a244945c240b98172294c4b68d2b20a22eac59d8ba9072e219439387450e721d2c5d18ba5174e1adc3e5907ca0a302e48568b4306fa41428c3c6f722e32a643cf50c995321bca828c3e9017242b45c78bc7168629444d9832120a245c45ce85830c1e26f42f186a909c6342c5d987c10f3e1e6454c86f3105e2342828c0b914a642b45c78b431c860c842de8b7f20a210b4864836ea0a3163c82850ada15a454e2df8b90a15b294c6959153072e16fc8565051a0a244328c0c6152301414607b9050a30b10848c1c3e11f8d41ee1f0907aa30304e42f3517f835a03428bec1ad0c1145ee4808934a2f31b1c430517789c61e628bac981131944ee6a58ccaa19308ec5dd50ab8e7208ec4328bff20493dfe1908f7e9beb44ec1de40b981722eac5d48b871bea2e5459d90c91746160c1cb83210b862ddc8558865145e28b44de8bfd0d5210b444e87db22e62e94381836ea2e71d546ad4df59bea2e1a484c321068a0ee41db80db033624226fac5d50b862ddc2168b3b072e2bec561832107c241e46ec8ab51bea2e8c8558864817302e47fb91718c9a44e65c285bf173943c63e088929eff0fac7bf46b58a2a23f205ccff722e244e43288653064243c45c88af315762e3c1cb842d17ea42b45178a2d1a962ff48188371204a3e1c0038009016202e411d8be5068e26f410386b4a1e3194432985d50b7e10b41be8bf507c243c289cc5c12271443e190910ea2e3454c5a1516f946a30f4387516d80060a428b5c3ef10f60abc1db51698f62296a81dc32720a121c6210916087d321c41f48b5d20762d328b3c3b707760cbc0a04c018e7208ec6008864a0772d44311903b22ce294466f8cf2a2cf2d3c6668b50a07740ec8b2c3831661458e28c857aa077108481d8cdf22b945861f3915f8386113a8aec58f22b70c9c665503ba0762d4285ecae90026005c00a8a20a077188c679487187d221c45a38b93217a2eb2438c87107d2456c1be903a9437188c50d503b90e20fa481d915b96762ce42169150a2b32cec8a9c5bf166d40ee43883e922a610b48ab8b87172a) (ReplayFast.packedGroup 6 0x26145254937827a04e4073491d9782375c1cb8c7b085a3fdc477ca531c8634ac812825b10c9236e1f4893711de2d145a0891d0c9223145558ae3064219fc1d991db08420f842228b390caa195c59b858321ae25a46a5897f1956243c4c683b7237e079c2268be5061a236a86bc3e108422aac5718321068a438c07080db21ae390c8188371113a03fc52c892311e22404183844ca1af10844c78a53089e46fc83c4dcf8722373a48ec3e108420c8444f8a5113020ee452c88f114a6390c4b688c50cfe11141a2844f02c602cc0c78b3701c20714497891d21f123be49b832107d2455c4778ad7161e2f0c21083e1071e472a477d1dd118a19241d991db088a23bc6a5898d23ad23be462832111de195432b90d7238e10841f08ab523920d148ca8ac715fe263c4c580db1c8632ac818889ca1af195c32a906f118a0c84647842107c247245e6898d131607ec4c08cab076e46fc44e87dd05222b2c58190d691df470421091c9191e262c4778b98a3bb0e3c1f08421160e2b3c462864906420ecc8ed8b9b0caa195c8ee89691a9625fc655898d076e0ee444e844d0bc20b84184890f17ca079c46d51dd918a0e3c1f08b07151e2b3c1908ab5179a0d145d881fb191e2ee45c6858301b62a0411d8303204a2f944bb88d90d6226f28edc6330d42222c4478181059e10428eac4cf08ce12528d6d02d113941ce0c086a10d4e15242be505d871e417249bc32107d219fc8398b4515c62aac5a18b41204e10841f08937113e46fc44e8d130fb61f7459f86bf23aa2cf43e091ad0f362cd4147874921db0edc8768864a3ab0f841908bd7145e352c4c08dd9076e0ee4100820923a924de1f0832114a6294452c896d1a5626044788dd9068a2f5c1db83b9089e07641558163031e045c10681c5126e24fa8e6c6690cca437a839d073071e0c848e651cba39647228eccc331219473e05280a3104d46fe21787e5113933963ea8ce4a113442c1038afea10f170c5bc48a1a3b602a405688a10d4d41ee5be85c3171941ce1f4838f20e62f0c8ec9086a0e70e3c83d91bf239e10b4839507b871e41ec82e8bc0a0f70e3c82e838f0842422444f8a5314b225b483d51db815202b435251d394762e2a893c56700c626ea1f5c32107d6449a606cc0d11f5474624387a7219d45ce35b9172a39b47448e991db15a62c2c21091cca3b72b248ecca3911e2475e21691c8a3ab066c64251d3871e0c845e08acf160e2df421083e10e9e21945178a2d1a962604655906f211e37628e8c38f23a2417621091c920ba227a8e8cbc116fa1d3c8445073997a352c51c898d20e5473e8df842d23a21f6c3ee91cf147223c48e451d1913a294c52c8d2b11e241ce5649072a39f2b245dd8ab5235a2eca8e6d07307c2472e4c7898d131625b44c08cab20de2f34847c3b9211e0eda8e4c3e120e1471e55a8b88a3832ad45cb51bf864219fc5e08acf160e0e5c21083e1237e47044328a2f145a28e46a58981195623c41a283b9076e344c44e844f02d2066c1709078a3832f041cb83e112222ec4210864906421c9c39c8bb90d6e356c25887db0b72447c44e51bf978245762e38b8ca0f723c483d507387c241ca83dd07b1781421e5e38bc3072e2b221f4d08716ba2cc45a883e9084247043268b4f237e33cc66f838322b947062108b512382227a8e2c75910dd1a36346844ea3870e6c43851c194a2337c67991bf8c462d32762c7e5060a3b128dec6270f5621e28ddc62923730fc443e51b58b7a2d328d7c3ef22fb1eb443d4e699ac61e947348c6ea2570b6c1728268a02b28443f543e9a10e2d745a88b3107d20ecc5ad91b511862d5c210830f202a19243268b4f0b1e45f45a5874d0aca44ac762cec5113944ae4618b570b1e2d743ed87dd16aa1afc895886109fa13fc2e58b19087a16d40648105144242f40fa81f305fa1e6c164831aa2fb16cc24e84b116aa1cd43ee889d14a62f748a6501596622d441c18421113e29644788a551d862cc41878ae7155e29bc226845307ca0f8c0de90150e9a15946fc88270f461f6c3f287dd0fc62d545f286bf0f3623f454c87a716a61d4c37950158842227c52c88f116620c3c22981bd089a0f8c1f291b714aa3b0c5298e4312a22b9c5578a6f169646bc80a84210e6a2d541938e4922fa0dc280ac8270ac6405447e88f7009608dc13451af95ce2abc5378b310fca1f8c8d78be522222d4c47e87410f4e20a28dbc39b0386114a8dad08716a22d648d9c5bf169946c611d9024846b1acc11a870aa35f1f6c3ee8b55235b1afc3e0875521921e6a8d0c4690a361252794c99b11fa0814794515f8842457a843c0b9168e46841c79086a3572e0c5c991a38b7a2eb2843cbad210e32f45258e9d0c462e4a843cb4707da2eb463d8b930c463a745228a4b1c8623c48d1841d210d46a647e81bd06062f928d2d1371759468605c83e9179646848d28baca34f16f45c151a597262d1c4618bc5061e0e3c1f083210b7a468c5c1898f1c8610741b8836f150203dc1188c81177d468e5568b4693d723c44f551a1817245ee5d68bc9226f16fc5c94f8f8d723e3c35c86f70de620bc3b38bdf09253d8e05880fe9e3f1adc3c046218d562efa05cc32107d202e43108ac315062bec59d8f1f17560fb48d18421071e2e1c8d2889f1a26227489b91a11ec6291451f8a4b12da))))) (q (q (q (ReplayFast.packedGroup 6 0x47f64018a8ca3f722dc43651f9834e073a8fbc7b107f2220a8fac7c50f8601da8f9c77109c147c6206840f00ed31ce446888b081a103c6394d81911a222c37981891b0147be1b891ed9e0221628f5c14d0c1147a61eb82c107b9479e18f91e587ee290a8f1c3e7135147864108ca510c9477e11186f2a3bb0c3c3a58826a3b30fdc1c782072329475e213831f1e0a2fc28e5cd4714293ca62b38f29136d471e1fd81bf08a9467e43d887907f60fe42869126a32b23a44b686db231b21541a14e699b923a1c7934d99834e0732601c4850b06266e8ec86d892f3088c3e287c306ba0d840c280768d072bf400a80131451168e3578323125913161008c0289871afc6cc44bf87fa1ec443d44898d5e0c8c4de44838f4a1aac39487dd097e226c24187091cba25e44fe8bdd005214446a38cdf142e31bc43d91cf104205cc15b80631a9a1a0c4dd84c50acd120e3ee84bf11361ca435587a5090614fc2618a17142a23a466f86d910f211648c485111336168c24444c38fba12fc44d853f090600ec44e918d033e1ca435587a5239e208448388e7136a269426186d91866291c43c850d0d06159a261c53f08b2129225fc7dd0e521aac3d28a5314a229544748bdd19be3b0c63786d9193a358c734887910f6473c15b81d70a2205cc481893f17e2082a241c7dd0e521aac3d284831136294c52a88e91d8612fc36c44838fba46543ee87290f4a120c2618820890700ec3ee87290d561e9450b8a15142623a466f8cab18de1b6464e887910f6227415b848302e6463447e916ca32b1ca48e78a1711d2374c579518d8fba1ca43d282e305b2358c4fd8822a31706a4084516d8a7e45160cf8be4a2630dc41718372a25f0354192834481bb0fdc1c8896d11d20d2c1a180dd01aa215419186db0dba1ebc3d8847d1809401642e9004a25b1d1443250c9802a005c01f508f8caa3042837c5c516fd24461cb8910a0cb1d3c432505d8e722192706c5551a5937d62e78b729ae71d9c6b94c958b06179a642ca2f10c9224646386330f76224246dc8db00fe2d042168aab14d62b8c1f68321166e32145a18c95113e46fc44e8d130fb61f7459f8df5148a28fc4b6897f076e0ee40cd8901010e2f94495895d227e31ec1a483eb06f2036c0a08583125a34ec4708b3c9beb1afc1f6887b0f461e9459e879b0ea6432264aca6b15c60fb41908a5314a225b466f89811d3a21ec8d783b707721864315862d0f461e941478b3911ca240c8cf8b3c990b2cdc5558ae307da0c8464a8df5148a28fc4b68d2b12fe32ac1db83b9237e344c0cd8be5127632126facaab14d62b8c1f683211d3a46bc315862d11fa37d44b6902722ad37d64c18a53077246fc689819b17c932e66228344992b2cdc5358ae307da0c8444f8a5314a225b46958cdf13023a748d783b70c5618b4481893f190b409c5eb834303b20aac106491b8e7a2cf2477c5c7162d02160ee820c80ff236c1f488ef12363214216807e810732e451f407f86fa417464a8e0d07da0c8403f9065192a383404289690105021674e862d235e18ac481895d07da1864190897f195637d41db91bf22d9020e64a91c71d3901fe041807f010a19548984c959c1a417464a4e0d90c60c84706505d9b620fb457f905d16061d4c8eb898f131a1adc4b68cdf18f621ec750c1f91d41417639a87dd1f72473a64ac3ed064219fc64a905d20cb291451f896d1c8625fc6558c7b20de0edc1dc91bf03f6066c148895d010e00dc1b8505da28a2aec8324c958caa344c6689144990b246c2168b07151e2b3c5c6837d07da0c8464283ed06423a7443d862b0c5a325448188fd140a1ecc562896912fe32ac1db83b9113a344c781c19b05c22f92642ca45147e25b44bf8cab18f641bc847491ba0ba246a48ec7a51051246e1f68321151e2c1c216889f14a6294466f89811d3a21ec8b583b906fa059c28a8903140a25b456287b291df236c1f4891d06fa10b4477891b16162b4c54983ed06423c0c32a865720ca291451f896d12fe32ac63d906f076e46fc0fd8c84a0cb195c32a83ed06423a748d785db0c3a187c1dc88fd130a2f9452c91be9e0723bc48d8b0b15a62a4c7818a3f1bea2e3a781c8ef12362c2c5698a9307da0c8433f8e9d10f645143d5862d1bea25a4832819b033a0ee47818982a0cb0fb41909131225e41948df4df587da0c844bf8cab077246fc689819b225935f63d2882092370fb419083970e962b245178a35145a337c6a589811d8632ac74e887b235e46341a191bf1efe1e8c3d581fb12360edc44e87dd2315246e7bf832107da463444c91cf11f637d44aa85db123523be5e08397160e2a3c56783ed064219fc21688ef12d232f44bf8cab14960edc1dc889d1d3a0b840cd85db22624512477cbc1085a2c1c5678b8d072e0fb4190834311de0fb41cb8321068a036c8ca889d1a26472c74e8a451c8635f28e5c397238f0c841f691578b4a0d127edc515126f240c887491d91b60fb419083e90cfe2474216889f14a629444a8896d1a56337c4c08e9d10f646bc1db83b90f461eac1be89369d8b455c5ce493782ce0c841f6918d076631ec1a28ac903f207ec5858fdb11fa23ec47286b9136e255448c86f305221c9c0408085060a3b1416e912f0ace09a430c8047126d455e30c8b8ea1f3187430f9048a1af28fc4ca85e29baf) (ReplayFast.packedGroup 6 0x16fc519434d997648fc54e8a2f19be00340078011069a28ac91b88b1115e06cc008800f001a199c33886791f96026c6798f0f13b50d3656e9237247e2a7445888af036601ac03786670ce219e404d8f0f1fba0d34320888ea47f2b7465d8a2d17fa32ac1bc923d863a109c1b880f710be364c2da523b836e03dc016802b0222049c5345239884e0dba65dd23715ba0de4008800f001a2ac4513885d10ca1c9c65d8a890e561d0c54690b1144548de56e83790022003c0068ab1144e217491b88650e4e484465d8a8914fa1d0c2df8a230af22a1291bc7f3153a1f6c778522b99563bb2908c011001e00345588a27006200ac2708a7d23f7170c53c459d8b3a26f271bc72719762a2256ec011001e003456e8a32984f15e42704add8022003c0068add1442309c1ef83f71c6e28aa7fdc745040e381e70388649d5706cc0d683d89c8300b401581c9035e0492613c00f001a004456e8a21184e2a74008800f001a2ac45138a65006200b401585c30b8e16fc5118a69150a15e40978f8d0cce136c0e48c5f115d309e008800f001a2ac451383930b8e29a418e8427005a00ac7204add8022003c0068ab1144e0c74016802b15ba0f7c613838714fa171c5348e41825e04ac0db80f71d5532d640087ff0135309e1988a75083610b46138a9c95632ac453883311c822b7465a8ffb00da01ac46184169ff739044364cb5956229c47208add066201b403584171ff632d45424ffb956229c47208add066201ac036841723f62a7453a8011001e003400f8a7d063a29740108ffb14da48443b087270eda1ddc5068a8914f21aac3ee84850aca2fd47448a530f5223a45ee892d0dba3d54900d09b1272082a7fdcab114e2390456e833100d601b420b91fb153a29d420e83df14fa0c745318a5d07060c3c226898f131a262c721898119560dc41dc8bf51a263e1405b85c1206139b639187fd049939065588a710022003c00683a7143e29f47368e4110ce2ac45388011001e00341d38a1f14fa3fec00f9201151a1d7c904c5c514f148065588a710022003c00683a513d20c3c72088670e4e0cc453a841d074e287c1bc831d04760dbc4bd8cef187a09a40238a230ed62a243558d630e162a743ed9201115d3fee42f80111a7e1d647fd4e41956229c41988a75083a0de418e885f10ba0044007800d197621a45448e41117e23144648a9d1456007c1f387a5212b29046654e4194fa2ac45388011001e00341d38e6d143d2ac6008800f001a2ac45158e41118623149048a692466219c84a922b14f148ce035802d0056486a915ca7d001a003c0088ab114563904462922aa4631ab435788d6a42301b4015802f05120a341758318a41329f4006800f00222ac45158e41118a39b62e08a849c8321a4006800f00222ac4515885d00de00bc90b8a7d001a003c0088ab114560c742228e411522489c1ef8e369c8339b453c8a7d001a003c0088e41246247961d4886c9c83204c7368a7914fa1b24393800d001e00445588a2b063a27a43be8207061e47944fc8d4712a632f450a826b06860f7c44687a31c814796242833d10ba01b4035801100de433c3d1888b111a10441e3879b0f3e20142808633245539b6393800d001e00445588a2b063a1dac3bb875f0ee221b454489e9141a007c1bc82071cda27e471787a3111a0f7c1a1896f047633bc18782629cdb0de44a9830f0476098a558c31d0022003c0068ab106f639b4511876b0eee1d7c3b88a8913d2283400f87a523c939b65588a7d24122a24736922b0e4e0044007800d117e232454e801f09061e945f88a8d148a1d848ec89e89cdb21b41fb8a7d24122a24242837b15621c9c18e8011001e0034908801f0f4a48cc3b089e9040e39b48675233a41212f455892330ef94826558872710ba0044007806f001a00bc8cc87530eda1d943d18a0d13d2007c9048a85246e48e44364ffb9ff616d42d98dbd012e12ea7fdc85f002200347fd8669097636f42db52398022003c00689e9067a217c53283f7061e48d454e8f8d0cce16d42d988af0756041462f5237917e2a741fb830f246b1f7479a52098b7a29f263bcdd314192ac6681885d19762a2453e831d006200ac008800f001a2ac426e886f093a12c450686ab2412038453483a913d2081c39783f7047631dc1a152098d560044007800d241227a4917c2070e5e31e2904ca7d063a217c008800f001a0ea41fb834512da2914904860d0c32188c4e98a850cba18148c58d2e956329e4558896f186648bc536886f246729f4008800f001a0ea4918c5c5143d48be42e8cbb151229f453c8485001e09541038da7219e452c3d187a5151a2a443f8879b245b1c7c178824c9563217465d8a8914fa0c74008800f001a48b40708a6910de0ea44f483f7156148b618e83f7068948ae2de8a84a45306dc34f52278eca48445445225861e2ab2911c71d24431c8c403824ca43f081c3a0830f232a263c226521d874e29a290dc12f0256068c0e752198f761e6284ac031005601bc26e909509c1485e54487c123314856404809aa4271e9400f52118022003c00687590ee61dc450689e921ce29e2907c0e3241b121c2408c04a4170c3c4f452098022003c0068cf313b60cc46e88a20a40f1e8c3d286f7151148164878a3ea3f73f741a691faa40706ac21d52018cce47fe54285c114f9)) (q (ReplayFast.packedGroup 6 0x2a746138649084e31dc534831f06f600b40158d1d14a6296472188f106e203dc09381b70d2e41542274c2798822a742138c7714d20034008800f063e0dec19e802d0056309c46288c7144e007c6d28865145a28e45fe88f106e203dc093812b036e0eb422982551ede16d42c09296984f310454e842718ee29a453e800d0022003c18f837b184e03dc1b8897b1e0230f451c8da70b6612747208a0d1bd6289c43285c317b21c9c5119261152137ae1a68011001e003443683a910d221844f487270d5237aa720c34d096229e42e18a9510d21c4c4304da7863e310454e837b084e309c07b83711e0228e44bb8e4118ee29a4007806f10b616042d789bd1b4e1aac546871d0e4a1c9c8fd8865152a21b41d490d9023e093435280990af947ee3dd875d049a0bc43cd4da7806200bc8fd4c279c82310454e8c7714d20034008800f005a00ac093812b1a5e16d42dc81c910b6160424e8c27013612e42a384ad1b4e283270bc3d713b5369e53c842718ee29a40368011001e00348ff89e9062e369c11d8f230fba385c54851ff8022003c00683a92496289a613cc41153a0034008800f084e31dc534831f06f60cf4018806f005e0264169850123fe289c1d68255252e21943938c2724a14a5e5318a5d145e28b44de8cab17fa2274689836f24da1c0c48581e3252b251412151ff81322a7419e8011001e00341d489e923fe01fc4ed929385421e828ffcd3f1aa612ea720cc41153a109c63b8a69001a0d34035802d00561f6c8ff81271a5e16e472081b7039205642aa809b05ea22741ee8a5914ea485e4788ddaa3ff310418f8a9d06f6109c07b83711c86294c8fec7db113932d617d8440988331dc534800d0022003c18f8667117622bc459927f05f631045138cb51c82047c08291ff0d493906532802d0056049c2dc81c918bd32d617d8c7714d20034008800f063e0dec016802b0256390407b809b196a0dc4406801f1e02283451c8bd898830044007806f001a00bc63683a913d2310435491fd242d49fe1a6806b0022003c006841b083a22cc45889db0cd619b4330927ea523276c947c2a1086e0f72620c8bf10d21c9c03788af11661f6c17d8c41151a354c406903d013615f40e48ec0a51b0fdc213831f06f6294c52c896d1c8623c41a1836f2517095c944c3f7089944d61019134a1c30fd48704ddb86f610746ed521585ea4852613c011001e00346d287431522288c018802b0eea309a943c89f250b344c4ee4c778022003c0068c7724be289a8ffc54b013531de63b91fea5070d340358011001e003420d841d084e276c54e88b7116222cc33886790cf649fe809809b05ea0f7293bc1b70d4148263b983aa98ef29f493b860d01c2042c18f837b067a49fc90483451a9631dc5449281117e2a742138ccaa50321b4434876d07554826008800f001a0f7c1fb8a2b118a223a63bca7d02160cf4008800f001a25bc4b68c33148a48245158c7711922fcc00f52098216482293fca7d24ee042c19e8011001e00342c789d30c3228ac904c8c5241149de006800f002249dc515927d87ee0c7c1bd80e124f70d144b69279948a3742913c7a5110531de1fb831f06f60cf4008800f001a21b443483ab244e1db43bb8761003e2a2463b8a78a4ef042c19e88c514fa4826436886907561ddc9045275a32621ea939d11917c949c61268724a4df0f7c306887ca4a700c401787270e72494a936c43506e249ae0ce889ea4d31ebc86792678a2221e2932c0b3027d45f61fe917ca4c710d407d8370a46f48dc5425261806200ac613498791ca261a92fc5c714f94976018802b0e4e309c6d3525b86e203dc09352598c5621e292bce2707ad4956008800f001a2b726d2c727006200bc39e87311b49494e6d18a8ca4a31bd4544524f9c4e0d8a926c865248b243c51652118022003c0068583242133d611d838b19ea2b22620c23b248a3102925c5c314f949161a6837906fa3fc4538524386f20a0a28bc41f0a2d3e0e2188f82a47748ec2274fcb88a605ac2264e37917622ba1a6cfcb063a490c71b8a2d17fa0d341b880f710be16d21a6cfcb069a106c2138a9d248a22ca8fec6ab23f949263f186511135491e2df8a84a47b080488c4fcb9f962a749218e37145a2ff4655923c9f97199c7e5524591763f2a908c67113a52ac61838f8710450d360068011001e28ac90889db066228845588a27070238dc5178cdf069a2fc2908d243242229146958e36a4230d34903c3e710f547ee85f8a889fbb106c7c6842715390d36008800f001a0d3400f885d1e0700c401792069c6f0044007800d069a007c5588a2710ba21945eb8e36869b0044007800d069a3c0c51588c71f973f2c5424f038022003c0068a33242247ec51c88f1145a2ff46558a2f1302352c66f92431fba2a74008800f001a0c745318a5d00423c0c4ed833114420fdc6e88bf1084e0dc41b78343089e05b4315889d1a26064417282b9181d3c0e5318a5d004210841f38bf519e645ac68983b9076e113c0b6862b11fa3c0a908d1fb145a32ac7ee8d1d153947ee7e58a8524860044007800d1562289c4328727242229f42bc91faa4870044007800d15620e1c513524188663e1c44e4fcb8022003c0068fcaa47f0a843cd52378022003c006862314653f761a6800d001e00444608a851f972ac465dca2715bb) (q (ReplayFast.packedGroup 6 0x1974008800d001e0c9c4ed806b0d420734781c1531e112a46006800f002200ac5388a8d064e276c8198a2b14fa18ac3168031153a109c6918a6314ba00845348a2f145a28e466f8cab11e221ec44e8d13113e113c22682db032a0ad46074031801a003c008802b14e22a3419389db206628ac691806b1ea2183453e86230c322a147ee89d30cc241b41ef9055144e29a451c88f100623c0c54888c124fd3c0e546800d001e00440158a71064e276c8198a2b1ea2183453e8623150a3f7430c89d320da0f7c691806b0cc241545138a69147223c47818030a0ab22fc69a88b30d4210e40e64031801a003c008802b14e20c9c4ed9033145621ec3d18661006200bc82a90fca0db00ac538834d005a00bc1b15055801a003c008802b14e20c9c4ed90331456348c43d844f0f4a06dc54888c10d4140ce1a6802d005e3fc620383629ea30044007800d146600ac538834d005a00bc7a8924f1fbb2a14691802b14e20d34016802f148a292c7218d2b11e229a454a8ff106c632ec1ef923b06e93d460068011001e348c0158a71069a00b40178f51148a34ac5348a951fba0d827a8c02b14e20d34016802f249d2a360158a71069a00b4008800f001a00bc546841d13b63d441b18407145648dc7138f51005629c40068011001e0d34016802f14fa2a141b08d23148a34ac5348a951fbb0e9c2e08a1e9ea32a342138a9d001a00440078fdd11762304515801f1e073d44544c7a51e061ae45444f518022003c0068ff1144e348c5348a2f19be00ac538834d005a00bc7a883629fbb3f745464ff1884e2a7445f927e951b2a34691c02b14e20d341bc8ff0951b00ac538834d005a0044007800d005e2a344bb897b1c863c046a389c1187a263c51c8a69152a0d841b183a5074e0f7c4f48a1f089e1134181830f061206ec0e181bf15222a1465d88c924ba354c5068d5515121aac5198a6314ba0084386870b0a822f9447e848722961b640fe85152232045c2d44a8d8022003c0068d23131e34ac5468a2714d300ac538834d005a0044007800d005e0d8492f8a69074627a4432874524a62a22546c36f04620dc407b802b14e20d340168011001e00340178361074a0e9c4f48a1f04762a346408a790b8a29f2809c61910f9385e4618d529a470dc40158a71069a00b4017836307be48ea65dc02b14e20d340168011001e0034017836106c60e941ef89e9089a08ec1878a8d152231de4648d528e431afc3904c278aca209a53ac3f320d929961f9834300df0ac4226406d8c463a72015cc7714d2309c037810506f60cf41a6806d00d600c4016802b0022003c006802f024e06dc8fc81a5034216d42dc885b093a348c54e88b3116a1f6c5328ddb1c2e276c1ee83d719761e2420c8a350fe6200c37b9283187a28345448bcf1acd29960378c7714d20414015802d024e06940358c2723f2348c54e88b3116a29f4542800d0022003c2da858f13a6183c0d0837b067a263c4c68d2b19be32ec53a8e9d145622dc5324cbb869a01b40358011001e00341eb84190fe6200c45b801f1976283270bc37b069a0044007800d089e376c1ef8e169a4731dc5348c2700de041453e8a85001a0044007806b005600b409391f90b6a163c4e9860f0b0206dc0c6831f06f6297401084270c9a34745298a5114b225b4721892d136623c4870837106de078c2f18c951bb6118c05b9033027d026e4788d2280df0044007800d14660034007801100de2a742138c27150a01ac0e78c7714d20c7c1bd802d0056049c07b837112ee390c529889f0c9219344e9858f013629962df8a268137351c6138c7714d248cc18f834d0022003c00683a910c216cc4f486a9093a26f46bb86bf15122834103872f216631e2037c34d18ee29a4613806b039e01bc5328861005a00ac09380f714fa0034008800f00de19c490886a90cf2026c0359013069a4a4418f837b1be710748f74cbb97b2289a532c02d005616b4093406f9be6309c0358a6500de32ec1ef9055152a22dc51888b3111e317c7d68640a0ab29f46139246a07324f41064cbb9be6309c03581cf150a0044007800d19764a0c92a8a269edf14fc3844cbb984e31dc534831f06f600b4015925b150a0044007800d1c86263c2268cbb0022003c0068c4d2466007c1d4920a9be7309c03581cf067a01b4008800f001a28ac20c9055184e2a1463b8a69005a00ac008800f001a48cc09380f719760fdc63b8a69063e0dec008800f001a0ea44f483711c86335c4c79071003d310618f837b148a292c4b68e4311e20d0c6f9836c984f01b4035833d184e10646208a9d0cce31dc53490391ede41561a68011001e003420d841d13b60f5490a88b4a07300b401581c9020a049a7b7c31f06f600340078011184e28ac1fb8c7714d23dbc07b8371138a25dc6a5915714f93dbe1fb802d00560044007800d024e34bc0db8a7d13a6113c30c8e41931a37ae66f8dd0988300340078011184e28ac1fb8c7714d20c7c1bd8a6314ba00b4015842718820dc407b8127036e113c4c7898b12da32ac1a2889d1a2649b46d2c0b1206131061fb8a6314ba00844bb8e4319be352c4c78a5317e237441a19289089e227c44e8d13057214540b682db032a303a613cc7714d20c7c1bd802d0056310454e8427184e19246d2869b1a3a447c0934da790b208ec81c4da59882) (ReplayFast.packedGroup 6 0x2c1474d8b15116e22fc5888afd0c463bdc4c68a151402158c36389cf04522a8c6198a47110643f43c24aa3815e2b94580885d0d522a8404e8a610db61b6471781fd09022ba446e90b3157a26e41fd80eb15462b8277bc85d0d52351c66f86db1c5e220c0fc87849d373a6c8758c3d14aa3bda968c46d093143ae05680a709c2136c389849d14762c1277bcef711353a6e42d80ad0152022c044808d0c921a7c57e85b30b6a19342398af90c0a1b1c06389ce9bff1ae458081130bee216c0458089011a1e8c3d28b11118a22dc44986bf0d8e1b1457e8b1507be2c144e78ef71bfe28ec61e8a5517ea2bb444d86490c9a30d457c4dff90b612742d985b70c92040c5708427070a070c6ff88a29a2f055430447859bca2ba2089c6b915ea2c04046808b011221a44368e9b161217dc8758b1111161e8c0898b151dee01a435f8785217a2c1436288a115fa1c9c35480ad014e12648e58af10eee136c572849d1c5e345c51d51cb8aca121441091cb0db143ae0898b151d362c2458084831ccd3a6e4508afd1cea21a2716cf211c59044e4508afd10d2044c5848e758ee22bc471fc5bd15e9386e05680ab1d351b8e6198a4710f1044e35c86e31622228457e886d06f221a43938b010f4a386c57483a5074e2b94570830f1cea1d7c582878504761f6c458841b236e263c4c58bfd12a20dd408982689c372c043718b1111422bf443688690e4e386c57283a915c2170457a4e1b8f4a1aa410386db1866291c5f8478596022c1440983a515ca1df479389fb1c7d1b8e2fb808b0112223c44587851162386c2fb888f10da222c43486e30f0a22c420d8b010f460f7c4508afd06f2022c044808d217a487c18f8ae507522b848758af49b07106c6c152cf8d3e2bf2966c7c3091e1e642aa8478a5071d5c9414f4f880e3d3a965c8f108994b2600d80f0a2eb10741938aad22ea0eda963c2a30f3d4afe1b0835d030a4afa962c33106ba4b0e201840500ed4b0619986bd06c20d7437986f5030a14a495fc2cf00ed4af64738a1098271b1c3c382cd18263cb295dc437101622d295cc76119654ade43c887d0f560fc447d52b5874a0e9c02747b38d9e1eca959c9b114ad4ac635e86f6a55f14ac0c48076a117162484552ada55618f478d8d4508122232955c88f1116102c6a252a997f2103c44752a791d225b48c686dca54b1d74951c2490e3d4a863d78df0a53f06c4084529da53a1a0443e529d949623c4881529b86664a6619a91faa52f22746898a6d05b62f92948cefb16dd401619a86bf06662b6419890050a3e11a4237871d0e4a093475492838eba1f6293fc029004e1b82930ca6715be240a92fc0210652237292ec6cf2319496e2168bf506de1f6c6c34a1f95c2005400b8013143d495618f837b06dd494e5988b5516ae26a45a4525186c203147894c73861a303a006c00d18e547c600691f0a39b00348e650c9801a4322672c00d19c947d600691f49f2b00347ca4979801a25e26c0c00d1b0110fe006843ea227003488950df801a437a805c00d2015405e0069016812300340485009801a4022047c00d011d00fe006803e812700340494041801a0102021c00d00852b660068ad8a037003480d47cf801a1f3a78dc00d1e353cb60068f2c9f2f00347cb4f13801a3c4a6a2c00d1a8930760068c1c98d300346344c23801a308a03bc00d00ed305e0068c1697f300345fc4c1b801a306a927c18902fa0f628f3c37d23cd492e28d8500a48f05ec0ab523b85821e7a91bc2bf054948460069210a4672b74513521d82fa056290ac381063e3c7678e8864a28b14d48a252118fb61f7456c8a0ca41716fc51451ff86be0d8c1d28228a3f7217c801c00d20052b7656e8a28a3df1afc392515783be090a88fc8bb111543f61fb8882898b121c24084c4a16731bc52d90b2a17f0814859c1fd180941b61008323068d41563dd8846a0671dcc6414d6b9ad631ea7eec6bf100e48fa551c30f1e4e280455185370acd3d4645c88b09b5f06a40ac4d2387e608241a54cbb8ce616d254ec4bb0b7505d6184820504c5037e0df80df02e92a561f0832114852a4632b889e951b120c00f4a8985fe212a2b5cd4d0ad52a162158c0e94fb180453cc5570f3129c64048675116929b60c98195113d29a6176831894c722d441788b294bb0c3c1fb8f3493a7113443d834d99be2632035c5c3146500be171802e806307840eb8342805f0b5c226402d8d7242fa015c6671981008619580118b0e26f2007c0b118090036006800f002200ac5388a8d064e276c8198a2b1a460d34016802f00622a742138021150a0d841b1923707be21f45228a4b1a5623c4534844f152a070c90e4021801a003c008802b14e22a3419389db206628ac1a6802d005e0d841b183df0042007c0358a8910f501ae0188a9d084e348c0158a71148a292c69588f114d2113454a830f074a29b2010c02b14e20d34016802f06c60f7c1b08031153a109c006800f00222a3419389db206628ac194832b10aa348c5318a5d004201ac43e8a45147e292c5ee8d2b195623c45348d13113a227c227844d152a0b6c3248195036e0e944648d531aaa32ec5f286a513d2283446c8daf0af21c3424f8a7880d700ac538834d005a00bc1b183df06c200340078011151a0c9c4ed90331456183453e861913a62a4454a83a71192)))) (q (q (ReplayFast.packedGroup 6 0xc42574c8f700952a86355870a813b0e7489640699cc22b941c1809d0d0a2c140348b0d1de244b2530c7a911f51a1621386ab0e5e08ec790870a80d301a47308ae50d0a1d0470b8b088d0b01a46168b09013a398457288a115fa0c3c34289911d86209c2b28e808d0b3984572830f013a01a42fb8383084e11341ef88930f462ba204ec0691cc22b941c187db013a294c695912d161a1a3c5828e6b16121d04342468f8fba2c244618c648d0b01a44508afd1cc22b941c1809d14a634ac8968b0d14b223c452a8ec30fb617dc2138e6b16120c3c96a8df91d0102762fb808b0112228457e8113011a4c9457c8d1d0c92163c300860509fe4b8c43040699cc22b941c1842711422bf444b80ad0156022c044808d162201a434287a516124014425884d0e4e23342fb875910ce1dc45828af10d5608ec34787e70fd2027452993251a3a2be4324858f0c024c8c2d9409d884e2a8405480a7013a29847218bdd24720dd43868329065603dc24f812d11ba2b8407d890a8d1f1d647168b048d0b0224045808d11422bf4588932915f201a47308ae50706109c089868516121d042fb8ae90fb638ec3cd84ff264e1a3c68e86491e111a3e1878a5114aa296466f8ec311e221e4500868f08a52ba67dc8f268d0b228457e8e6115ca01a42138897015a02ac802884b109a39d44664069962239845728383084e228457e86c9154202740338a6100d21e8c3ec900515d22c3498d8a2f145a28e466f8cab11e221e443d8f851a3a344c0b986270d0a0fe482d845295d3398457287a31dea2ba44508afd084e4014044808b112e110405680ab1bce39d44274ef58706081c18f83f71f49379e2fb8089011602344508afd0f464ca457c8de70666472c43d8a3f19563474324858f1de9472e1ef83e71ea62bb2802c7db0fe222745828a530d561cbc7fcc23b13fd379e995882b1bce17dc0898065003613fc30087a10c120f4c7fc4de78226379a730c8a115fa044c05680ab014e022c0448067011a472c5848e610fb64c7c5868773109e212c46187a316224c5c57483a505164c84129900526522be4430932b8b2e16544e753298c26343c9925317884e4c5c5228bf0a64302ac053828d03d20a2a98fc089011602344508afd23962c2473087db070e4c6c5168cab264a2be45fe8a2f1a8e218c21388971542027453085f7263e2c14355872b0fce1fa4990877515e2163c9948b1125423e1468e8907253a0fe41fd88faa6530224045808d11422bf49928af902261eec3cc879b09fe4c9c6c98604a64f0224032932700320a8c0ab53278116019c4e7815505494c963268d1ca64711bc25d5321914202b4055884f10961eec466531f82261d7438f871d0462091c25b9239139e0c7498ec59310c14c6e08988650e561d0c58290b115e1398605680a726362c341c38eed14a634ac43287271cc14c6e213889d23962c243b9842714a64c5c6598ae8a62f4c5c57a53198ee632ca98bce4312da02ac053837b063e49541188287051607e41d48e4f15c1472e8e592db95ea2c3445092daa397204c4508afd112e044c05580a9014e022c033808d0bee2bd498a8ae1075204bc97f8d351966346c46787270ec22bc458288110fba1aac8e587a30f36224c1ad8407222a0a0a98acaf51142170457e53138ec2094c14148a191422bd2988c16d089d4c3e088844ea61b0fdc985c31f06894c2630f861d11f94c1e408879aa60b0fec981c62d10f94be623d85a891434be458a842701524be458a85f7015a1a7c324889f14a226cc66f88a0a6034a3468e52ff8152029c032812f025a02fc07948a1815217dc056869f0c924be44508b1101160224046865d08822be430c90131ba233cc64a83df15d22bb40988d10a5fb0e1c1ba4c73860e31ca97dc7ad061a208a97cc0ad015217dc97bc6670d3d4bd637886f704f61e02979c5e310f2138c97252f18ea621aa977c59510c14bb63f292eb88662272974c0e1069530d62cb8c34a5cf08741b14cdb808e0e6c66d52e58f461e6277ac1130c0a21841988ef4a5c7033477a8337139d3eae42f859301e20d8a73dc3f9089935be29a85431041228605680a91ade228446288c711762c347d58e7aa5c313fc30052df861e39ce739844ca5bb0c3c22a4ee388d62182767c92f038939ee58a84271cf535be3198d6e9d971d2c70a4e7b962a2c2444f8a531a560e1c73d4e9b8b2e339a73dce7b15e23b3c4324ded880e37b271ac8651c5338d451641138d722c0403492d11c522c442fb81131dc62bf44508667118e2c545848e9b1d954b3e1b080bf1e25044e0898b0d15ea17dc05680a9259d4b6e2df8afca59f16fc96752d988e612ea96bc2b508994b563d1881711260f7c22652d38376113a714c5f71c513bde0aa83da9c5338a405480ad0d3e3bda875c7a5161138a67148ecb95e2044c7654e2982262c348758b15015a029c03486bf0d722c14580848316124b4426d84e1093a16c43ba8e2915ca08ec78a50eb8cce3bde57e8ee38226399e7718b0c9bff1e9437186d89547186443c411382262bd23c2c34d089d044e08980ad014e01a435c92d10f0a2c2446491f31cb62bf23c2c6b91602044c3c28af11cce16f457e88c5117e2c442418b148f0b37fc03486b925a22c0408985f710ba02b40538067097a138426d872710ce1ddc389847315ca) (ReplayFast.packedGroup 6 0x43ae0328015002e004c51550df89ba137c290849885170bb414550bf835e317a841c04d0515416e17c806780ca019a80dca1b10f14036193925a80ff095403f48db912e236a05cc33d017113be36284ee9aaf1d4c6ab464380ca05e403b463f8c7e01cc3214f29814a3ca2803c85524bd3fee1c7921e80ff225c03f4fd78e7e416a7d2c027217d131601384c499eb1ce467a48db867a236a7c7c7b91f1d02e644b80b889df13bc9664eaf86f6475a733c3971ff5355e8b99116962b21747eb4b119516420a54ac38f152929d61c78a74961b1d048e84a5b8e5e296a584c557200d2c1642d901a96031cbc8b44afd8ffa4a9257ac0a522892bc601d916c95cb1b0c8064ae18d8e4b1a4b8c80323dd0abe157919c91430bc488a468f8a9a4c8a1a9c1eb246d044e063918a815b019400a8013002e2832053c971011b01940098017002a2b62045c0651aad019e00a90de80cb228457e806716020d4c57880650ed6399a044c2270ded01964508afd1cce228457e8067160201945888eaf16120d4c5788af5015a029c2e084df15c212742588fcd160a44041d488b715ca2c5439a823b084e1a3c7914065811a022c0448b0d217a019c58088a115fa044c03283f70f461bcc57a81f90c463c4e62a8e5a98cb10b48124b0d86a62bc40338b0111422bf46328b0d15ea17045708ee5874e3f3273bc019043a3c4a72fc3f71cb70dec73b4e598c2633ca72bc46b092539461ef92149c4b0cdc4304cf186860d2c19280e695db11d42804259808e33c472740a995321e6a032caf511422bf472f8067160202a40328259043a044c9718860939f1d9466a425995ea228457e8259139e39641b049cf95ea019c58088a115fa0d5c2de8fcd15e1096657a88a115fa39641ae40a981520de4046808b011242f41bf932a815302340458089217a2bd44508afd0c4617040548a4521f902a6721896d12a23194586808d0116022485e8067160202a40538ae1063e4bfc1d48ae507ee0d0c1a281f901a6049c07b837323ae08ec12c8b15160a38947288803222d019657a88a115fa019472f40c387da49d2032c31d15ea228457e862301160224046806501860ce4064833515da42f41f68881148a25b44e78dcf15c1273e05480a7024d019657a88a115fa019c58080650ed6396a032c9cf00c931061f39224939f4c7c57080ab874e21ba032c8a115fa2bd472b806501e602ac046808b011242f45728af511422bf431180a9014e0fdc87e812700ce2c044508afd015a029c07b8c41083a2bb419b89cf0b7a2bc424684a909b537761bf8e4e8157023404580891bba42f40338b010eda2bd44508afd07ee2fc4522896d01560ea472b40ab863a02ac053828d03f20dec1a14e998eda290a74bc42718d634726eec06716021db405580a71bb939be3288c109c7f0e8c1b04e1b87ee3a2a6eec2231bb933161f6887a94870ea443745f7884e49521a8c2b70566098a116c1f3049901a61188cc480cf4b6c98a8ae111422bf457a85f7074e21bc0338ae50eee396a033d2db00d22c541a888b71622228457e8af50c4608b437192db0bee01a458a8351116e2c444508afd15ea188c11680671d322852033d2db00d22c541a888bd16120c3c98a8ae1074e21bc39380a9014e04b4116806711422bf408980ad1bf22bc43af8b050d561b6423d84db0b5e21822fbc069162a4b6c1a888b71622228457e8af50c4622f4584822d262a2b840458089011a42f42fb92fe86a34b6c1a88e970ee22bc41a9c8a11c7e2bf21a8c35316222c2496d808d011602241a890bd045a4c5457088a115fa2bd497f86230bef0de41d48ae507ee43f41038741232a29121a9c069162a39bc046808b01122c241a890bd00d22c542fb888f07be08b41a98ae5040e1d045218379232a263c50b92de948721b496d4353a5b64c548f28ae086a34b6c98a8d3515c108b62fb87a3045a386c772422da5b601a458a88b7117a43ac5884067a5b617dc0348b1500ce08b41a883530f46224c58887a51c3622f4584435380ce0ccc116835326262b941988aed00d22c5496d931515c234d445b88bd16222c241e0c3e7240e0d34912422da62a2b8496d8067074e4c82033cfa525b617dc0348b15116e223c1ef888b0f4602340458089217a0c74364806700ca0dec2088337078208b49898ae514863dac5824fa5a5b601a458a8b11266222f458487a51f494cc65888e1b1f4b02340458089217a0c74364806706f60fdc9988aed066e08b49898ae5040e3e92989d2db262a2b8405580a701160ea4989828ca6630fdc1bd831d25b64c5457080ab014e022c9038a4512da2ad41a18ae503f20ea414682830ec207cc129532f83d608a24c3c0d3024d10064c384009aa3354426d532d85461e6a651c58f194536566198d94a6574bfc5705327803203ca990c0a9014e04ba6fec41d1bf9386e0348b150f4a386c58451e78f4a479a98fc8a115fa070c1988aed07ce0e1420e878510f50b66227845505b20c4274bc0691d2e2c5298dc3e715014c5e1d2886ca5c7164c2c889cea3970c7c1b9505b890a188c6ff5005916e21a27dcc6af03ae1b6a77ad2bd0fdd3b964458b109b2f1fe46cb4e818fd222741718aa09ceb0dcc6a182669cd734c44514e619cfe227271dc77310dd38b631188789bcf0ad415d845498cb22847724c2d8566)) (q (ReplayFast.packedGroup 6 0x509e1c08864a84b18642f54843908620dc16854238c0a18040a684f700ed50861fb802f089a0d0c532825726d3090c9b4820c801f109c38186b1001d1ad61fb898f148a294c944844f17e2374415a929702da1ad2a0fc40910be2234161921d019e0f6aa0ec85b0f422a944504d4f889a353c1a14f9388123e4aa0dc8bb1f1936663538d990d3950663b88cd4801f0fdc1bd831f113a294c5288a5912da390c66f88f106de0dc46e88bf114ca0d1401881710a2a003a602c3bf07760cb419783f107de3012a0bcddf2221505609e8d3aa82743fc1db541199be327aa07c51b0f3d503618791b6a8170f7ca04c21506b9501e447888b0fa247c2984cab50d5633b287cca2f145a337c65591bf261243e43f18655113543e621891af21f2241c95b5309945a32ac8df8a2f19be46bc44f8d130cae241c5f29309256d326620e8c98a80b0a7c00a5403901e22c2876c42121d9500634f88410d414ffe1ed81ab02b14ff61ea83db087205629fdc755014d4fe644993f78816102403b53f5911e222c2058ce4a7e7147c3ec52ad918e4ab29f8c2a303ed373644e8d131b994b5e15d92d680df0adc03753ef87060ca41199238a7db260479253eb97f2224a9f4c3d127254f9e3fa87f700254f969f286c50d8e27a29f2c7990f3e0bd43fa9140a7c7216c5f74c1398262cf439c8bae98271cac3a28b3e80cb019460952af80ca4aba95ac06525694afe03292bea58b019496252ad80ca4ab2955c06525554b0603292c0801b019400651f180ca47c28e6c065239933960328ce4a3eb01948fa4f9580ca3e524bcc06512f136060328d80887f019421f511380ca444a805c0652015405e0329016a0130194804401580ca0052009c0650025005e0328016a03f019480f47cf80ca1f3a78dc0651e353cb60328f2c9f2f01947cb4d4580ca351260ec065183931a60328c68809f0194027405180ca014262fc06518bd01de0328076982f019460b4bf980ca2fe260dc065183548761ed83d5035648729f0c5850b0e2fa29efc72b041231bc15d8342a7bb01940338013002e00540218720a7b71aac39586d8a7b31eec3ce53d787262f62922c321072649145ec53d582f605629e9c2cd06c54376032801721b93b9e03286750cee3b9a9e8c0650446477c37a8529257d4f3e2138bc4a79b21541b953cb84762e9264cc38719314f2635086a50a4615f264ccc9910c94f1e3338f8d115e0bec21d92ff034a16e426986a4a78b01943338f8d115e10e462f85b30b724f0e2c98108a783232469f52c380ca4b0a9dfc189082d4ef61a69206a777245449853b9883a32629dbc06517f21e6a9dac0650b2a01dc60e84f30c010f16032840b08120f1403b8c1d09ee181a8a0c065002e45029d9c06523e21f2c7974f319e6220829d8c551275f163c3058ca30c024eb60be92cca75702fc08453a9886e0f5417a88b49f3306cc7cc53a786fa08ec39786ab040e1b744f789f917fa254c65e836f04c6110c1a153a590ba1c8c7f282f90499401e18791b7165a0e9c3a0844d07be3f2c5878ad7152e1aac11d93a516de0cc41ae8b9103f2098c4a6894b1a8e31d45fe8c6f0dba1c341b787a70f52116480388fea74b1aac6ef844d1f9640941f1897b1d8630f4386870b0a821f848888be510521e9c47e53a391464e866988aa09cd71f747358d629c0f1cf4703539f8f3e1e6417a82a4a73b170458d539b80ca0054009801713b54e563cc93950f394e6648a891ea72f01943f990090f3a22c49cac6c727270bcc152539180ca18dc31c91f11f294aa603292a911154e3e03287cb1e5e36029c6c23b0e761c329c5c85d10b606c48bf53898a9a11bc280538780ca13dc03b8635028e18129c2c7610e3d32263b18c88a7070ce419b8a20a703203c45a52cd83524b329bfc60b26fb0f443cf537b85f60bcc3cd53798ea21c7a9bbc7550e3d4dd60a683daa6e70a6c3cd53718e562d529b7c4ad0b654db62e38b4ca1071dd4841536b8a3214943cc5369928224e29b3c58313794d9611d823f04154d8e1fc830d0899326651c88f1145a2ff4517898119be0f9c1938cf3240e46bc81283b9076e14540b388fb005e077c64c52658bd6178c0cd9264a6c319ac9afc7ff115d4d763ba8850a6b7153c3cc53598cca19a485e5357820e023a9aac1af01a109fe032827f009d4d4e1548310a6a30ea47d4534f937a332a8b1c54522c54d365288bf4a69710b419383768203040404753498afa1a729a3c3e916914d1643c934399a234729a0c48316ad4cfe15e8316a67b02ec09f533b837a444299cc4851bfd4cde5fa8cd1240d39762428e5ca66b10b4999c9bd14a222920f2c1e505214cc6903932b99a23fda72ec72d1cb94c8e1938b48a6430dec6f7531fa40a21e298acb6b16ce2ccc8f38b68a6272d9c1038b32a4a72d241f39252a5ff06bc21d52e38c1618040be8156a5bf01c432352db96d61e945b340c381c2030a966c0c702ad42fe03288b3217e22ba963cb1916924a961c2841d22c1497e396872916f9496e5ab8b4d16aa374c5a550c980ca004c8645237840e396a90fd1d71715270e35589c2a3af2e948e8c5c1164d472650d8b870c322e528ced18b0c1618040be85230c8d462e2a285190afd45b620a860b0c0205f42938646a2d304142da5145830a106288bcab51a9e472288ac67919ed) (q (ReplayFast.packedGroup 6 0x55c62e58b1eaadf0fa45b8556d975a55ae85d8b92aad316f45d455678c6a01daab2c5ef0cba191caaf956386660cd4801556196c22e4c46d8b4caabf061c0c48362aabb07dc048555b8aae005aaacc3e1281d5556068808eaaa71aac6ff50ab96de2ef45e390ab1689553e6798b66a363390c695886516da2d0c8d88bbaa9e3180c29394f1036617c4337953b002e1262a78c58f0c06149c8ea85b2a8b30beca2c540f96de2ef45e189a916893996732860a9daf47c476b4e6582fa06ac0ab4d69a1e2102420583c3281e01da301d4f10dca4dec6b486032aa6553c0d995371cca1d543b3848d01262044aa485fb2aa93996aa781b31ad253c4372937b2a6e554c30195332a92155c00b8a231cca5512aabd2c306c55556a9b9002aaa719c4aa75551a3ce2f12aa7cd690c0655369708c352a8f00fc02185b8a9e335a4301841529e2345c9be95472a9222b42ab8017092e28cc049954b21ba19742df8682aa971dc43af8810aa931e643ce885b07a21822aa3c2fb17be02429bec6010c0e216c9be5545802654e2732c7651cc935a66b486e526f6180caa281b32a43163ca9055459ad21b949bd860325c254f426795431f8200fc2dc4fc18b2e3f0400955438356023c2cb8604aa7b54cca9e84929ad3180c6b45541802e004c02190c9194554fe5b88bbf178a2d745ec8321197154365d98bc9178e54345dd4d69882a53c4a9d8d692a2e1804584855725a201d49ca4d69882a35a400b86090932216ca9ec075273d54ee17d9023272954e60498a270b92197434155378026153c68bc5971a2d54d60189420a9ef2db45e494f7168554ce28d8469092554c65b487dd16d554be5b78bcb168a01fc5ad552d96da2d6419083b8aa5703b4068552986420f841dc4c93992629caa93c099087554969898b48aa470e045ae55218cde005c0099002aa3f0fdc7fd551d87460d7a938c76124e1546e009801eaa3319d430095178b2a165c04955158b7e2d926b4c017002635a424c551382f64b32a74c0c129d154462ca85970121543e5f09206aa1b120c5e0550b972216fc5d555098b7e2eb2a83c4d70a42126aa82c07300ea105aa81c4cf08ce125aa62c3f716a5392e10c82d08c07180c00e8e4b298a1af437694ff2a0200540a981b30c0e13dc15184930f361d543b38810aa030cdc17b829d853a07daa7fc43708720052a62d4c51c9553be04e8b469c97007400c94ef10b61b9424c841500e6392c30054ef8c0653bc267937b002a06cc9bd8015035e16e2a7ecb6d29f72d84a7cc5c7163553de03f8b58a9eb409c43254f3968e2f245ae8397168e2efc6008bc8a95752ac5c954ef803a125c24986bd0dda01cc28d94ef29e306cc0d58606a9df006400a808b02ae0bcc304885f03ed53b61f48b6ea9d7086403b54e982f2055a53cc54f14f1539e1908d488c0713f430154e5967e2da482c8b54a9c704ac096817f01e553868468b58a9bf2e945b48b5523062c9aa6dcb6b16ae2e9c8468b28a99b4f2c59d4603a99a536c35e8a79012e007400c858f0c06055c039849329bb133c2d954dba99a025c20a8019003a1264039815700ea181c2ab9394a9b319d430354d7862e23344265409874a5022a6ac3a506b9534e5da8bbd168a2d6c9d3c31f274d479e5a38bb7177e479c5ae54d18d862182a67c25103ed533627e8ae0a997170459254c986ba0d8c1d180f0a98f0c7c60054c5882a2b82a61c40b00ed53062908492a42348443ee86bf141952fe0a6818507b552f63d18878951b2a344f654bb80ee13dc80454b986621e6c3de8f9726eb4b0c9ba54b7835e06a41ee54b585ee1102a59cbbd0c322e62a58c12f1ef2014aa57c207071e099aa56c72b1542329c43254ab8b7e19745d652e18b2a4b82a54c85b0d6e529e2db85b50aa64b62a52c6690cca515e00a94568fa710343e9888c9fe30cc47f854a3a8560d8aa50c7f50fee4322a4fc84d108e0ba415e8769062d52761c98ebf17e5526e2bc86a4a9331da49e8549790c20ccc19a8042a92b21741b0545d8d6e091ca2e54938d6e1c743928757049952463b1948ca91f164c08385baa91b1afc4018d5aa917200c8b954898d6e1d5ca43c21718cd521619a833328c9520e10f8364a90316cc2da84b928ff041486452f399be26cc979547da0860ee299dd33b08a5441e3d19106a8f71adc3ab871ea08704e48215479873a41c2a19c4b1286551de17b824ca8e719eca39547582060342a39c67900cd4fee35b93faa8e32cec3a58ba6a8df0fb4662946d9bae0ee2a35c41b20b22da27a8c8011ea151a64b382d8a8cf19ac71b542f802e12cca175465896e010aa31c5c70b862c72a30c3f7089d517e82d8722a8bb1d5c391545b896e1c92a2cc2ed1099515e0098017144951560d8944ea8a7155c0d982fb0029514625c8015288d513e40388052191213e3fd87fd21910b26427884705920c5aa26c93d11fd512e27f939ea5974b2c5255449861e3cd2a23c4b70972004c021544583020732a21c679287551063a58b3ea87f33cc1dc860d220950461f3916128222632a1ec04f09bd50ee40488b4a873105c0399437830206242be869ea86b1b0c360803ea8671d8c3905431901a203c864542fa03e16442dd53878cc64e1aa16c7f70626212a9b4c1d705ba0aac9b44d599ab21a4aa15c33506662892a14c0ef06bd) (ReplayFast.packedGroup 6 0x1b62803c41d0706390c4c79006ac831e941e0563f9e0e58f68998cf2ac77478c59e56399d5a540caab5637966e2d3454ac7a5152957b61878e849d5b135c3b586e51b6654cc376919900e63ab47a15565a9e22e2aa8acbc30c462e9aa78d5ed17793bce1b1835d074e03c2756c85f0c12366c77944d79d5a135cab28db30ede1d9ca7895152c6e53daa8ac6332c6e55841f49514ac6f18cc468800caacb135c75695650eaa36cab1ac8f120b158ceab18860ac63234c7b5556589ae3ab4ab287671b6558be9958cf2aacb53c426b860d2aca2eec5e48bc10fba2f1cb16cdc116d958ae94d835c9b8337046795565a9e2135c75695651b6557763ed95dcaacb1bb439384cf0ede55947d686490cba0fa4ab78b3316d22dac5a487dd2c4f0e5c65655658b1e149cab294dca9e353c426b4f0784763c1aafcc87d07ce37445a455b3866a56caafbd5571e8a155425d55f187ce0fdc5a455eb866a289aa9ec58f2be1135eaf58ead0ea257dc26b888b1126589c372953d11a1573e813962110ca28e447895cf2c522ccaae7c8db16621084a3c553d9f6654cc249953d2bf201cc29080192b9d58a62139478abd73ab4afb84d71116224cb1386e52c521da4af556299116224cb1386e50f0254cc7f55627899e1d9ca8988d0ac4b05b422a562396262a6c5b88bc519322f2ab10cb6b11b62d5ab0fc0c7007d586620e8b70998f163c663561596de2d943118b60ac2710845b455318cc654c4303560babd2226ab01c0132a8b551451155bf905e20c435144d79d5a135c3b386e52a6654f43cc879f0fea584ca0244d79d5a1b94b0c84d6aa63068435144d7abee3ab437284d72bd529f627e8a7c9f7f1f6c65644d78b1e135c27e8fbe89af57dc75684910e4e1dbc26b95db0b1e582c37686e52ae61924b01956f07d254c4adf5603ac2a0d741b183b101de03ac03b9603052a5572b0ed4052ab9135eafb88cb09ad586ea0281f6ac331d547d995332bf2584e2c78d9aabd754cc249953d0f321e7cae88073003257ac04b8810aa271974a89560b9d5a5414b059612ac2f0c3c8ba561586660cd4abc9614ac275414b098492ac2b0244b01561388263ab4372876f1e860c741999612aa27163c30295130b71576e2c780972bb619cc30244d78cba135ab09c3352b615846b0686632bb61812b07c65d1f59583627e865f0c0155763cd905b2aba2042b05c755092558261db96078332050296ecb3b25ba2e9a15ac827056a2082835cb1f20d62cda8a3c3bd228e0ee2b02c0130296575403b5603a1ba00549cd90eb003e26244e68c98ac0332445374125875a0492ad9c379063a0eb419995b2abff2bcc53d8b6127722e32afbc58f2bed57f6038814b01220a92afdcb6d16862eec8f18bc0abf354cca9e95d1002957de338860129ba54caafad44d041557ce1878b3c95cb02345728ad8997332e443255f18cba1802af7c0bf007d3ab62c78eacab9f198cae755ed8c462e92af5c157280a155c30355d18f320bd43cf55bb97ea2d9a756d5bb2ba23ab43bc55e9abce1f747fb8b6aabcf3fdc5b44ead899e5702546c013151918865db86211d592a3687580ad002a2a34a2b55e5852a024412281f6abc70e041a255e1802643ac056801513da007c3d293daabbf084c0fb55dd96de2fd45e555db812a2044adb55d9812a2042aebcb6b1d3a2d5aaeac80b052a1e6aae9c151011d554e5d98bc71776554c5e055d18d7e3ecc6d68499082a01d43cf8d9b280a4e7aae7c6070d3e06840ab55cd86be09ec1b155c19b5a5702addc58f2b75572e86283b6ab930fb41de55c78b6e02fc80155c58d8e50143cd55bb9b5a56eaae1c6c705321e7aaddd5bb0eea125aadbc14702a256dc03b55bbab76133cae0c499082a01cc30492cd0b6d56fe1f48b6d16e2409c6564d319a622fd2adecc47229556ee8d0877f0fe238e2adcc01322824e6c86e90bd13da0f9c48855b7a1ca023aad8ca0d13d2276c51383872b6156d6a748362ab6728344f489db144e56c620e8c00ab5f133caab55ad883a0efa991c31f264556aea558bc8ab532ea459595a78b822e3a2e4cb5f0b922d9226bc4d70d3956962108b66892b468424a85270c01568e2108b6eab43081c5ad559f8026055a855cb6f178e2d141c5841d215556369638b50aab70cc4ac64b098eca1dc424a46039612556c301559d85e60bb4168555b88da11a42ca879f26f62f7c1e8860b0366556aacdc29b0f3d56662df8b3a9d5b2edc5e28ead1795565e3b4877509295656430959386720cdc80155918dca2182a79cb5d063e53caac7c1130b71563619b822aaaab21743639554aaeb1fcc3cd55578ce23eb29bfc3312aad180e3018b091b5a36cc37284cf0eaa1d9caba937eab174dec14d879b0f3e562627e8810a6ff4dfc2cb85f526f62b843cc809310214dfe9bd95852b1213f49bf5589a6f616e4ac3c1af219155de60e8409222555d630194f18ce255d2584c60329e21b949bd9577003a399458481b3002d55de301957729e21b949bd8db30eaa1d9caba95858be21e642ab8810ab0712ec2dc557f87d24e6aabbd4f10dca180cabf9576ab0334cca065253a4a62d6aabfc5f1115a1e62abecb6d1d3a2d62674cce9002539962ca8e64aaf70e2c600557990c23fbc19a808eaaef180c2c795751ccb006c27f8e64aaeb36ccab9c4cf1f59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eaa1e4c3c92ab60b42a9ccb79171217145925233a48e56d214ec29d08da11a424a51a1969a081c59b4c47a5860f52584c5bf14fb170c5bb44cf8a92155c42644958b2a366c53e95d1002d0f2e45e8f0e853b133c2c784d70c0612548d08c350c021814a11966f189e054c1e582cb053a22d43c88860853b146c58484fd09ae311c363829d2c39311e28d8b0909fa0244623879b0dca552a8d0c4950b1e135c30196692342102c20480770a36345c80151a1a4661254338860309ae59a42c795392342345cb2e954b8d7e59528d0d5390c06135cb3484cf0b1e153c77c91a10ebe4c1c43055398c06135cb3484cf0b1e1b943a98a7d260e35da919c4cf0eca1dc424b44958b1e135c3018f531126125461a9678988f2044aa587532341125633884950c06135c7a984cf0b1e311c9198d170c12595435f83d387a61e7a919c5fd23420f5c3af83392ca9311e24a860309ae3d4c267858f0dca1d4c74185fd07ae20ce19c91fa892b180c26b8f53099e224c78684cf0eca135c3b891a11a2e1dcc91980930122163c24a8d9b2cc1133eb38858f09ae48cc301847b0e4e20cca9c96692b2e1de426795bd188e3be468b86091b36289c5108091141a007c04983cb07022f643ce8a2f1022351c453888b2bc1311eb2e851b27ee59a4aae8c472c6156f6b3895392b2e1de4267860309ae20ccb3495bd1df2224c68b9630ab7b59c4a9c95970ef2133c30184d7106659a42c78a7d2b7a345cb318799114e2254b1855bdace254e4acb8779099e180c26b88332cd217f444983d7067258c2acbc60309ae20ccb3486490b1e48cc39395bd2cb6565c28d8d170c12289c51083cb07021e743ed87f3195a2892b2dd5bd0c06135c41996692a72163c91987272cb559a657085fd1d61596e1ef965b1df2345c5138a2113d227b410392149df321742fe8ef8acb71054b2e55bd9066192426b92330c061c9c7a995bd2b2e146c68b8a2714420e044328a2d195634743388a249ea70cdc7a955bd8b1e135c30195bd10ba0f5c0aa9002ab7b59c4a9c88330b1e135c919872708f6596c62395bcacb7192420a967aaa7320ccb38858f2466135c30187270dca1bb453e95390ed2596cb2e851b0ce25576b2e85fd1d6229f4324930707ba0a6c1508077030a59a4aae9536acd3289c5108a0d003e28941c087dd19594c1e19c83c701224c1ab2dd67d0ce24e0e32496630bfa0f5c19c9383144e007c51283812cb554e637686e51066163c26b92330c061c9cb3b96690ece54e4b3ec33705463d9c0fb55398ce21924b3d85fd07ae0f6419c82a1011e54e4511567b9a2e366c3cc93e5144e288451287db2c4d59de372858f09ae59a43b395332cb93efe19c83c7144e28948138fbf0f355976b2e8608acd31b9441996710b1e48cc26b86030e4e29f433896630bfa59a4758c3371d6155760d880d0988f19dc19c8155251e54da419d6710b1e135c919860308f630d43008605284659bc28d84fd02a60a6cb3b91d51066565caae83d5066e4e0c5138091141a007c1c08c46aabb0a6c0a98c35189e0b2caab955d0d8e5952623d5e1188e2f62419d6772466135c2c79423053618140a9860109fa59c4301847b0e4e1decb3d83d51a7a556c41982d0acf730d462782cb2b7a1b1c80b900f002956f65138a2113da28344f494f5040e56f2b3bc4d70b1e508c14d8c350c0659dc1ea83372cf3010c01f85baacef135c2c78c4f1aed59d618b884cace3135c3018fb31fba59c419b82a3002a59ce0a983dcace31afc2c784d72cda47ec430566f8b1e135ca118409112559a632496692cdb0ce44305669944e288400f8a2513d24844b1356618c9254dc85e945721d64c048a0565ba42232b2b2cc5530aae1c92afbc337053b1b0c14e824b0029568614b81f6aa632edc5a393a716b95456ad08b44aa0754545c6523389ae180c9198dad2cb236ca919c4d70c06596c68b8d192a62125ca8192330ee21d7c5709630a467135c301965b1a2e57dc5709232ac6300fc6519654abef135c301965b2a7954c626b86032cb6345c37295310eca1d4c3b595f72cc954c637684d70c06596c68b8d192cc2434c3aa84930a4258c4a9887552cd954c637690d311961d5c37284d71a2e1c9c34e95310c92197cb34429d853a0052b34c7992ba21f6c8a090dd2cd6515ab18d6310cc23d6ab30c4d70c06596cb3087672cd2345cb36cae11466288c2de8a28acd3135c301965b2cc21d9c24980732cd2148403a87690dca345c39394bb1fd6574457087db0fea1a74a98914121ba2894324966b873a32b2b34c7670c0657dab33c7f32975598626b86e50c06596c68b96612ccb2b8404996638f325744408566189ae180cb2c95f6acbf181cb2ec3cb0f3d5966376833109224b0cb2c565b8662146c20a92c30dda59661ea8d1126fe0a6c321565796ce2ccc9d38b68acab0244049808f1519594e5de8bb517862d14b28c7dd0d0958e62418b66ab83591c5e54a95968e2a545ae44d789ae3ab424b875f0ee2540c6d696392ca2216cae05651882a163c741564f96e22efc5e289a9168d59369918b6f177a2f0c5a28b5b2b4608ec3ee8bf506fa391ab25c8db16ae2d545988b1904761f741c4842d1c8e2fd2b24c9f116613a0eae88a7d1d05591e5b88bbf178a478c5a35315a62a2d22b22cbaf167e2ad45aa564397c2) (ReplayFast.packedGroup 6 0x217c3c783daaaef1e8c1c395772d2a52acb4856958f460e1cabb8865145a32acb49cd1d0c925a462c79422ad0b163c304557790ca28bc66f860d2ace55dcb13cbcb21fa2d72abbc865145e337c43c8bbd17022f0c5d587dd0aca4782aaec7b9024955162138bc8aa6f188c5d65307a60e2e02663c439086e004c663530796e6188c5bb524faa6e30d2663c41b086e10e405690dd2282331c85e50fb8cea4d7a728c3d70be6298a27cc3cf09f2182a092c157024a1ae437b85fb1ca23bdca5f90fb183a43c4205807709ee345cb3250fb8d720b2cac5930721e13bde35c8769105e02a2728d577111529e619c8ef68bf734641128c1c84b349b4818412582ae1c9c09286b9249e43ec72894bf144a0ce42cb815504b229e4b3184f70bf64dec0d99456a97f1654b4550fba1f629e4b3184f70bfa13fc5138339270617ee2fd92c307ad4e0e9bd81b32d1d493e35c833715c20a8cb4284f709fa1e6c10d8077102205349bd8eb0a1f743ec2ca8597144d43eeb458259144d3946a5f86b9024a1c9c7288a792cc617c427f85fb26f606cc0569537002a007c3ee96270ede55122fdca792cc613fc2fe85fb0be213dc758955d2705394672886b9024a43ec2ca85972cca13f42ff96932a8d43ee09287270d72055cb45825921f6551c10b94f49ca31ae40928157145a32ac87d8e512d160964b488a2b2cca2ef45e182a3043613dc3ee942300ee227420d924e9ca316542cb966509fa17fc728969385463ac43cd937b102139462ca85972cca17fc42f81f90e4e2884506801f0fba227420d8e5107ad5a460ab812521f628bc66f86b92d160964b32969109ee13f4151821b0f36508c03b881126f6493a12cc33902aa2b3461a860b2b164dec27b84fd00ee0964009569182ae5a2c5108093012220443cd829b284618346e8568b89fe11e43cc85552cc55a1657082a303ee13f43cd82f91021343e687889cac0712a423c44f38c0a18040a684f300ed3efe90a8a20959b055461a91e907ae182cab381890a3a191a2f7d5670d4104960ab8769024a52fc35c967b247e515c0a98acd1d6217ba566c41b29e5049635c923f2cf6049456686732d1d17be37b8a990bde089a566c1250d721d9c3b481570e4e2b3437b821d0ce61ae491f967b002e580a566c6b9247e59ec566864918121e6c3cf87db0bfa589c0d98eab1d623efc1ee56278c92005400990bd2c4e27a2092c7670ed2055c3939685024a52fe198858f1aed09660d7968a824b1ae4b3d923f2d1e1bdc0a986b903f22a64604879f2d2213dc1138077066e3ac4a5f94b7034a049412c56918596086c1ed8339144d5a3e00990dcad0b1ae43b381572d0a1bdc112858f28465a36ab38b08ad17061c06856878fb64392b42c6b90ece1da40ab8acd0b1e59ec60484bb0b6548fe3fb923eacff4dec7b655678c62559ab3ec01721922a72b3dc4fd0fea1e6296fc7e9120d3dee03a92de96132c247bd55bd91ba256212ccbbb171e2d0c5bf8b5916560df418f823b04b1541e5de8b45178e331c5ad54c7859610628eaca21141a289c4f48cc78716531a372c58f0c16055414b8293008612cc14e45ef85960f6226bc6bb0d7a00fa14ec595002e054c3054157853a331c37284d708ce18e42ca85ef08d2182c966801b02ad1b9614e8cc7183a149cb42829d198e307430186e50eaa59fa663c5ef053a149ca8391d52b7a135c00d859508d2182c0be8cc6ab7b541c14e85272d0d541e30187550dca17bc14e85272a66124c00d859508ce182c0be967b198f4b340abccc702ad180e301829d0a4e4754aab8603082a0a7429384990b2a17bca83860b0c72006c968967d02ae025cb318603082a0a7429384992a0e30749688c09058256f2b3ec603082a0a7429395072cfa3072b44cbbb16864e9c5d955078c060a7429391d52aae0a742938603093216542f7916d0c6a1054305801b2a0e4b44b448157012e06843528feb2cc55a2614e85270c065a1e24c85950bde45b431a80772d0b1054b3ed2d12b353e3e1fb8b589d5b025c376c1a32791180e3018ead08ce11a42f793af0c063ab400d829d2cfa18e423485950bde182c0ab80970dca598c14e967d0c063ab43768c1d1f1e3024160888cad0710b4b0c412580a60492b3ec6031d5a119c23485ef275e180c75684690b2a17bc305801b053a05f40ab80970dca598c3018ead08d216542f7860b00360a740be81570342149c32386ed1f1e2f7c41886a4ac5b58b45e455af970e15945b946038c0656bc37285ef053a149ca9984930b2a182c0be967a8c0717bc14e85270c0659f403b814d03125a061eb885f066e0ce430584ff200559f6b3e86e5053a180cb40848d260d5a06372967faa66566a75fc3931d7d59f614e85270ece54cc2f784930b2a182c0be86e52cf7566c03b567784762cdab38c96d1cbd311e9bf8331057e311aac8c7f317bd4c1eacd829b0bf213f4ac891e9260e0f62b37c68f0b6559a63a9875f0935598684b8b86acbb2d045e18bb116d62d5c5948207072a35aab2dcb5f166a3c1c5bd5631975658bc5b2561d85ea0bc439255e196f6170c5c551d9a3b229122f7c5ef08da0a742f895d12b6956f67f5888cab230cdc14b83dc8bdf0a7430184d70bde59a4ac88339200556462f795911b5956d63378673002d565e32f8663002d556e5c8954ba236)) (q (ReplayFast.packedGroup 6 0xdde3939449145a32ac5c48727146a28b461e8bfd2d2e5a6c97585d506ee5a7cb5252eb8fd24baab4fc5432d3d0dde42a819f033a22743818376ad4b19fc5638aff13b95a5e5c4969b073a17543938aff158e19fcb4b8f72ad4713dc2964e7b861239ea7b9c6491ee55a862e38b24ad2f28d461e9696a6070ffc981569f8a7e4532b4ec19f13b95a6e2df8ba2ad331a743df9566ad2f22640cf870b0e1208e47315693833e1c24731c53f13b9180e393847b1cc6180ab42c2bf265d58d69828a849ee728b45fe8a35187a08ec3868f7306e9518e11d9462ab9f121c3d786d8a8c70dd40ce9684a8930e2c4324fbf8a7e11842524df5834236fe0bb81cc988b559c34e423593e22cf2092d4631bea2c7a041cdbf17922efc04186e9046a2f1435c87c1024a1bdc5b881f91d362d749eb8c451bb13a6eb4996969b7f020c37482351b7e1ae43e094bf0dee3a6c5dd8bc10fba3efc10b8221144e4e7c60e859709ee43c4445807711a205ec6734fbf96862db45e087c128922fd4210969314b258d45ac4e9b8dd2020c3e086b90dee07e411a94bf1b7e1c9cae78223042e08849cf8c1d21e2222c46884f700ee05ec1ef8c1d1d363efaae7c6e901061f0435c86f7046a36fc39395cead2f089460e90f0ab9f1f04a2483df2b9e5a4e16587c10d7208748f884f7273d588e5fa8b60aafb0c9ca949321032e02dc5f454499126444c31988d09def2fd45b54dbf81061f04092423581061ba43e58125046a1ae437b8225043a30749cf90f109ee47c211ac0830dd21f2c35c86f71dee222c88982cb1839020e11a8dbf01062f243939622a85718b431588fa9e83182c0be91f49c9f0f9ca244dbf9b7e2eec11a8bc10fba020c5b68bc70dd21c9c2168bf514a629445ee8cdf13023d547278f4104461ae437b87a3240d3d065b68bc717822c2c5498b592afa46bc35c8cc529ce300428a87a302ce0a3c3cd879f120613f44ae881105a60a42727cdbf177608d45e087dd0e4e020c5b68bf514a62f747218b4304764d2c38780f7093a163c2db497984461ae44bc86f69b7f393c04182350dd21c9ca1584bd0ede3d046df968d8e4e3642af4c6eb0f864afaa79c0ef06c936fe5168cab1b7e2ef48528bc29b7f28b46558dbf2bd2150c44c87db145a2ff46558a2f1302337c193916b29e61e8c8fa887902be5a343ee87e5167e2e2c1c5862b24da2c42b46cb412af62ee2a79c327145a2ff451789811a561ae4a5f86f70f361e6461c8225043a0a3c1a984f707be0efca88809100ee04c419a80ed01a20d7c07b8379207536fe6df8a2c9e832da45b58b3329e61f7467a886510aa28d45168c3d19562ff47a056858b7e2772a15ce4f010608d437487270f024bd4a1596279702170c5c8542b84461ae437b8d910f4628bc66f9206a5eb2d7c2e18b608b1b002c2c64e4f810608d43938e4f097a1dbcb109323204e53d451a8a2d187a32ac5fe8f4111b6432e8908bf49e832acc5758b6916661f7467a823b25da49b444d86b10e1e14fc6434f1d8cba2c22727c23501061c9c72793230d723b242168a2d1956227489090cb145e337c69583ed198a1e8c61c4e4f81064c8c0418b6101062da411a8b6b0fba1c9c5a4838110ca28b46558bfd24da2dbc9768a351d8628bc66f8cad15d62acc2ea8e4f0f4635bc71689dc9c9f08d4393838110ca28bc6a587810d72020c37494bf25ea1bdc0fc821704fa0d1c72789db01a62c6c081812a9d93219476485c31e813b261c08b4a846b020c37487270ed21d9c35c87b9046a2dc45a38b831d921bdc0fc8225043a4e7c27b84ff00ee50ac5128597029603b406880f717922efc193823b0716040c73a8047165d3b265e58b710ed21ee435c86e916ba0c841f686f717922d1c5ae83970e4e07e478e42358f721ae43b3876901061ba439382350dee07e4112821d273e13dc27f80771d922d0c5bf8b6d144e165c19a814b01da034407b8bbb064e08ec0818b2b008e0e2473a4ec98dd208d43dc86b90dee0894041821d0ece1da43938ec8a3630c9cabd4ec99d922cdc2e18b349d930e2c9cf84f700ee13fc0fc8ec9085a46c2abbc14b0c0946c62c7939f09ee01dc27f91b114a6227444f87db0c921e6cafe968d0c093b265af8b691666276ca798597066a052c076823b10ca034451a8cef0206099c0238b1a846b020c3dc87690e4e08d45e38b5916da0c841f686b9085a3b2461c4fdb82e23f6a764cb4306fa46c261cc98314a60edc44e828f1d9108d604187b90ed21ba4393823498030fb419083b695a32c5c2e38b36846b53d45168cab15a208d45b44ad18d722b445fa4235a646409ca7a8a2f1a9658045168bfd146a30f435c8ab315d62ccc5a4823b18020dcc219823515a31f6c5684af1821603fa11accad0e1608d43878af10d6223640588c39068d55760df8c0ea9e70e2c59946e98dd2180a6e1c3ed1b85020e09286eb0f8647d4041814d06624b0caaf83db0f1e5a12041c12523ea1f14aae87a32aee1dbc041815f0f461c9ca7a8a2f146a28b466f8d4b1d8632acb4b96272d262c4c54d8adb17962d1ca798b5d178a0c3c1fb8e5b140210942118823040614dc2868c0ead2f1834ab394f5145e337c43c950aac4f589c43c84272a0d55de3d1957701072eec5e08bc9178e2d643ee8bc92a8a020c5f855778e4e55dab4ad4230c0e) (q (ReplayFast.packedGroup 6 0x2d3475f8dd08bdf17bc1ef887d21bb29146958ec88bdf0b4453c82130b86288a13bc15704ee0a062bb96a884ef17bc13b8281258915a620183150ad126ee5108033131227345158a330726398a2f7c3312d8a4b0c2b480772ace053497083db05460bccaa184408ad30a6c10f82d086ef26ec3dd83770ad22db45e3808313761e8c5d98bbb1f2e4cc40af8b43178e2e3c5b692072daa28fc3158cab2dad15a61bb89bb106e204c3df8f9701061dfc5dd8bb316862f1c86e815f0f461aac5858ad3152612f43938b8f0bde2ea471686232dba2f845228a3f149223f45ee8cab13ce26dc11c8c110ad117be32e85eea1bb057c3d186ab16162b4c54987270c922e3c2f78ba90ca2194c71696dd17c2291447e8bdd04722f922f7c14d2ace17bc0c0969494af26dc9c149bb86ee020c3bf8bbb137643745a1968914ad5af62e08b2aad130ddc4dd80830efe055cb6596bd16b22d0c1c78bb3040e2e3c5dd95452d1208ec18f925512ee352c2d38346ad7b47c47b9888d183a20bc14d90e518125b7a86ecbb3171e1924b4b858f02ae580c5d486530ca22d0c5858ad3097a1c9c86e8b6d0d5608ec7838685064e25dc4bd87e9137a30f448585851aca268c25250ddad3e102414d8a79144e3d4c19b90e507b6054c65a49bb93764372b1ac58f02aa0ce45668ceb07ba535e33982a10025405e3638337202d15a65f2856914da1a4a86ec08306ee2d0c86e8bb2a6fb0ce456650dd96b2081c5e38f8f071e437292bca450d6a10a4b1a50dd96162b4c54995451cb625b435a49bb86ee020c5d98bbb13761dfa7ddc32712592f8658087b117c126ee5c78b431f7626ec52bcb6d26fa3fda4ddcb43178e5b6435584bd10261c9c19890dd1752188cb6e89bb2d8a01d427b857514ae1f6c3fa87f711365a3c528815319be495a52bc8cd29ad26ee3118b0b15a62a4c20d889f14a6294452b8bdd19be279c11c930500c623f44dd93830fce1a129c1cbe50ad206f434950dd8af25af496196c521ba198c32f968f27060a8436386c52dbf29e45134fbb978e055c3248fbb09ee15d4296860d0b1e580c30581312db62db421083e719e6370451f87db12fe1e7414783baadb72b840aa8a269f7719245e396d9171e055c3558b0b15a62a4c39396db1752188c32886530b1e580cb6e96e12daa5b14b6f8fbaadc35b645298a5117ba337c11c96b2adbf2c2c5698a930fb61fa45f288fd02be01dc32390e5186a289ab6ec7af2b9e2f865f08e2cadb7192486e8b6d2daa18b431596d726fb4df452956d787ce10845858ad31526344c44e87e92dae25dc78356d996022f84b5c56d79a8e2604580890311fa25745f2819b03cb0eec0f283b8adab58fc5b6537d9c863c1a86ed2c32d8a0cc4b6a8c3525c24df451384fd0d8e0a8c91f83db02a64372b6ad5670536302453c83db144e17e45704e4b8532392ab01c6c509fe580ab68c04b04d55b362e68ade9c6b0284051845286ef020c1bb8e35167e5b345d74e3586ee020c71a96d117125a5cb4d56d387d22d9ab68d6972d9a45628a0c01322815b3e2998708ad9b38a404e56cb8f7613dc2ba86370a595b261f48b64ad8313dc2ba852ca9875b0c7c994c29ee747c44494e3586ee020c7b98b3d0e4e0e7471a4f7386ee5b045a28727166e2b8c5558a6b070e21946568a2f145a1f9c3f48cdf19565ae47b9889ea09346ec82456c781820d8a8dcc62d2371535ea6b884d05d21e72b60c38b06ee5b02b62d2c306625b0e1eb83d5029a5aaab60c7271c69518e6048a329ee7337c933963486ef0ddca3196971ee65afeb5f8b8a9ee75a5c7b99158ab330c447e54f738e4e0e2c4328727084e3dcaa31c3770e4e518c59f8b8b177a5124acc96bf8b7e2e92accc39d2b315af63de81572d5156665168bfd195628bc66f8d470cfe2e2c5458acb1606204c39385d5260a5ae4213889d1a265af40408f870cb22154acc89d6ad7b28b45fe8cab145e351c4ee87eb24da282c42a9599ab9e23f2a31c37728c62cdc5a29599166e0e1c33f8ae3155629ac40987270baa398e4328a2d195628d461e8e81147223c4517926719be4c14b5c8e63120623f4689896717ca0c44b5dc19508a55ae63d896af87f221eaa31c7272892518c1bb80830efe0e2cb574aa98d8a2aa2b57c8cd2a165abcb5bcaf30b7e2beab57ca2f1a8e2c049338727146a30f411c86ab2d4e327466f86492d662e1cb5796b589a63eb2b59c6510ca62f9447e862907f621f2b57ca2f1a8e2c049338a35187a08e435596a7193a28e44788a2d1956337c32485d5260a16fc47e8e63113a344c3ed8be5032a114c227858f05fe0f9c4268b650f461efc43c860d2845518e393944906ee28d467796af28c508e611c87e915413dce3558f72ad63145436c56938b8e2cb2a31c72728c65a4ab57c39d0146027c39396ad847609a2a31ca2d19561c9c51a8c3d1d0219fc2ea8e631a260e2c39386ab146a30f4b538a2d17fa1754a3156ab853601dab54c7bd09ee18c42965693945a32ac51a8c3d1d0219fc35585d52d260e747b95311947223c45178cdf07f64c4443e569395e61aac51a8c3d2d4e2264b49526799be351c3d7926727b55a9e01d80390e195a962e38b189cc71aac5168cab146a30f47408899033e2a8438480391cc50dde0418baf06ee2cf2b4fcc1d28455a5e31988c71af1) (ReplayFast.packedGroup 6 0xcdc7a983db035605347cb8e0e9b4f2f2c5e4860d19e6369c5b850dd810601245db8bc91a5653bc85ac7751e3b2e0c2e18b929b4f369c8d24ec9854229e26d3c6352ace3e5c6d3829b2d521fd43fb8a7928ae28940a98e0b866e0f6a6d3c29b2d52439453c8a249adb1b746588e5a950b0bcc1eb49d78c02382c30349bb94063c041ba497585260f52351c3271b4d1a0e00b86828be73e5c3fb902286ef351c6a590b5137909de3dd81571ee64aa442096a280930ddc3ba827700922e3c5bf85bd2d2e2ea22f7cc1d0be217cc2f74659a7ee22522f7c4090536566c42e83da8ad7351c4de923d0db909de024827706ed13b61f08393089909de3ba827689972d941908b5085032bec4ee4277ad2e2c22138c16d05b10126024808306ee1dd439385d504e22a4c5698b0b17762ecc5bf8bc7171e1aac70e827716b20a0452882a7aa8a227a140c4850d56351c66f8c712b9e12fc981820111f623fc6e3909b09da26f419288dd093e119213bcbc70d562e3c13b8b6d1fee0c9c52889bd0b3258ba13bc77516fe15a41408a51113e106cb6287bd04ed0a062b487270eea2dfc35584851a8e1b643d182778b7a2ea432e828084e3012404183770eea09c4af087752dc61dd4b13877516121aac3ba825510261c9c2ea867f1d9228bc51a8a2d1472351c66f9267187a32ac4788e811822227c13b8c9d2d4e170c5798b4d097e0fdc1c98dd1085618bc043816d28d109de5b98b4b15de2adc53b8cdf24ce12fc9818a8484e309dc13880490e4e3b842e18ff716c109de138804906ee1dd43938b5f1dc23fda138c3770eea3c741bb856900921dd4b468a2d1956226c44f87db0836405cb6280730f7a13dca5d96a90f3a216c150937d011e024cb3e41c78c4e1ebc43c40498bde2f1c0418bb317761aac1bb877516fe09544098727171e121413b81c716b2012425f87b12c8501265498ad3161616f45b6832107da121435585d504e2291451f88e912ea24b4655897f254231c42c385850402236447188dd11ee26dc4eb895d11fe15ac8a381350b8a196402484a1099509c65b6832107da1214355887d0c1a18ac13886dd13de27e44878cbd0b3e0d22138cb0b26062a4c47d895506420fb43558ad30c92080484d892d130644248a341c78bde2e3c1bb877516fe19242de8ba921ba17bc1bb877516fe2e3c13b85bd175219241388e6302ae559c0e342718bde09dc5e3864906ee1dd403882711ef6163cb7c427182ae0ddc3ba808317662e3c5dd86ab0c921c9c1388a45147e2f74655821f00e22db45bf8bbb0b8a163c59589bb2de65a1c5fa4271854e0cf45b6877516fe2e3c2428b0b1526095439389f325c209c49039305144e1ebc48181d521ca24fc3ed820b1ada2fd213bc5ef171e2f1c1bb877516fe192413b85bd17521a8c86ec83710725a62351c6a305035aa40ab82812ace01dca118c35029a216c5138eb10546383c0d295bf0f351a8eb548b5906ee0c5486e86a31ba2337c2c78b592a8a0dec18f8cca8d475aa43068623186a313c5d48a2721ca383c417883102a61a8c0d291e884ef17bc5c783770eea2dfc324856904ee20dc41c8f970b7a5b9c5d4427786ee1dd42f78b7f171e192413b95688ad31efc2b450498ca2194c8dd904911f64b7c44e50dd853629e49f38a26838f0a0403b81c721ba289ab4ed6db0c1555de3d883ef10f53116171853f2d3917be2f787bf107220dc1bb87750c923114584544b90f23314b0a53838eea2c22707c6c72cf6383c00a52438b7a2d92731c01d0d8a512a2f7c3770eea17bc58481570c920a04ab380771cc643762cb95769cc71924ab392e102ae0a0403b87752706071e92186c72cf657140e394009c1f1fdcae245ef81060ddc2f796e493771b1427f84791c1e40222f7c3770eea2c241bb85ef0eea589a2f7d0dd0bde0ddc73180710c921dd44dd85972df3181430092cd0d1e16ea4ddc64925c219fc18a88130e4e175412a841327ce26ec50656f79696523e2e18b4ca7cf084c14c82d09cc71924970867f062a204c39385d5043e09c473190e5248720bc418869c84e3087c18a85970c0a5834060815100264f9c14a879b292a09c421e82fc9cc7095401e8a0d146600cc4e689890082490c73150dd8bde0ddc3ba87270c1a523cb1390dd0c1a57e2a47c5ef0c920ddc3ba821f291e28fc65592f5024a163c5fa87db21ca5bccb7ac6c509fe2a92b79d5472ac603ac71f548f86ee1dd42f79627043e0c5403886491c4e523c16885950d8a13fc14a967b1fd6182c80480171062068435256f183362772a47c21f062a192471382d105320a54b7485972d8e182c27e868f291e004ab77ccf316d15bb66798b5eadd733cc97a56c7866a5b1ab74ccf313b517be32483770eea17bc41b88390f7e3e5c58496e7829a559cb4a81810d4517be04185ef06ee5b963ba96e396f2170c5c456e189ee2b82b6fc4f72daf061c03b45ef86ee1dd42f78b08945328cc3118a28a6ab106c1ee4acd86722b349aa8012adab4dd427b879ead531b1427f967b247e0a72b48c0772586061c1b25689829a182a9bac33126ea01da2f7c3770eea578432483770eea1c9c13b85ef2ace5a429c1c06b144517be33f864904aa204c2ea829b062a30242f78c3513761b1c109833721ca07dc3ed8ebf84620e1ca5645ef8536302430696270bde)))) (q (q (ReplayFast.packedGroup 6 0x7c41294d518b1e28bc51a8d47187a28ec6a8849d0afe15242d94c3982aa024a484c4f304ee020c024877912122eec5e08c3907be43b446895731836544aab9c7dd0d562d645698a9316da10841908bf514a629444b68bdd125a26046b18a3b08c254b41db80bd03be0b74471895d227e396aa89d3f721e718dc44550ed8fba1c9c31990ed0f46221c5fc8c1b03962db4353855b1d1143b631987dd02ae54dc9fb8b6d17ea294c5ee9512987301244848277187223448768bf90c72223a876c88d04ed30e60248bc117761f7404187790ef6013413b87270c6630e43d18bf90f9243b45b68bf514a629544748bdd1d8656fa876c1cb029a5a540c5865f0cc603a4b4782a107b6217c19b860909fe024261cc2770c66224a484c4f304ee1c9c2ea90f307be30e448480492ae62344876888b04ed55ce61c90f307be13cc13b87270baa55cc484c7a3183657744845573810601243bc8c3921e60f7c87684f304ee1c9c2ea81572a6e4fdcab9890996062b2c5aa8b8b2c262da41c9832110ca32e45178a2d01c6352c4c08cab17ea227c6898908aae7364451a8c3d2a2728ec24e9512987343cc87684f304ee020c02487790e4e2ee45ab86ab072621945178a2d1a56351c4c08cab0c06532461c888717f2306c0e58b6b0d4244163248ff698730f7ca9b93f716d630e421083211fee0ee442d8649220943ce8768277009243cc468888ea1e743b4279827700921c9cad093eb0396224c3d195732bba2d54b098b6907260f841908865197228bc069898121e6062aaeec08300921de43bd804d0e4e36443ee8727145e28d46a38ec3187a56fe410855b1aa31c9c35587dd0c063542ad0c7270baa2c1c5678b57072621945178a2d1a96260465593eb02be224cab98b6b08420f845fa8ff71a2624245c6557380e249ce0a6865d2d2943b62798277010601243bc877b0e4e307431c86332ad256fc1ef8409058e49cc1bc8865145a32ac87695a0a4e753240268283046249cc5298bdd1a56358c432839316a949ce8768ebf17ea2da2876d4c90fba1f943f191212ae60e4c5818acb15162e945c58b690d52219419090ed1f0628bc1bb89bd03b249caadfc04904ee18cc46895ab8c723e52ad0cbf52b132d942df8b60aae71f6c3ee9121276e2da41c9828f07c20c848764c3988420f841908c38aad3012413b863311a2307431c82cb1f293e8e0a68fa326e954f63198bf902ae54f44495563874603bc0e58fa8aa7b18cc95491f1110e54de2b996a2a723224ca8e80ef17f113ce13b808300921de43bd84f311a2188289bc57f09b518869c892a889e718cca9e84150b1e197486e86330c0a54f4b0184f723e23dcc3e48bf90c86052c1b182152a8d09de2798277175a020c02491372a1909de02480832a1a09dcb46433f927a082a13bc08309e62edc5df86ab145e351c5e58049178a343439386210cfe1e9454d8b130baa09dc5ae8209067d16762e38b92867f337c43d887907fe0cfc288859d0c5d09de04180490ef219742798bb7177e1aac6a3860317962f1466f87a50ef6232c903827716e153265d3949d8b7e2e32a34c483174d515eb508b88a84f171c593510987023782622c5c7165113ce279804901065434b5f8c451c4f2e8c2df8b88988b42d4a8584830b7e2e9a279c65d0092020ca86872709e631145dc8baf177a52745aa4c4589e6012446580832a1a1de46228727176a2d4ca138a2f19be515c6e84c458e4e020c0248779188a232c8844c458c1a54346c886ab0cfe17545178a35145a337c61e8cab2d4e389c5e18b0f0fba28ec6b1889d188a226a713c48310fa0fdc5ab44f38092232c041950d0ef213cc5dc8baf177a515c1c38be289e7012446580830ef213cc7138bb1176a2d9c3ee8dc128af183488453b5978642945b7526f82fe06041af4e27809242d427988cb010654343bc91092ae6171c71351098b1e1a7426985b2a1bb3d1cab14e27aace020c024877911964374355950d0ef61c9c713886506f249bc528910925bf2c6c8528b28a4df1c9c43283792ace18346a38cdf0c06369c884c21f0b1e580cab196f3257e006436395c321ca5794ac44e27aace183404180490ef2232c86e877b145e28b46a38cdf1956180c6d383a3043e163cb0195632de60d7495f8e272bba43926d3cb1b19e62cb2279c0491196020ca8687790ef6369c5c4858f09e6437496283a32d41369e04180492a1a1dec3bc88cb0e4e369c432858f06f2437496284f3843e0854ab384f3186a595286ec6310ae61a7285acb8d09062e426d3c6ab145e351c30182778b1e580c13b8c350d421814a11960d2caa0684201821f151a1b1ca808f5284ef0cc431a86312ace4b0c10f829b14f25322024c0492b5609da512cb931223171c59748918f7a5b82441c22903de07acb6a42778092020c5db8891144a2dc41ef8bc904ee2d7448890b5168d09de441804904ee2f2431991a4944b2244441804927ee1f442058409276a307461a96e1144922464418891009245ea441c04921ba29146d3888322113c0e19b95a091072f2c1ef8b9324de3c0c3d1883710720b3c7cb88832dce54da781d2e1186a28947818e0ea4df49bc5e54da79b4e44260418049176e2dc45df8bc91726442491ec5c3170544263ba8b4729de28b45fe8f069b4f012486e8a451b4e30d49708a250546) (ReplayFast.packedGroup 6 0xd4c37b422b84ee08ac00888ad1dce330441b8f0e99830a844008437247e3be43ce48ad8022298c115801104ee10dc21c968f21f600441158277086e10e4b4788372cf6216c27e96a92d3909de115801104ee22b46608f511dcd22b6115801104ee22e49cb8ee7115a0bcc9ec85f11af14e5e0088cc1917233029c1cf972cf509de008827704562eec5e38b8f16da0f9c5d4862310fa291472185bd16fe1dd47838b42a4e70f9c66f8981240e0edc3d190fea4170e5c56251d5802a005c4f64e518ce239421b4c70d06d2243a7e0cab5166d39462c785690b6a43ec53188012b0d380619383b89a4f555c2c78671217e16d2663c67110852b7621b9017012108ae00887f315ba08aa526c1411a4e0c42421c1af0b69125636284ff0929196663d958c845708ac3ba80110fe615a44608b088507216c0aa8a4d14f108ae14180110e4e53d45178cdf1a9608ac32c8c1d1c01196600887f30ad21c9c00882830efe196442194f5145e337c6a5822b02ae5b0403b8e630fe62304663939728c5331e2cb814b2415210e39382830cb21834a7a8a2f19be57e4855465985061c9ca7a8a2f19be352c115877f02ae004442188b92d96307432c484385061c9ca7a8a2f19be352c1158011198e4fa40a680111086383c21c8eb0908700443388842998f00443f995671f8a394487d8cc71161394600887f31f8201cc27b96e12cce1e7442d885d24e639427e0c01100ee05347e08a63108610e47074fc1915617c4b61885d1fd5210e0088a63198e13f4a8b860a845700443f990e523aa08ac45c90fb115e22c433b88430be23802421d53b217a005c009939b27ca2ad44f6422b802209dc8ea87f321ca08ac209884321f622bc45886772b3a005c00994629087004413b8f7b23aa104c3f990e50456210c14a8fc10cea19dc87580172b713f069708a6328c6550c7e051d580221fcc872829b18121e6c3ce84fd1df2106c21b84390026475277ccef914c54c1e5fe8374850700443f9828315bb20dc2b44aa997024c1cb76427d874609f22b4c671115d13162ca8aa885072b7403880110fe60a0c3cd85691cc601cc2629383272f383c33b95b71e114e0e03882a52bfa544490542838ad22b740388e630506216c36395ab22f6004256ec28315ba56aa905c6710c092b76141938300221fcc0ab84c50efe5b0403b90e50ad20a0c9cb87271b2228bc66f8add2cf61e6c3cc95d505820afc27f920b28c728ac51496e8a417165cb6380130cee181256ec01110b61b148bd4569898a0a0c00887f3066215a40398071029a5b149ba928f08725524151924f09fe2b722b4c4c500224fa42b4920aa7d3055c3f9807709ee5a8caa488411161482e262815700221fcc3bf96c100ee4b0c872829b1d7e518c00882830fe6439414d84031d7e302490544c5802213149cbc8b90c41131614184c5161109f61b2827d025d220e081803e898b0a0c7bd80110fe61dd42628883272e061c0c495370f364cbc1d88364a72f3dec008864728ea13dc9cb48838eea3dec008888327d251d403983b12d2151d67bd80110fe6599c323885b0d8e13dc3ce92731e8913163ba828300221314a3a553d99e62d92a3acf7b1cc61fcca3a818703123f84a9b879b265e56cc1b1553790ba1b1c114955ea8eb3dec73187f32cce191c20b885d0d8e13dc114879d06c60a940758090a7d30cc4aaf8f7b0fe6191c2ba8f0f2ce913163ba82831ef6220c19880112abe599c42d86c70d8a1312939c8ab27d2182a8bdc67109e7551c08185b4898b0cc416bd00301d60554a3a4283802209de46087f30cc222ba041cc3d1d861f8455082d710450046141801122f5012606d84c480230a0c0418bb7177e1aac0248bc517922b6c58982770ef21c9c93987a317f2057c2798b5d27ae28bc6a38b9312120c9400852738c66055ca9b8b931ee62d74a919273165e56fc0708b7107c254fa939cbc5177e18cc0ab95371ee62d749eb8a3911e228b45fe8a2f1a96351ca918b930cfe2edc56d8a9b16261c9c08595bf16e20c841f090e327be54fc06d89090f4e23f44988ddb2642389e0c881c48507020c024877b0ef209dc1418bb31c4e2ec45d7953d16a618cc3ee93d7145a32ac5fa8b672b7e2fe43e48c1b24e556fe31981572a6e4fe2a9ed53d2ac6515a815d02b094924263558908ab4f2fe431c95739836223a484cc6f098a1b62141c90905062cacab995a7175155ce1418bbb00922f0427982772b7e1f245ac858f0cba5a7c5b683e12ae556fe13b863305062eec0248bc109e6020c3bc81572a6e224c1ef93f72ae50a0e14189091b7d0a0e48495ab0092020c3bc827709e6242414187a317f2057c9b684bd0e4e19fc8ae93d70fba28bc51a8d471d8630f464e8c6f27b6473c4108a3b0412142cadf515da2ba2ca29b6d36d163156fe2999126ab575684ad58b1e98b70a3c62d55ab8b7e2c8aad0c5cd0b8e2e1a141c909050636fe59385c717150a0e04180490ef209dc14189091b7e234444555698b1e18142da80c7248d36fe0ab858f2c0654dc32e96110c0a36fcb5a869e9d7f0a6c53c42838e4e012413b863329921f7414186491aa30e1c65642838092020c3bc828309aa3eb2141c08300921dec3bc872704ee18cc46894c90fba3afcab48c1d0c6e56ac163828306f2354443255138c6e4fdc44650ed85e2)) (q (ReplayFast.packedGroup 6 0xc6ca6ec01129ba554e3bb85f4a9bb163c0088cc10efa16d42d990dd095242fc43088670d8e57bc55e54cf890a2e0a18dc77d0b1e16cc25484ad21ba16d4a6e8fef10c208aca67824f2bde1e443cb843d05fa0c6ca87c2c5058e0d8a9c3c7a509062e4ca878b8293af01cc03a84f70c624e1c4eb49fb93f627c2798cf3110f14eb69d68b70a3ab004c8ea550faa1e374aaa1cb8d23c62cda9d6d63916d548ce5c0917b8b7a2eaa879cd331e0d34a67228374998f07a40204cc180221dc42fac58f0bea16d25fbc5bd16bd221e00d81088f1710b45b047798b1e34bc2fac5b30d1e08aa269c7d521e51176697822b8c024eb4305404991e22162008c0490dd2134c5b6822b17822eec35c80110f821bdc74d8b5907c211744d48b4288bb1ae43e086f72b3e085c60e8e63144e4e7c2cb84f7246500462c7801109a61174404880b2d1e134c5e380490456004466388b311a6555c69781a92bf6182c3b7868e88bb134c5e380490d722db4008845d25c22fdc3028601026213dca3687a322f5117602484d304561ae400888af1982234cab387c52b725754b4740498b1e012221fcc1d0bea1f24ae1404988ba134c024801110162024b47822b0ef210fc3108fef110e22143c54887a5c2574c302478b8022055c404880b2b6510fe22e84d30092004440588092d1e2d6402484d316da004469485b5020a506c5958ba9171e031e20e908c8093163c00880c70c0213dc22e860517ee4b84115877b09a610fc3c5917b17f2221c0a58a27009205e4199821506c501262698011018e2fdc22e860516da38dc20e832725c22e3c5d48bbb17662c2c5698b5906f60f848468049165545eeadb95dd2d1d01263558727198216d48bd95c501ee4b343d1837102be25dc6a38d4b0db231bc02483448f17004422e92e10d8e1e2c45a95432ad2224a872c9830771031e22e8c1d0f92134c00880c72b725754660968e818f117460e87c921ca134c0088b8f1c6e2ea41158b6d0d8a22d420d80c716b242348bd8b2a818f00443bc80c70ef511762c784d3176608ac5e08bc70f4a2db422e8605026251b619383e7240e1074a36445d89a62ecc1158bc1178e1e94393860d10f2554c5228a3f12fe2f1c5d98bbb178223a46868b6d0d561c9c1f395bf15a62a4c193841d07720edc49681d9227e117405e95bcab7f0c1c3f08e84ab632dac70a8b32aa4f2ee4a6ccf071681491e67288930dee0b2c2084de9883a37a27dbc0972a4d33066638f4489a7163c269822b19821dec3e086b90dd21bdc74d8a990f3e13dc7db9233a1e21814165817b00ed3ede269822b19821dec00886b90f823edc37486f71d362a643cd880b0f02307410d94ce9983134c0088cc10dd21f043b7959f183a447c5844cc189a6004491988bb0c661a8471b8809101633043038787223d48ce2c7923309a656c430286010f221e1c4308893019a536492355b1802248cc405880904561de42698c1d0f92055cad895b39fde533e2da94cf020e4322650c44d089e0b540c78ca098ff31fc0a055b1a6460e1cac4872710ca28b45fe85b501ee37baa67d6032cf148ce2c792328a231444b58539796a61aac5aa52338022134c1158779018e0044b468a2d17fa0e1c9919232818f1884a6e96030b6a3d147f792ff007e0cd40638f430c0a182c3c58c1d1112087cace52338b6a3d1407b841b06e122b61f08b5689a70044456880b2b7e134c35c822b2c0a1e049cb95e4915b56fc2699605246622b485552338d721ba404a82770dd647d43e28635028e4e1c970860710be165c3c794cf011d22b600895bf09a61ae411596050f024e5c3748727116a106c45695b301161e8c375863525c25844ad8885f0b2e57a491983790c0e21943c78a2f03ee337c90389daab634b844308605063a03347f795b0ac2353d45178a3919be23c49038b6b16662d241fb9478a72f202427e95b92ace4e5a7dbc8091f6d4e1eab393870c01581600895bf09a61ba4acf876f2ace4b84b0284bb2aad58162c7960ca76315549d855bf89a62c24adf801110162024af2c6e92bc957f69708f7b1e81579635c858f2c0616d443090c90352041c01f860b03da1e1c37b4f4189fe4b847a08e628dcf2174373835cab7f08acadf42778d7209daaeed5c52c0a0242adfcc19002156e627e8aa4ab6747d4456559f84424352693cd291165134e2698d27002134a617d858f198e16d462f93b12191134e3938d9109a62ef45da86ab00222dbc5168bfd146a30f45de87270b1e555c2da849d01ee1c243ed88b508360c9c6945549982e0b0420b5463950e2bfc5d88c9916cd134e2699462aa7f06940d7812c89a708ac3bc80110e4e163c2da955709a654dc3068d91145e337ca7855378c0a1a7c96681cb022553c643c887d07ce4b6aa6cc58f0c0a06a42da547fab56163ca3ad47f0b69484e0098015242627b2a31c22b11a54fa65dc8baf2aca1e9443c4c2f89ee30ba9cbc56f012e53644eb81770d3d4aee7838bba94c73c1c61f938c84570044338822b14c600443b387f30f724aec87d9396a7cb10e4047937d8b2e4df29cbc58f186e59f287dc6b92cf5298e008867114c53d465c594f12ddd33060d081772b3d298e0088cc114c53be620e8ee6998308ac3748cc1002138065b483e71c013b9e5b09677204933063f987b9115b1ae49bd82778f36) (q (ReplayFast.packedGroup 6 0x3a4459490e3233b02ac5ab50e3864e0dec9894e91960e2b3c5478ee9070a2d5c81d8d1b12f62d0461e872f1d213f5e85a8b929dd30f9c19091229b6322fc434497392e6030a615c7bf10a125ce46496b48cb32e245a68b8d1b622cda061c65901862dbc5de8b9117562f0c693831b16b60e941d38b45165a10742d0d0f328190c6e5d58b6f07c2031c59683a9281d030e32c80c31a4e0e941d385a1063656f22d0cb69174a4fa45938a4b11e24a9218dc0c31a4e0e9432c831b16ca478c5d3431b8d5619640618d27074a0c6c95a80110b1e45b48ce84e117ee188c1d394f1149623c42d08fd7254a2c722d0c3e712e50c6eaa18b8a818719646938c2b06363ba40618b250b822e8a061cc2b06360de42d08b65174e132c5a88b230f4a030a774c58f0cb2349c61583a90b6a03dc98a45a18c460de42d08b5716924b1c1a68ee88b43188c9ce93230d560f9c74e946f148a1e94394892d24ea16846ff4c2b86f22da45dc8baf16aa487c6d883a9167d0c6e5b08b89170e2d345c6963717e60ea4525841d06362c7a54ac32723da3c1a32cccd70cb2349c615946923862dbc5c88bcb2b46575c54a90e316b5575e1d29652a38751a49d68871152a0ea4a6d95d3090655aa438c379074a0e9c43891c2a8d32eac5d18ba528d22eb2a37d32316ae2ca4aeb83ed06fe03848c94985a16a2e2232cc6591a4e163c615898517562a0c5618afb170e2d945d6842107ce51bc5a884cb07d2448c1d48b22a8df2eb41d28b3b1e0e25dc9f686049857163c1bc8bbd177e5594b0996ef18fe337c1d3932319952616693898516de2e445da8bcb2b4630ac5ad94ed21c742341d48b2c98571aac5b7858f074a2d143978f07047625ec61e8c2b0e1926162c78d270cb251bc4c290e32ade17041d48b2ea1c7188cafc8a451c86163c1bc85b501ee438c81d8b48930b26145c9546f8b1e0e9c30281130b6921c631188712c7e2d1a438c62319e629145258e4311e221c47838b16a77f470c5b0532f925a1ad2989d69d0d69448e1c880e12093448c35a4d4986f6332a4c2cb6114f62bcc55d8b89169a0c84210860502623524a378981130a1ebc3d88a51149641247fb51f3a06a2942693c01110dd26ee060817901e1196630685d5137619645d58ac315f62d945d696312a7a0f9c2108dc10a8628fc3f4897f064e5bc41dc49bb80222e2c4dd959f1486475a4ddc60d10de0de41d38c7e8cb3163c30680110b6a16cc43780f7093a19645b88b671376438c5a449bb86f20e94599872f084e08ec4dd8d648cb3004443783790b1e16d407b860d0baa47cc1f48d2721c60ea45ae93970cb147ce008886f0b1e16cc7bd96b5277e0e9495a85f521ba12a46d691f3107a20d42918647030e557c8ff932f03de1e6a8c2c3530f3d438e1bc85d51a4e438c5b795f907ee29144b685c116360ea499193130685438e693837907d20ea4ae986ab0cb22f2cb0c89c49a4f2d8469383a9230931fe5b48bbd177e2e94b098b272dde0d348b04659885a1964596908d16b5196621693232bf20f9c5228a3f149625b44968cab12fe23c42c38f83113a0edc1dc92c70cb21fa489f90e318fd46165c88b93163e2d34afc834d2309470e5c88b93083a2cdc58f8ee71a66470ab5ac01110d1349e1f48b6087831cec59e431b91e2460a008c01106360f0445b8d27146153665a08b6b17722ec45ab8cd329b1554e5a98f27166152c6166888ca1df231431990ee87830044a5883c0a3b71f0413b43c180220c6c1e09553118a476aaa9c0112aa65ad2b63cb61169a107458f96c397ea5b061f08c6aa9b72e349e794daad6b00441e085f50ee25b4cab796b187d22cccacf96512d19574e5b38b53176e2e245d18b2508424232acfc3e916d155a65a988db176d53765b396511665415e5d18bad2ca22cea660c8c30fa63074a0343c1aba6567a18dc011296255a418d8bbd16d233045dc80112aa62ebc5aa8b3f06fa36c218dc01129625374ab4831b16aa0f04ab49057177d5aa63b688daa0af55a45b48cc10022415c46d43c1aad22da418d8b8b00222e94b5483e886370044a58831b2ad22da466080110782415e3bb877887832ef45dc8baf0f4a0f0459f431baad22e2c0088ba5063616f482b431baad22e946608b8b00220c6cb54c7772d4716f45bd56a18ab648a252fca5f24a95a46864801329c555a600894b12ad155f620e957cac0b080465053ed82624fb2ab4d56919820044b02858f0bea1ddc2da80f70b6642fc45f92532ab24c5698a95bdab7a2ec2aacd55916dd4c569299323262a5a443d29207148a5a767219320ad3310ecb4bc1a527915a5600989ecad232dac5a0950316ae081c1c78d6aac6f2e34b1b8b60ad0f16f45d3566f8b1e59bc3004a95ad1a54bc9d69687152a2edab46d62117895a1e24188db16a55816ae99604accf0bdc129564d97861f745e5563b97621f745db55d9812e5762b1ccb6f17222f2c5d58b2d16b6568c846525ba4b62d4ab08c52b0fb1581666095692b825884b2684832b79579611290d49fdb1af47f655d3aaa60042aded63b16cd56ceadd8bb6ab3f330418d51e3a3c62ceaaa1d54316c1546e00a951aaad30044ab494b18ed617d273bc3331ced3aee1d380ef039652c213bc6b90dee52fc112821d273e13f413b95111d76024213bc81104ed55a600895531982) (ReplayFast.packedGroup 6 0x1f0c27b95d12cc63a0cac284ef0c160554b3257358eda0e949e8573386624b0c962835f044a03bc03b53758f864dd22fdc6b90f8217ecb98c6f702ae1bcaac5cc1d0536566cac5972f8bf20f62613c733184d4af695e87ecae5b0fcc888430788460c1c229572b8aca5caa3bcc77925555cae6398826ae53215491c57278eca41f2b7ec31f06f65bf49975725887222cab91c31f1259444e59b838f2cee0c7c91c44d3916e444c26993f6ae4322dcad3d5a72a255c7e1838822aa27544c445571d88725c6ab8bd71706720554947571b82a63ac49f25695886e53fc21c80172d294f9604a8677053a4f92b8cc77714850a7627f829cae2f202c1508add0d8a5c5627f87a08ceb19d453884fd101239e4a8b95190c163decb0883d10f395c4e7bd9610ae2313f43fa92ef1cf2024a8a2c3391f3247a48a280d0ae1f227c44d841b0fb6405a997c31f084e0dec99752ef8d8a4bbab44c4fd2d124e0ab86c09502a61814305851d1f8a191c1ed8187159a13fc151808eae1726145c95709870648e2b83c76d23bd5c1646292a8a05f0c9c81755eb84461dbc37a92c127a21234af5425384464b0412957038f823a6c8b086e90ded0a2660e860484a70a3414482eb04a541f635c907cae030e947bc49fb8e5227ec79356ff87ee2fc49828dd122fa1454b2356fd801e48e298ac77326295bee6e78b2eadf3373c59256f38eda470ab74c013002e5ba28f9d1f31fed5bc62cf83449447004c00b801514454b5696a86d8addb0ea479f56e9802a28ca823c37b1cb60d141009046adcf1ae43dc937aadcb0f841908dcf156a2c5ab6dc01b003a0ceab65cdcf16455ad60e486a0ad3b124403b568390521bf44124faf8af23ebab23c8fb11fe235c49e80db068a0d241c7820cac6f107ca9456318f520824637512387ee448a859c72f21654ade8d792b69ad31f046b456038b223b1aa90c6732a414e3e3b3938ea7671d9c9d94065866e0192aaac6c52aa950962c194248ad3200c2b486bf1ed6357c457867b2c05501e46387d31e36501ab06c803117e22bc33086bf0cd622c40d9960381161c9404682f30f424dec28f9388a16749fc8594f29a4fe3ca28cfc0a5233d3b5e9fb8ed69f473e8c03b4acd82aa2b32007c039001d4a5e051929694bf0dec52f4a4fa4fe293a3bcc6330ef156fe39495be81071ca4041428195860a02900c02724012a3600b8a8c80cb0a8c03255fd8e563a0203fc33d00fd08f6359823ca427005c90942398e5e08e2623c075188d555642d9554a9130074a4453a5803a4e929d7c671275d4c8618f9320a1bb217c86e45f380e217ca56ec80b15b9576e2ca9602ab930c84ae44e659cca4b82a04c33328114dde35b9376a0171b1c80555d787665a0a871c65d21c5529633394a4a49711a492552af859e4abaa9bc8fd11f62f9411e88d6a9cb02840518454847b1f8411e870aa7cf1f7c5f250fb8f7243ea534c0b3228d09fe90295f8818700440618a69277e09fc8b085f50b1e16d4437822b256a462c20a84e084ff00440618a690bea163c9df85b50b6621bc434822b0952462c27b94e5082a138409083ab022609fc78c8605183a222444293e705a2551c3cb80c91e85539635c87c123323d0c06481ed06754efe4628868a3871ae43e086f11c021bca8b0c6b90f823a6c37950c588422fd486295289f6b2d341bd8ee69e0b2cbc8468b5c9a4f17045944a6981860044514c8c31af218cc69f87798c6e18e460e8d45111a0b1c066c8511f6a15ea061c0c30b1e033451486b90ef243744304a298b1e03342da80c3002216cc35c877910c2032419d81ed0dea1bcc26687c52ace54da066c58f018603342fa90dd1aed28869df8b8693b72eb45979619168e43cc8b040cd9a4e3c14066831b97220c6c5ad40cd818600445348d2706f2163c35c95fd10c2319c06681f903da276c5108a291ad53c1653480c30022470a534cd2706f2163c061801110d216d42d980f70952575c467822b0d72218418e80c92a8e07b40f986f50de613443d187c50f0e22d420d8a69050e494caac92531e0a55945dc96ef069a5392782cf0516d62ccc1fb823b061e297a782cf05240d575e2c785b30952030c008858f0b6a1ae43dc88610de603240f69546953b2a7439d873316812a765be8735166903362c780cd019233ac54e52c1843a4b02adecb6128df17045b251c3a38651baad2c223074a4b0414682890626094aaa1c1f91cb551be35c87b927d31bc4379953322e14c561d488729dd31084774531386f60e1458c52c792f633bc13151c38d721ee437886f32a66088410b939ea30b254c50e4fd7843a319a700d5331a6357448c249d78d761bc20f2c3a91f99030e06181e521c6163c2d9849d176a2ef45b78011190625ce5e58bc32c9a34c451d41e58186438c4b9858f0b6616d47eb8e01150e2ebc5d88aff17120f9c5db963b2b4a370499b8bf50c1a18b431587a30f5a2944970960d13ae240c4c095db242618144ae82d302620792871c58f1d2316d474885b29faf2da49d68e91917e42fa700c0c30ef2030c4b9867f002217547488bb90f4a481c51f8cab12fe21a445f8bbf2c262ee45818acb1a3a38048df8d132de13a462c780c30b6616d407b849d12e60044b5a88bf1fae3a4424187a52c8e481c6598327148a5a745ae4e91978a2a3c5678b07083a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0a782c31b092a030c32485d51e0a1df405594b92c16294c7218f9f2d1a1184a5f959e9e0b12547828d35074e233c4378f3f8dd2476a782c4950636030c324960b14a6390cb2d96c90b7a11865c5878b1f690c6e24a80c30c92163c18d87771a364c8cb8c94db1552582c5298a5912da390c5ee88f110e61184ae98d031e09118624a831b1a365c645548777018619247e6928106f211844674f05a64615ac8468a3b093a16dc07b8d27884e0dc2554cb712c322e4c7828bac88c34c8cb058a5312da1184439cb65170e2c8c5a883e11b9d1186230960a8ad71e2c58f8b4d23062d82230c6b9214e349c0fc90f107be4c8c5298a5912da23c41a18b4922be2c6218dc495018619242ea856b08c2014418d92df0ad6175424a80c30c921184028831b2e1651a468e8a5119be16f4554431b919e1db47448f3f2ada0de418d8d1d14a6294452c86b912da337c47895f92b1a585463d8ea117e1118646783a92dda34d443994690e4e118496fcb71177e2f145e59387176d425e1c28b1e9d131db41d282528ad74e8c24a80c30c92163cb79856b16ca2e945c38a8315f62e8c5d38bad16462ddc7fb842124be1aac1c28327199638744de8a531cd64f8472192628ad71254b7993a30186095432485d50ad632ccab590972d465d1c393833d0b821f7458d92df154e2c9458e841d1d1115ae2b58b712c323c145c9456ba9b615ac5c587dd2d8d15aeae9908d24be15aa9d1c495018619241d4886f1ef24e8ab32cde116994e8e39382550b1e17542b5833d1fde46ac393966516ca2e945c38ac317462e9c5bb8ff708421aac735848514a640bc11f88e90dba1b643d492009d1312142b293a31d121aac529823f0f5240bc47492010db95996b32974bad462e2ab32c7270b1e59943c58b89171a56bc5b087dd1d121e8c76a8157093a16dc262810314655996b3297478b7a2df2b32c58f17ee3fdc2108a5311d216343558ed523e712742db8103007e180c262458d8b7a2de22b5d1ab08c22d945d28a8315f62e8c5d38b7716a23fdc21086ab1cd63b545298a511c3a127c72189812af911862b58b8b14f62aec3c58b89171a2d345b086ab1cd61f748f9823f218a3b5423080bd0b1915aeb519323297e2dac5d8841d115a2c1c5678a8f16fa2d5c7fb86ab06f6121470e8a5314a229642b58e4311e2495428b802f17c952fe9918bf71fee294c5288a5912da390c5ee898111e252fca90c5bd169552fe21087dd07c243141db8ddb2642396c7aa837b038202dc0378ca0a3d72d7c8518b32a11b584c5938b55211a2da28b2c2cb21e13e7e54e8bb9167e1d345bd4f9389ba11b486f4ec98cde19cc00a95209d070dec8b24de186f63782693c639183a33947cf4d178b1e16cc2da846f18b3044c30544958b1e12541988fef1aee21849778f932caa58d40aa967b19d619cc0098cb5054229e4961840309ee31643ce44959d0612548f5970a892b3a0c24a887528d2188c6938d170d8a1b1cb2a95511d920a0c7e28c349d93055467586490ce6535c00983df1d91345e741849510ea52fc68b96550b1e3892ac5c2cb045d52fe19c94beab0b0b341174d179a4e3a0c24a887528d256143d1971325c255443248d169a4f125443a88cf184a349aa5fc58f2c6a0554675958b0ce652fc009558b82aa33ac2c785b5186a5c347e297132cfe4322693c49510ea233c74194691a4e1b14363965502aa33ac96c815519d6188c2c791e50b6616dc324867321920a8453c83df2176535e73f8d1c9a4f125474188750b1e349ca6b8e250b1e59b4b2a54d790ea51a4ac287a32e264b843248d17217552fe150937b14f23cee1678c589a4f125443a88cf23c9345e9a18e2c941b14a424d44959d063cecb9f84952b4e163c42e8a0d02aa345c67583db29ae0a0a506c6c70d8a400a24ad4bf2b4e163c43094b91a4e42ec24a8339066e27a450689ed24221a12a5fd5a70b1e17bc7a192ef0d8e400c08181551a2e16d467594d714f13cee7418f3b23d6446ca3451ebab4e163c8f5885d0d8a1b1c80181551a2e29e414183d7054219cc2204d1791124fdc27b8d16a3d7163c2f788609e770ea48f588cf1e762e042de9468a3d70ea42c791e510de1ddc2f78f4325de1b1c801810302aa16dc67584ba8bdf163c19b83392006125627f849517f222148f54495892a17bc7594e83ab16233cb3292810b1e35dc19c83370d724404029886920061ba427f8479297e3a0c8fa8183029a061c30585b1024d5996ac588cf2dda4a02741c6b91d065d1c304558bacca1ae43e093f72b16224ab97d72f2b35391e723889cae935a141ea56e189fa545c3045665adc25992ba3c14d23e9599635c87c309ee5994a8b9662adc31f0cb70574584465352b8dc4271f0a34745f296b311fa292c0e083fb13255a2e19588dca9732e9482b8ba691230cc436382a32e3652e43fa801502a60f6c44892c2acf7055442d82832d16182a927c1550882004c92783d7255e59eaba1c3df1cfd5c6e3fb82a129713e8eb8b801529fe5c6a7c9c331080e3e8c75f8f9301225d0604784409f47307468c87c71f455c2eb858b8aae7f594c5e54c2f985e01dab45c4f7258531663ec961118b156162ca84ff1d065a2cae8958522d95cf63e68f2eae771ae4198821d27e146168c28262ae7301c41128c68ae6f0e9cb9956658d72) (ReplayFast.packedGroup 6 0x47d43cf51aba3ca45e63be8868a2cb25a472d515fa3ca1df288dc0750a3e308a849c31f1b9d3d465938b2909062c9279fd56728453c1644e8a5314a223a466f8bf124b53946536844e9c4b0c7c1bd927a9c0b0ce46bb4cc1853a054c9be8eb1011d0a7604a80970539288646286331c0a544c9fb85250d39134e2c7809b0ce2030c26995570b6a12b485f88b714425c5c86444d38136134c45e8e5110d1134e04d86710186134cb908675013619c406197211442163cb8b967c9443025cb8e44d3813619c4061858f09a62a14b8b8a2127ca59f2510c58f1aee29c41e78cea90e32f143d28bb68be72d545ae8b5b26822d4a230c07300e21f62141ca87158e2bfc607427796b60c7c5ad8ddd1659026e04d80c30c9209dc1418cc10be611843b891ab1a3a294c5288e4319be596c43889db9ea22ef2438cd1d14a6390c63f85bd0f162cdc1c18ee688c302ac230886f06f22884aa5887113b62dc2438c46106f22884aa58d1d14a6390c4388c7f98fe2d92438c871273931fe7838b3a94532dbc7838b448be709dc98c828288c32cfc5939565073631fa141c09b0186192413b828308c215aca76956f07d24d1c9808b328ad71dcc5214461aada58e42308d1d14a2296466f88f12bf2188c2b542838136030c339866f04ee230c5148d790ee630742f885f32afd026e13b809b0ee2163c437828306624ad443086b91f2612b42548d178b1e0cc4430877900860554b3d86730b62004c06883570b412a1635e8e248b432a141ed44d78b6a16cc08184a909ae38948014283813609dc3b8886f05060eac37483791026163c2d087791b7a19243378673211a400c19c8155020621842db80d10d5212740698d17177e2d1c5ae922f176d345eb1a841b1a2e3cfc7828623113e2cdc9468b4ca11b1b1427f95b50fee4a4a782d6350026106c150889f2e8629e26dec58f22da16d4aed88829a2f2e445de8a9716b62d1458794d3176a0c7c11d8487247225dc6a38d4b1c5e438453a87b490a3214442382ef062d0f4e2398fac8137345c1e9858f066209dc3bc92ef1b7a19243378673235636745c38b1f212e5ba451981c3084e34741508a59013629e26cecd9d0aca17145914d9d8aca2dda68bc28307a609dc1d3886f0eca0cc42c7877925de2af4075900287a709dc37482831a2e2d1c5ae8bcb07ee2efc5c1838f17260c7c87383d3176d345e141827707a61ba468b955b1e0a2e2c53d8af315762e2458f8b73169a468484b8d9d084e037435a4f0587a61ba4230955b1fbe532ca90831f0b820fdc8498b2721ce2c7276ac5c51701345e13b86e907a6163c3bc828300a6345c76a86490cde19cc79f908d06f23c1459b9301169942362c7877910de21b4b488837054248fc60492d91f6b400c7d2c1030b6d3cfe59d930116a13c1631184271a3a4d145298a5114b223a45ee8cdf11e237449828e35155e2d545988b53272e2d2c6ce87af00424e34638849f1f493b562c7966f0b6616d47bd868f02060414a50803f0c161b140a694ba9a2f2e445da8b81090a534a374c8c32b4d0a0e1418bad172609dc3b98ed4850709dc3b986e91966163c52187791a7e230c2308f05050619243378673182a58d419c81550026106c17983db113e0f7c5288cdf10fa188c3104c15a006042460a42839a2e551c61a8fc505053c1688d8b908507163c2da8d172a8e041cb1a83390506493c1798a788dd309dc3b986e9175a2e4c76aca4321751ba613b877319661ba26dec33125de163c7f788612cf65c44048808f2cf91ba6374827698b30c7c1fb842706f6332c66f8d4b137a5bc443e46e98ee6290c374856508c11de619b91788dd3230c3bc4621963e2e445a6860387ee31aa2d0d7271aee1234ac945658aca2dcc2e08b1c8acb16f4ab844958b1e16cc2da868f18b10f4e2c786b92e4e1ee4a99923f07a6182c30495b51b6511865c38a8315862bec5d58b2316a2109c18dc31f224509de24a831b0c0609dca5c846116e258645df8bc5168e16845974461863609dca5c8603009e125406186730cde19242c7960b22ca294c52c8e4311e24e1c84687dd1cd6476c21692df09063b54b9f849d0b7a596c2db852102124eac6de8019157a219c31042778636125413b95c11f6a55ba13bc31b0c06125406186492c16294c52a8e431d8611849c382770ed63c12290c4df09ba14842bf4277892a030c324960b14a6390c18d965b1f3e180c52a8ec308c22964478908d0fba3c143748f3f0aca1e8c13b4565ab6220842b291e317553c167828868a11b2e94b098b3f281a2c9a782d161119d1186b4696c908c20eac8468fcd153a1f741f491ea8c070c6c24a858f1e0a457c5b8956f177e2f145a3964f074e3b9478383830e6a0c3c11d83df1fde21bc5db897712f61aac6a38cef187a180c38682632bb612740fc95c72945457e782831b092a030c324960b14a6390c8af9165074e21bc8f99387aa4e2daa8f9d60b14b223c45298bdd1c8623a42c793870b1e3fbc8f94e6b8f162e24b3b8e6aa70f584c59f8b6907060c3c81d845301ee06dc2db84d5025947ce2c787dd23b64b7c51d86ab23e54b7e7838b3ca3b72ccc3428b66a2cb5ac4b69515f892a030c782831b0ed63b9488088cf0cde1ae43e090a71e86598c0f682270be24592782c31b092a3c14ae0956f074e21bc3be8fb58d72)) (q (ReplayFast.packedGroup 6 0xfdc87e831f06f6464aa76d19321f9517e4748d0ca7bb07640598ca0a6fb1d046ff428b9f6e10ec045828aa5c70dc46999460a54759145b4526f900e4a8a2fecc6720ee089c03a849282af030c2fe8156a2db165427f92e299d3201c3d04677a04a2daa046c0c3228a023433b84391eb502368a28671011912d65c0908517550f261d38ab8811b4514061934719d212d41e4808c97d749bc0e7408d81861d4c35f937d19d2030c8a2934717d6200c0464beba28a030c406951701262fac518916c99d3030c8a293470b2e05546745347886e4e0225ac4b5002a4d1c061506b970e41ac5c644b5a28a030c35f8041096a317c9c08016896b203425a871ca6fb438c8a2c0c30d7e0bba7e1c6b710b612c47c985b710de04840274eb39c8637826dbcdb7002939fe73f889a8bdf5a141ed43c9a68e00521e2c24d2cb10bbe1e280c305de1d642a985ef1b6e0f2400a45ef81860f1417787590aa61fc4261867318be3acc9ee45538aa6155c38e42ef8b1e17bc1774f3b978a2edc39f8b828bdf21842f795a68bfb14a4b3442ef8b1e030c17784c5866e53421e4c15303663ac2177c0c31b960f241e282ef0e4e1d843a98f3b0bfa45140a98fc3011e13fc6cd97130f32055c38a84c4a28b004c00b91449e77030c17787530ec21c9c6e583c9078a4df42fecfdd100e0a843d085fd09fe3cec53c537d8cc6565c0099145a17a02348759141003e1f6c9098a5c85df0bbc7e24fc3836206cc8a24ebf90fa1e94a6242ef81860f241e286631e0a317c1778eb3900e0a843d08cff09fe010a177c6632b2e004c02042eb85de0bac38f4c358d3221a2566c2f105ea1c7a1e4c0c3268e030c1e285530aae1c7404c9270878b030c35f80c3078a2b341e44ae5978a2d1c7938bb695b323a436f834112592b369a384fd100a56e4a8b95670c010f261e280c318ee0f22510c29b0f7e1e6a374c80715c90f262c783c9066e534406143c98b1e030c56687530ec21c9c1e28a2107923cfc6e586e915b230d475f8013255e3f7256ccad90fb6201c85e90eb002e45049098a5d003d2b6656c84ff15a92b361e28a2101863acc1e48f3f159a317c9be945f00821f1427f8017100e2b52566c0c31d661ba614e966d011d0f1606186bf078910fe0398fc2878b10fc1e286e901861d643f882a3268e1c7c3cd82470f722b3272ed25516a113e6946889c887f0f1472e86e901861d6421f95172d110f1606186bf078a030c27c934789fa201473c4647852e0f6a27cce5d078a545c9a3886109f2024a1e2c0c30d7e030ca7687530ec2191c1e28acd8b1e0cdc0618dcb159a0054afb95851fb953b61e28fc4a0e341c45a34fc5919e21a2566cdcb2e19191e7e2858f01861d4c1e28e5d0c8e05541e8967925c25c4c604464781861d4c1e28e5d0c16181428e84ff2e26191c9bd8187159a59e27e2c3c51cba10fe061843f18bd3ace2ca8597008110fe0a9829d011e165c21f4c5f9e0a022c62f871e887f030c6e586050c163f1428e84ff0c8e01040c38339079f168456643c581861afc72e80c3079e0cdca688337078a10fc151889307b605345fc43cfa68e0f3c2ca95112e810f3e9a38861079e181431c83cd1d664edc0478cb4a68f165cb364e5d9cba1ba49be80c30eb21afc9a387fb0e3a12d4a76534781861d64ab783370fe24d1aab7c6e901861d64ab740418082010c391556fa6fa3304a2f87f11f2e023456c814d2a2232faab2c4b90b652fae25a8bea9cbb030c72e95652ade5c4c7d980c32ade3974ab2971326fa163c6608fdd2ae3005c00a9678aadf030cab286bf1f5955962c78c352aca1b043619678aacb218419b94650b65555e98994beaa970c7c5a9552797262e0ca89c5c5165d53b680b8092a8bf4df46608fdd002e0054021945f15c94e9625593a4a97f109c72353478e3e092c0f8967327b93eb631b93f7183a18e45fc829b2e5d313e627885f29861f1c27b965f1125313e430969f189e1f244494eb397f23aca782c72320b61c7272ec0c30d6e163c5428861067251947d640a7900a029a702c71f0aaa1c8a422c49127ed030e06190e309a520e61d38c6c8dcb151c352449591924c52239c7db1cc10f4e5228bf2879301d431894228187134c32e80c30b1e16cc51083c907a60cc443084731aee0cc44308fef2cf659521e4c65d0b1e16d42d988c9278221a4436966f0d1e1d943b995670c161b9424a811f0d4a15c441c884525b20f2443043d389a619740618a210b1e16d42d98e052e1617cc1e984ad095203dc2c787792caa57bcb1a833902aa040c566837b063e106c2d0837107be25dc6a5909329765bea1e9c4d30cba030c2c785b30d1e182c0aa966f2ace1b945108e052e1612743bc965507a630243d087a30fb64d1c7828bbf170639745db4f05884e3c129a3cb81177a39745da4e058b1e19742d98a85268e12a47028042a68f163c32e85b32cde1a3c9a354bb9ea22cb2a5cc7351c29528e5df8bc516ba2d1c1fb830f0476297aa50cbbd17962d6c5a2964d1d060c7c9f2c23b1c8d29e62d08a79066e02429d1c31f205933fe19c8cfea68f18d48ed9566a68308ec980c7dd1c8d0f066cf83c116f14bbe14782fc87830f045d7525b913e334443d524f85423cb2917cb91170247ce2e28b2ca3d71aac99751e396ce2da45b88b6b09062dba8edc6b90536) (q (ReplayFast.packedGroup 6 0x3b668ef8ae69bef0c3415c88229bd3054445d88c11f463b647a6815111763e8caa080f70b1e0e1c6f48df7064e10746f7943f12ed37de0a888c111763e8caa080f71bd2414c1c3858f14e62bac5b4873117b228bc51a8a2d1472351c66f8c3d17fa23c49cd831d063e0ca492c93051bee0dd49b1823b2bea34346bb94629bef215420d83671bee3d129cdc38701ee0dc420d8f4510164e6c08294f89bd30e1c5de8b6f17b20c9c6f455419a5e05427a6cf4d17853b660a888bb1f46163c35f8ed9070e55040a886611eb6106c35f88032ae249cc4bb8a2f1df6364411887270e3d55c60a886610b1e2fbc97a554182a219842c78bef1176589aa70c5c31701537e3ab91de9f475c5c7d1971d2a8138ce719836082c3063c0b09078a8ff2c6c8498b48a87f05443309658a4b31eac92c53b1a33e28029d7c30f046e41e42294d7f937a35fc1b753799f1a0bec45750fb864608341a54f4d8b1e05445b58327070e3d344bb8def01ee34ba7a6cb6b083a337c4c08f4ca0a729ec5798b6117a232627a6c1510cc24de45b54eb587ce2d22653c6b7292d328e3848ca71b2119c63b3857a84572d8484b8d6b169905460a8867101863d6c046822b25fe3d3232cc65916c1313eb388a4498332e445b08b8d166e29c61f38c41069a21fa513c7611c11210eaaf8ef28ceb414c0724151989e19d45c78ba902a213f49d78793895a3ad20a8c675189e2ea411586712d1e2db45c7879319464ebc08281af09fe2cac7a28151018e2d623c9cb6d083a5a3c5c7858f0f2616f45bf916909522cac0a894e08f275a3c2c788431e8919d6627822b0ce21e4c33a8c192d6119d63c98c4f04565ac440484fd19d629c433a8e79029a05541e8947f144d1e4e627822b0ce21e4a627c671287e4ec4627943f0ce2537c60cc80921f63062a8cc6b70ea21c72a6fcc4f287e202427e8ceb14e219d473c814d02aa0f44049947f9f2e30229d8d3b11f6e3d12627d43f0ce213f462793af095a2c22a1fc671045651fa3c8c41d19fd05462c795791fde1e440a89678a8571074a6f4c7f98fe2e929c0d5dd06e14ade00995709f5b46bca1592b69d4722d475188b29c1f1f847074e6583e2093267fcb87169a460c58f4793989e5a3c14e84390f263992627c809270222ba3c9c1531d62313c047879319fd313e7d68c4ea70313f473c95172a325a7c442829b0f390ef60a083bca6773f2c99d52cd84463f8e1d1835c9ccb10e445a4e0f84822a826dec7490e962cd262ec1f901a63fc248dc91b17825bcc5d8491b9fc6246c5a14c4998922f045d8874316f93126aea965516fd2fb65bf848517650a265c38bed174508ae338822b018602349c0880f05e63174518858f0d7e5c849bd87a10ea65c4c28f87d90b6a181403892cc84570a241158b8f17522f1c3118671189210dc5b68cf3149623c451f897f148a390c1f382fb183222bc20d858f012a0c9c1dc92a502622cac3028e65287e5b9c6d6801125762d0c2de8b7f009a36f4270883d1c1d312645988b51002234a115c80b1e8a08ac35c87c126f508ae338858f0b665d7c3388c4905122ea4b8b8b6d2eba2f3c0088bb30b1e2e3c24e85b50456462c20a84e12ec22d0c02696bcaec32eec95d823b12f630f46b2575f851219c45d497170bea5d764058f4505ee2e3c4b884b11d6b16f45bf42898ce2202c1448f45115e50fcb738eb52eb75d64babc5bf174a5d5c5d1575997162e24babc72b1b213ad6b8b95890ce23ad29bcc32726f13ad65168bfd10163d1420d858f064e0e1c75a565999be26049bc543f8d7e5c8441b937a851319c4405828918314de61f3943ea2db1adc9bc42898ce25c5c624880b2cb200441448bcf1e8a106cbab858f2eb245b42e385bf0b6a040c59157598ce2202c7a2841b0b1e1b1c430838710ca28b45fe831d1d695d5e2c78b61064e0e1c6c88a2d17fa3ad28b6c09522da0242b2cc67110164e0435f82f70e4a12c458455dd883a2d92aeac73d2cb1544602682529cc72e943988ba698d331a41108076989320046244289812a026440586b90f823e6cae295d51cc65774a888288aeab0f8c47e56d1861e5b42ba9c6bf0ec249baba8c28f077d5d3e9038b60ae9b59bc5bd8743175d5d0e77e8b64a5df0bfc97747218ec61c82ad7d5af17195d06b3d8b7b0e922ee2b9fc1af11695cbe04781070b695c8604a80991eb61afc62f57119826219219fc33f12b15c360268286ae072b9c8448ae2adf74b7c5b356f38e8a2d02b78c7a516ad5ba65a287a516815b4e5da8d6717793a3e7478d64875f0ebc14256c786f60e1c5ac52b1843a4ac29e9cf7323e24f4ab58d71d2d1d56de97086010c0a13dc0a38f972b6d05460a8860aac0f581c1de5691a0ea212ab44d66f0e6e1ce435c87b923be2cd2b3ed1af069a4d8ab3dc7310e6e2df2146c315043e0a32b39d63516b5086e35e821b0de559be395873716f1597e398965eacdb339403b889305961bcab34c3a327a1597e3a48b7aacb31d245bc56558e7e2ecab27cbc30e7a2ed2b22cbc31c2a2d12b1cd225166958d6a948b6ea3f70cdc8fd55f796a22d5c6fc8b4aab731d0c3a28b34ab4f0fdc65c559f849251ea390c2490e41564ea768b50ab1b070422754ed863e0fdca765117968a2ed45b7911716b556165a88b190b962d2aabfc38f162d55be1fb8e24a327) (ReplayFast.packedGroup 6 0x188c5e55291a5220c9c5b7403f820a040c6db803e8b6316c40d88f04981b154c78281b10b6d08ce1c7830f040e109c68e831f1c92294c6a7823311d225b449683f307ea2c341a386ad18194ef69de9018a4431adc910904caf072174961937f0c861e341ed578184461bbc02784e0909f44348588105109d073634e86a503060732671cce310c948ee95781890d8a1bdc2938469247601dabbfcaf702a22c4a29dc0090166509464a853b09d55df60e0816508a9547e3d2951eaef721d4140d1c5074a3c441404f6783e20cc42208f6707ba10140ac57798d7e372a8adccdf22b55dde326962eaeab0f94baa5775979619345cf577399564c9270bce1705030a043ac80ab0eb2130c2588564aabf17045c84d45816e40c2140c75918ee02ac5418ac315f62eb459d8b23170e2eac1c284272abe17540468b65064e0f9c140862b1a8a260c4c78a53077239ec68e8d1303360c0a6a2cb65064e2c8c1c28b871c865d0c9c0823101ee32046ce4281864e0e146a2962f1b8229142a18e4324c63e1c140555f8eb231dc2138bab01565af46a28a3f195622743ed92ab1f8642c2955cd9d170d3516a9e88790f461afc3f88fdd0e3e39943cd45ef8662230c9558407111a3514aaf817d0bdd5dc67219030ad231fc4424561987b60f540d58cb4aa57106c1ea9519884e5862415cb81090a2ed21acc6191a1d041e083821d21a1041e083952b0d6e1d64a8c882b06b154ae23397269cdb575c81243598d6e39b4a8c414381320c5a083c7590d6e01046c4810702863c14009905b09620bac3dc8358a50b3bb45298e4320eb109c1ba435990962124464907482871adc19a9735012a0932083c7590d6e01042c9871f0e461ff4a23810719b2050c3e7835882870cd40a1952a86b31d641ac91c4a2ff06cc2da482b9c3220ac8ef4359a5361adc8698d89043a0d64020917f1e0a004c25887fd05d65a428bfc593020e45fc2da50e98cce1a724a0c31f21d124ce5e5964d1135097611d84a10fbe1c3a088cb5b01a62f1ca858bc707262dbc19083e1068a25a45fe92911a9626346558ad7152e19fc9428b9f07260c841f0834512d225fc20e83b705ba077ca94813902762ff499080b71a96263465e8cb91bb613b408881c504ba24bc499894111ae422c12186b110b14a1620e8ad7161e17540a88bcb1fee00bc9369284a4eb0fdc93a576f830206840e7576d9a3a109c7598a52aed70c7c693576996ba4c345e55767842e429a874c3e121d2376abb2cb51084e3782323c3370c8d3cee46188689b532e4c6d485c3179129863d38a609b5312f44748da92eca3cecbb38bcaaecb2e4c2e28b2f0b7a2eb45db896d2eca48da6d4cb930b7a36a45d657679726171459784bd08ba2edc5e28dd30f4a2efc867928b168d48de46291e5246e2d1abb2cb930b862f241ef83f707c22f2c5b885bd175a2314b589763911e1f2478d4da9aec612f45c98bb712da23a4a898495168e0e3c1038da9231a31c2bb1c3f707c22f2c9568b70aec32efc11d91caa3f70ce48fd575f840e1d043d29194aebb25b48498b92ae3b127c2508be6ae2f31bc4118fb90562095cafa571397122e5c3078ba2ade7217c2c88cc706b95af68e48b9f1756183c5c844d589aa014ab58c8c52d3f223444584091e3541261fb9048acf31d84435555d9c2a3a1e7438bf48607113422783032ab9596603b8ce51e5d595642e885f08f1589e2958640abab19e42d955718ae6136c6d6869eaad7007410a92c11b1e005425690deaa83472443e551b8a524e7aa7cc8051e09533e35b87550de1525e44585250d4d518e2a585570d49315e1c1823b18ad50fe2c18ba0a7372314446888b256f18ec8f8528b87523ec2871caa91f62030a554d0e3074a0ea455450e3874a2d745c983a9165e03845d0956b175a4efc5e583f70c323892554cb5d063e2cbc5c9914516e20f846e7896917fa4c8407b8d2f155142fe35c87c1238642fc2aa871510221a3cae850bf8d721e643cd846f0d1e54cc3ab86f703d62a64a328593292d334668e8cd12bf13a4642f86671d2133266648fa3a17e16ca79fc3f7061e39042264def87ee109c6e886b5149625b472188f106864a2c91c4d9b9c861ad20f9c1f310be2174702871f100e1e1c6cd8014819316cc2db86790cf6032401f90c910162c526f4c809100612ea67bc6b923ea1bdc112821d273e147403b4c39832606441b8445d9726533c5db428b97da2e3a0a8c15121c611746f48c3902a222ec5e38cf716da1074193828b2d1e163caa0943f01ee04144bb8def0cc30e1459545f58d72477a145cc3902a222ec67b8b6d064e10745e388c11782198404a880b116a3cfc4bb898d18822d0c7d180112a8203dc6f78379070a0a2c595804d0be93e8e61c8151117633dc5b68bc711822f04193841d10163cfc4c68c411686198445a809501160b4c1f38b8f15a62a4c35f972128f64dec393876317662fb43d1946d10f6163c0988a45147e1814474897d12fe183437086d9076e077442986ad227e16a44ae80b311c533de61c97172d6130e60a88661187233dc7d14fd18f7e3f444244fa3987237a27a6c2250de537a60a886610b1e3e349bc92b7035e34ba61ccde908bb13f461c81510cc2163c22e4f3fa87e216c9394c3989fa20240a886611cf2545c79f860b2dea30e27a2c0172a35)))) (q (q (ReplayFast.packedGroup 6 0x5f440286bf1f662a949c18bf92c21555666f874517ca239c47e8a110f5e499c3f588792a8f14345004c978d7e325aa8dc75d049952e65cb8741167152965da874116894ffe5c4873d17190ebeb8683ae88db11b400e80752a354f4e1188e46a7271fe485849e9809a27a29c5c583263d4de60778416a69712a4ab55041864e2ff49a58703047e422c487416f8402001c836834302de4102984c8a10f4148764ca8a3e80830e8c026876f044659a496082531b460cd42468040a42706cc8b4521182a248443cd8799272601d49c4521182a21f0c3e2938927261e828ffc67b0cf2004a8eac0370072472a8e0c89b05ce227a8c3c7590ec2236a8a2c95711b204f48a34cfb99f6004a8a0c669021143ae864941b0cce4de47db9698a1935a7c672863d0816223a66ec31f1dda33741a14d818d721f0444586f10a4e3602804c81708a93bce447863d1f29311e19e83e10686311cb7291a09daf470459c4ec18b8a2d7a615c8c50f7635e431d863d0c66223478d82c7058211dc3fa8c2b0f3e140400d801d08ea3b5a623d6f9171130ae46287bb1af218ec31e8633111a3c6c16382c108ee1fd43f887f7188e30ac3b8801310b61b1c36292d92b8e1b14363808f27163b040e48df503465552623c8c5106221a223bc79d182e213423b85710a01275e721892d0d565bea161cfb71162155c45940f18132110205fcef313ae0b0c07888b701260cc42038c471376031405f85a108823e642da4ef3866203c42c98d76988f311c078801905862314198840723fe01d4038864127a5311e16188b72289275e07880190662101c68280c1188e47fa078c2c3116e024c198840701e20d7c4dd83db0b423444151808f08823e640d781ef8b2216d2078c2c313ae02340788d19116e024c1988407074a07bc1b18ef3137601cc03883db2f060a8c4308ee38b22023a0f7c331080e0b34b4282291e9e0f6cb0c9009003a07bc0d5807308821e8404c850093af03c43e08d189087497c38540f1858622dc0498331080e22148a2921d108607ac15f808f01e2061c864835f0d76219c77186f081e3023c078807706be47fc293886713ad0b0e875808d058543ae203888f1e8a0cc400c8f95219301c40c391fe8587101c446888f0a563d14198921d058601dc421818703d647fa049c331080e0e9c1ae835f011a03bc0759009057e01dc049888d0a56223a049c331080e0e9c1af80ef011a03ac804835d03d60afc45b8091012a2fe404786c500ee025c46184f50f3220447d888e12d09024619881590b421104688408f812602440478012a17b0cc42c88fe8a0130cc420393ff1e9d400e80e85209ff35a141ae4f45880e32326b8c6eb29e530d63d28f5e960b199c9bc4af9a4b223f2546c8bb223e4adc4464a338f821ae48c34a2b917627364e6969e944717ac2848878943f0e4c35a49ed857a0a1a156c3bf1e4a0ab414849e98af21dd426f49cd98365d8a341c29b1e3502b611d889d1c8e01ae52988551ff1019e190930880873f343b58c3510d100f64878a3f1ba100ce3b28d70802f109c1bd831f20910056721898f08a5004e00a8017002628cc00b8013002a007c0198f45007a23249e08c831aa6288c3b28773015a17144f69141143e121443683a7274e42f201ec0170026005400f90030b1e551c341867d0b7a22f469f8a22806701ac00b8013002a007c801858f2a8e27a4021803d2192019c4098af900661a0c33e85bd0b82288c50f852119025c643b583a710ce02b48a089ed217a08ec18786ab040e098c62b894b0fb62ff4458898988364952019c0170026005400f90032a8e529457c806b0b0219244e6898900662a3451185c5143e0e9c1d490bd2282347418f928d0466392451591d504764efc3a980ac951b005c0098015003e400c2c79547294a484433388130c9243245828043007a019c64080ad1022226c52a8ec3186a21a43b58777151a45046da92e5297130d6433869909bd2be640980170026005400f90030b1e2be4aa3803d219221b461a94a5118a1a6c90890eb025a109c30c8a1f1a1e17149098fcd144530d600b8013002a00f486486830b8240a450f406b802e004c00a801f2a8e0de4436806b0d0616f45118f3907064502035c379002e0054009803d21921a6c0968385143d007e4f48017002a004cb47806b003e551c3248a330b7e1a0ca5292111aa101aeb4789e9002a005c0098043007a43240358a330b7e170c3418a23160a551c3b3877520121924a528499082a45040398c352cd540262bc84da986b1f6c804406bad1e005400b8013186a01ac5114c35ad1e005400b8013008600f4bc649e9802a005c0098043007a1c9cbc880ad13d25a3c39b87312f1d27a6bc880ad0e4e005400b8013008600f44f4801f0e66288c29084df186a551a4f4c9e91446005400b801300861c9c01e84df0af25e448648cd5018619f42dc49e9af2202b43938017002a004c01e873b0e5a27a48ea95a51d324a0450f88c90b961a0abc8c01300ce0054864801700861c9c5828722af1f3d14511978d89be15e451985bf0d055e2e3b3907caf1301c414d93b6a6e71f149b95715a89e5c52b96cddf060e5cb422a5787af0e21b28e2c3a523895e1e4378773119d473625890df1f2600742358fe50e462fbc17c91ccaad701341d18105020655ac02157859726) (ReplayFast.packedGroup 6 0x1402166c09906621de443085b704520b343628d1700ea140481157c3866226ec2d0517f86625f04b4282a306c63b8c43086c5011e57bc06083d72f8645fc00957c3812e110433c85b4af830f541ed97b30356044c0098679101216d42dc885b0a9a1e82bdfc5c5170d4e8e9d18d1c9dc7164c77157bd915e22c478781b3002535866868d612f715eee69f8d9ca5d30fdc97457b9861e1d0413157b78c1e2e82bd0c77715523ce24d6c6ab0902121c0148bdd0b06358c3ee8a3b125a5a9c44d81e114a226cc64a85e3017614e44d6576b83c21ca435586170c365c5c906976b0db95c5e39496310f525c5abb5c1e1063e57d298ecba316ee4c7495552b7a5524adc779573fa3e218ec954531d84aa1aac2c1892d063a23a43948c9d17ba5a9c2428c710db21ea43d3973f263a5cac2de8b50ae7f076c307861b15f62eb4afa88ff14760c9424f88dc98173ec42c1873f090a095440986c9117e23145e58a97161e2b5c5968bbd0fba1aac7768a5311d22f7449686d90dba5b4c0ed87a90f4e127cb9f861b14c2302cafa573f925a0c7424286c92e5617cc98ec8e912fa1b742d481f901a638fa19cc3392639598644b902b017e233cb9f519b96fa2e045bc848316f53566046863f017e35645a68b51205716f45a5971922393566046863f2cc222dc461860d04aa35648158ac3172a2eb42c197a116460e448cd8a5314b225b472188f11b3a5dac18f84271bba48e407c892d14ca235411886a919122e92bdacf3900a1466e6ac902b0c1a023431f9661118622dc5ca85832f422c8c2e28bad174e2ddc213889d0fb61f748cd8ba4af432eb45d383a92e3221bc5bb8f791f621c9c5d18289174a1f743558eef2e5723a44be892d18e2417e1a085a8a0573564046902b2f5a0234306863f2cc2356481588b721765cac2b285830b822a9c5338f3906f2347418f976d14a62944724892d1366078c2f185e708c6065c05b905f01fd5cae32690a8a0573564046863f2cc222dc461860d07525c647bc8fb12056469c326909ca05702348d3909d1a3a5d1c2c18a511366178c5298bdd0b7a2adc53b8b7916f61aac51d8489125a14e422f832520553566046863f2cc222dc461860d15762bcc53d8b87170a2e345c9864d2f420ea4b8c886f16e656bc7bc8fb10e4e2e245c586ab0fba38746ac889b037a070452a8ec320ce5caabd0cb87011a2e1431f9661116e2e4c4618b8d0c1a5e84bb989deaf432c7c1c88b870386193453d8af315763ffc2b1855f084e4c94bb68a5901f623c47e397a108a55ece1ed83d503561102bd8c51d27115ebe5299324acc35cfcb3057ada1522e52bd5cd5f1ed65ea621c84370025598661291e52cc15e9640591feaf430fd4639579f91665e7617d84391012004ab9fcc2523ca3672b94c31f084e32ac5fe890f113a495435487db0fba08c49c28ba49bbb0c7c6ee5145a37e344c1dc83b703360aac8a28be4ac5b030c5d08b2f07ee404cbae8a449b5f01cc21f8daf07ad24ce4998bbcabbf2efc5a38f0716e155c635b8da30de614a495f4f3789663cda861d571175a430c3a98ba50e9a09545ee8e43299a0e0cb9489f0aae31d4c3a6830f174a0954721895104760e0c63f826306621ae46bb81f9288b164465fc59315ba023c12893f08b2b165465f4e0b8546382a9b0c7e9085e2272967c61321ae3d7a83fc6b120fd27b64609360931307dc1ea82311311084e10989ed2bbd437eb168bc6a0df004c1259405100e0bf27eac6c1096e20b62d986650b6316dc2d885b28b5b41bc09295ab2f3a216c2c88593011e51142d68755043a39dca2e91730de60de402787db0f46137c2ad882d22ba47843a58ad08b5b41bc09295ab2f3a164c2c8885b0b5a16e46c6979e8b5b41bc09295ab2f3a216c2c88593011e437c3b1804f0b1e16b496781f10e2e042404b81a32ae23f52967d79d0b5a41bc09295ab288a216c2c88593011e437c3ad973f0ec61c9c2c7885f0e4a513c3ed804f011e56ac0928097034606bc0d495711d62126428084db0ab60e341d88865259e28d45168d311d8632ac3d188211ded5cfe092906f2f3a216c2c88593011e437cad586672e7e34daa22c5930b22023c42d97a11a6e5114bd290df2e7f25c438b973f021151162c98591011e5114bd2ce7728ba0ec2a22c5930b22023c42d944521bf437c3918247009d51162c98591011e216c3b194450e4a07a41d89250a88b1d6c3b18b43009e2f043938bc92f4234dc2c887db2f4a2f1c187944509b6156c41397a7a456284aa22c4991b5a14a4ab8889303465112bd2cbb30b1e2e745c787a51546291c7618e14af473c6c95457a18b26164442d86652f3f19a43748012af3b41bc2db85b303625e7408455abab5656a2bcec33518510f161e28012af371adc3aa9798859b0b3411457998aa63c12b7cc7572df1494642f9250a6131afc401930912e141be2588125824a2cac8378b8e9def3bdc5e256fbadf62e5ab4fc6bf0a3e4e24b4f532b8c9a4caabcbc87917955e563268b86af272ddc3268b82af232edc5d1864d172d5e3e93f8a86af1b2014bc1c80700255d8e2cb8595011d5bee39e8b9aadf31adc9e856e584860dbab4fc7870e395a3e7369133240d59ae30c8b92ab8f362400955a58f7a15dc423556b972618645d047fb8ffa1fec009538399d613f4337858f0c02)) (q (ReplayFast.packedGroup 6 0x318c77198072385230e3b684b1238517be9ce8b60872b0cd4a32922284cf0e5413385ef1e761dc43b987273012230c5c48b73166e313469a8b93169a1304889426784ce0e5679d87590bde2e2a133c267017e17bc6808f3b0ee660245c48b37163e2d84b3b86ab071247b4626878a84cf17bc6808f3b0ee21d643b987271ada2dcc59b8b8b163e2d348d096770d560e54023831f04ce26f44a64d6d8bde60245c448eb911a3c5c83048a5883a47b22f7cc4d118617bcbdd8f3b0ee61dc44528759301234049569407303117be79d8771114a1d64c0487731a02230c6b685ef11d535b669a9818914b2294a038d6d11865eea6b6c8a5118634d2578c5c51641275e2e28b18914b602479d87270ee61d64c0b97f3114a34044618e1115162d545d78acb167e2efc213831f090a46d410386572cae275c95183e1130625a46b683b917fa1ab409e8af09c23602479d87270ee61d64c0b97f3114a192468088c31c222d4caa58b3d2f222edc1be823b255a109c4eb8b6710da260c1f091ed075635e41db86a90c7a0a3c9db883120da072475b4e118d563cec68087731d0638445ae8b310c9a109c11d8b5123da4ab45a44e119e761dcc2428727301254c45a3864d1c2154c618f8e830476130491c9530afe72e5c59c8b9917422d3c18f823b2fe53406c0b8f3b0ee21d643b987273012230c42b8c4d287e342cc0e981f304208ec6808d3530265fce1c184c12471340668085831e761dc4c0b98149a033cec3ac981730421dc4c0f9809303a31343b98727170a342ca1f885710a63404bd7897b09822e1c61e98132fe627c2bd7d7af1a015e56bca8b84b0432e642c18b8ab03f2dd42c18b72b03b2e5c2c18b889a17607459c4c2b963e160c590478b8f162e4a452d8171e761d643b99809118631346158b53167a2e5c5d78bb70476109c92a8e431af21eec529888d264a22940c48ba30fb63c6c31d847785820b1c23b4c2b9186602479d87730eb21dc462688eb18562d5459f8bbf236a342c5b44af1884e4fbc6f0886d11be0eac4918af0a36b3cec3ac92ad174a16f45c54c2b989a30ac8da86ab1e761dcc1bd8c4d0ee26024c0f845d2a61607e18f84271862605c79d877316724e8cc0ec583166d46d646198091e761dcc3ac877111d62cc47838b49255a46d45a84c2b989a605c7218a53303a2d745a7932518562d42c0ec8c330123cec3b987590ee231344758e4314a63134c0b8f3b0ee61c9c2608b39168e4c94708cc2b167513064bd8c3d19de25dc6a386ab04764e3410394af0982452a475cb7916962cd45bd8b83063e081c1be823b084e48e447589770f46352c708888cb0372d745db8b71168e019c5df581996f22d2c5af8b3500ce2deac0bcf3b0eb2030ac0acb75164217145c25813969e60462c18b4cb01f10845b140d181a2023aa3fd47f16c160365b8832116b950fea1f8b92b017126426c49d7a64625b44eb92a2b0131d944618d80b00f1d7c2588bef0aae16c2c02d03d0ebe12c446788a710de16e4a188105075557de187881316961d34afb5803917e199c45787150b714b2e1ef92cb20254d269e4807303064d22b9ec7672e794e7e199939ea9e70e8ca7951278a62449ac00c7db182d589e447962711195e8e46297a2afdb0f7c77957a3a7365e8c1678ef2a1d722dc9df876b21d529e653c97ecafff22dc88057fda02e3b8abfdcee31aed35c66b891f4a7872eb45fa8b64a007400c29085b30b72025c9e148f38ed623cc25891730a961482653c4b7194d4ace95985e69d0f1d347434fd7803a1af47eb57f99e0e2e62704c76d1c114186445906111193a9635b8ea4afef0c5c42557af9c865eba7a2cf45081a103c6728cf6afeb3c6c8784045808a136abf9cb930fba501c5c64f4591761f5a67bcf1b223d00367a287c125523234006818919ed1f5e446888f0fae3c6a076c0ed011d53063eb8f4c8cdb36ec42844cd899a5302335c66b0cd95a6681e941b0cce2c14bd58d5f2d315fc635b8ee30b223f5c8b984b1101a1482851c74d21455c261d388e09a032cdcb3b970899b71d341cd830f07ce10846808cdaafdf3b8c6e5539f86620cd49cf8469011d50a61d3942880671ae401957ed8d721f04646888b031201dc165923b23315faebf486b9011a4fdc28090f10aa2356405457e98d721e7c6988a9927ee35648784e879d0e428abf3c6bf0ea6470c85387c1017e4fdc37888932a6635648b84a798f8e222c419cc510a4e28ca336c66d002507d653c85a103ea20ca1a6c34d08a95f9692585510f355f8e15186b90de25f0c9258ae0afc30fdc3d187b923ea2f145f88a4b11e241c420d8f5302f705ec75857df90de21b43b888ceafbb007400c8cc70e2e1bca836c7f50fee004a691cd23068e41b41a5832507ea4832bedcd310ded5f667718e2aafaf231444557d5a1ae21e2b67c7290fbe5b3c41057d38d561abc1214ae58d92204c5728b470a6e1d045004af9931e29149b1930515f15f4644e8e6114a2186466f8b9b1e7a2e5a078c09701e15f3e77185b4af9b236423f88fc875f1dd41d748eb863e38bc4758c30af970cc41ed57c99b5229128f6c32723da4092be3ca512f8b337c5f857c390b645fe3cd85510f3d3ef64028fbc859b45fc1988099054216841ea82fb02265f0c1b1835f059a408e42d85910b1e345e3cd87a10a3e) (q (ReplayFast.packedGroup 6 0x3ad252fc89706fa012408585911dc6217c42d830f14be54bc8918cdd07be3d4c151918381e258648114e958ea6319c66381eb2c323a52891c1f9040e2ed43a98c6694bf109c187837d063e0fdc374928d2512337452f8d13113a263c0fc803904b61f6c4a8896d1c86355c844834524da40c406d8b88a22f0df42c7859110b6445c75b8b9317422f2c30c83f70dd237445db8a450ea6319c4b69542a22f163c5c58bbd29662efc79f8667117e3d2e20d88b29e77163c4648c7717162ef45458b03159652cc75a802b177d3bde33388ae9dab163c5cd8a8f159e2c1c5c68bb917863adc30c8eb517893ade63b8d5f9b62199c45f8c6d3006357c08f93c89d6b0c7c756c38f1bdd318e2c7859110b62a0c57d8ac316a22e9459d838f063e318cb5e8bab1d5a2e9c6a988bd1bde2eb2756c3f7071e1ba46e88ba3148a1d4c4b68f4b18cd318e59d8b5118c61d4c7444c6384ce2e9c187838f1746081c6318cdd175a367645b856899bb0c7c2138d4e98c73b8c1ef83e116ca318c7058f53054606ac65a8c4d81e2408a374c38f17e60fdcbaf8a448cb31db46264049809239da18ccb611d822c6a117c22f2b1652c213dc715217d014646d8b688093216c02885ab0cd2012464193bf2f3221bc1d585911dc6313418c404980a2199433480131dc6217c42d80490ec21db43b9824506322314436827b2c350126024833591924822024c0510cca19a432c877d066a012232cc0510cca19a400985ab0b26164442d86e8809301242c78f3b0457163c2c98ee3217e514c75893d51ea50146024858f0b261644771805104560eac43688c9118a3cec32c85b90d1e12ec2aa8e788cb3042408981af1d6108ae11580510b2616443b68773063223146ce85b91d5a042218cc0491da908ae02480510b223b8c64193bf10de0eac626822b15510a1e771885f10b6227415187db204603c4796422bae164d7c9ad4213a76a2ef2028cee30cb221bc1d5824710b64e143ed80491552217c028821329120de49df8c830b263adc2c7975306320a1c0fc81eb19ba5f04a95822b165a2d6cb618b6e99bb10fca1b94c684574c8c66e91831d6a1864afc822b147e32ac77b4eb594fe2afc57b9123169d33765a683f719b908aeafc822b148a28fc8c188e912da32ac95195bb16961cfc3d290f68cb3164c75b80491dc6163c3ac87530ec260541d5929f10da231475a871520460a8ca8c91170cb21864b2e9443162e171459a54438b1e605494f86590c3254e479f830f0f4a4ef45a44eb58ec201243a995270eb21c9c2c98eb70b1e3b8c42d85b90212044c0d78eb50e4a07c48114eb5a53e60543ed8eb12a323ad488bd11717853ad694f86591d6a18641fb8e609d6f025c75b53c58c323cfa75acb571d6a2cc4af68b529dab5c2c9ad8ed50be65c2c9ad962d26bf17148cd535ba9762cba6d7c58f0b261644771885f10b60a8c570879b2f861a3c280881105f636bc2dc5235969a45c62e28b4aa1971eb41fc92349e7754bcab091711e7657e45228a3f12da32ac9518b5d21962d22951c3f71b9e0c84760529fa53e55fc58c529f87220e6c598518396422c6458d86191ad545c658c8b2f11b62c6a79dc61914fe2afc57b8b4f17423ba45b14d9d8976151c04b81cc8093163c2c88ee30b02216c79d9171253e01245828667278a4bfc7db9582896b1aac60140499e76163c42d85811dc645c494f8049222a53fa024cf3b096a487c2c0917108364c8c19a8d9d170e2c7c5a68b61230601243558b2516f2172c5d1520990d24824436525f8cf24d7a25ac58f10b616047718f3b22e24a7c2c7921f2d7a106c771858124be291488a84b529fe57e294fc8b7117e22a4b5e929f148a12d4afc82a3297a1e6a94fc8bf243e22dc20d925fa6265614721896d2d7a0c7c6f091d51862556c1fb8e5b068a3744058892d14962354478806ea48f2c842e08b84a36b557c5d54a9d8e4e1ccc54e925f189a2de28b8d4431e76163c2c88ee3097645c445988b7117e5af42dc81131d624c8c06395f9148a25b42b28872818f2cb45ad8bab1722031c5b74f1387ee3c4a8b8cee310be216c33d8013223622c4434886d201e09ec1d5511b8cf6229c85fcee3280a408a839c8091fe7202c0094f3b8ad222fc73b4eb7897204242dc4e778aca4aaa72bd7b71725383613388c51e3641cc447433584f2099c35c87c11d121d4c061833514f222dc4628e0d1cee3b8c2c885931cae54cc0168a992f861e6c280881100e6147404a82fb02b23ac49234e578b223b8c3e08a3315c2395c6d98f1721e138363e086b90d1e28cc70687989cef16cc2db81b11fe64d6c33e43359d12099c05f800d116e219c85f8e771dc635dc2d985b7066a4a7a744c27911871ae43e086f1214e470ca9980bf22e109e63b693bf1486230c13c86bb182a014474487c1214e1bc424784692fd130562c8801d003612a42d985b703623052626c6bd290d09e63b68c4d2386230c13380c30eda290c9df8f390d721f0485386f104f234c42489389200538463b68a431d120e94bda4dbb83f2429a626c6b9189935b661288b72f4131363b683392ece023a461c6b711860ce4626808f291234061238c88989b230c05f876d277e356435b801d0b2212dc7f298071899318e45b97aa989b1adcbf387c1091e36ec88d852c91871adc3b688c3209a) (ReplayFast.packedGroup 6 0x2e3417784c5918a5a1a177c1b101561d4c5e192b9168208bc79d8d35178a2e349e788cf0706131430c8b9b0cba0bbc2d98b6b0e2a0c9c9398cca898b4ae45a083831786372c5b5915b29e10f1662a834283632d5c18f8bc5045e2c1c5678a8f279e0dec87588e1176206c45e186b507ee332c4b68cdf10f62e3492e8c5883632f14117928b10de21b44629621098a3cec19c959528ca16cc2db81b1078a0264b0e97150cf93cee79d87131f4943ae35f83a9045e2f14b109595096e16cc2db864901ee43aa951c6b507ee3e822d7c01d096e4882117d28b0b5e0de41d3822e9c37386c6e8422f90b608bc951931d8ebe40f46ad8db1116e6012117cb57063e216c37d8bc5279e08bc96ec75f0962356c8fcc7230fb64f4a117cb8d045e2df22d7cee30b26217c42d8ab923f204142d7944f0e4a07a40f892a32de60d840c28c16a5472df45c686fb045f16f411751f995722df45c6928b00a621b4437859329c604ac09680ef23f216e425c8715217e0724b4351f98d3647e294fc1b318bd4a2674c80c319764e0cba98012a3db2df43bb886f07522ca42e08b8ca3d744f43705123884e2d7265dc58f020a32ea88bd8071ab53a2e5f883f726263a2a883c85d072b0ccc1ca50eb978a5db45ab4f3b8d821b0c0474eef896e3f9276ac18505960d6c2084e95875259e2726c8c521912a7640982590cfe163c771885f0b0222dc54e8e4d1d2a2e4c5c28b4d17160c7cbd74e4d96ea2e0c5a58b352f262dec1bd8e4c9d2b16f412c4de9847622b2645c2f704a12a7633f88cf153a230e3a988c2953b368454e8c8b171a2dcc5c28b4d166e2e24992837b063e081c187842714aa353cab08ec307be0a8c6fc9619220d322e54e97470b1a4244a90867f0b7a2adc53b8aef16ea5e4c1194a9da34e2e4a4f6c3e917ee5582260c85f10b607dc37597c284b308bc02485911dc6160412c84c10ad6479432c8ba716ae2a3c5678b07117e2ec44628bc50d564cbc5e144c184b208bc37d84c104ce37a45d344c1845e0964024858f0b223a542608b5717362a3c5678b07171a2f0c5a086191d6a2f1433388bf153a31b2260c6fb0092160464188c90eca21b44f684c1168e29ac5558b3115c62d148f58b3c898308ec2c786fb13da0de42c88ee30b0213045ae8b53272e109c34291ed0fb62d2480590171cf201cc07885008983130483688310392322a260c6fb0b22130425d90bf160b041433485b88983160437d89ed1dc6199407884c1202e6062260c6fb13da163c2c884c10b7212ec2a380990aaa1a9434e81cb0c8a01d42959674898308ec1bc872701ee047c8e59401098218345db8bb5150e2b1c57f8eb493db16444f68667160a12ec75bc013020a16e274aca8315f62b0c5c38b7716a22e9cb5e8bab16760c7c1bd8eb507ee439c5d689cf1745357e45f8f8c84b308bc024858f0b223b8c12c8d5f23ca196446288b7170e2e545d6931d0fba3bba6afc259102608bc37d8d5f1bd323146314daf902622b446d823b1665357e40986fb16a2533418f837b18c622dc4568bac98c721a453c877c915b1f74a5f4259845e204c024810b1dc607542c785910b0209645418ac3170e2ddc5a896bd17560c7c1bd8dd107ee2914525927b11d2390c49688f101c6036c6e986b111b22e8c498865925ba30e40e24259902601242c88ee30b020964631886d06f222b43338a9d915e199c88a8de92792047c2dc48ad9dc616444098a9d0df6163c45680ad8df62cc45ae91210159318e2c08ee30b22012412c8813153a1bec45f8c6316622d748908e83015b109c0564c638b1e22fc2c08ee30b22012412c88130df622b645687dd18b70c7c37d837b084e528472383f72cee08ec7308619167122b64098ee3168e2f2cae0837d0dd20a8c5db97e11b5e5f0c334822a84b3204c54e86fb03aa479432c88bf0be65c2c12c83d397962e0c6d483d3176d096618f87dd06f6109c44e8e4714a6294452a803912da24b466f8ec32c021aac35891cf2dfe2ed2117c0490216163c2c88ee3045e15ac8f2865925160ea45d78b55174a2e645c58bb916f62a2c5818acb18da23146058bbf29660fdca6b8bf3084e005c18f837b1cc2195432b8a4501b65dc2117cee310be216c631825904ce4efc462872710da0de475b8d5f279e2d045be8b8d17721d4c5d8822f090a22b44e68b6a915b2d5c103831f115a2ad4953896913062ff41db8c5b24a9357e75b88c504ce357c74a8b4711b627345994e959d2a3ade46293bf04ce5a64875877c9d2b357c462886d06f24efc2c788c504ce3a54864875300a22efa74ac30f063e3a545db82071d6e353c4e695189d6f0f7c1f0888f16e2507c78d4e95863e109c46d97ed061e353c4e695249abf23144368379277e099c771885f10b62d5459887532d320c3c11789cd1de62d241ef922522ea263c1478e4303ee08c473642598092318c085858f0b261644771885f10b609645a78b5516622d6c1c18c7716ae0c3c6af8b4d0c322abc5738b5d14be21f443c95f907be1e9474a8b5294bf109c51f8a4b195623c468e8d13113a114c7e586570fca41e212cc0490216163c52f8aab166e2b8c59c8b3f168a0c7c1bd861918ee3adc1fb8b41168e404c93d8427148a28fc06d8e611c8632ac3f1825894bf012479d8ed50b1e445c52f8b8b177a2a2c5818acb2966))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x53da2ffc5970f7207cc0fa815113d9165e29085930f821f143e192830b2e17fc5218bc68bff1f0c3e287c1250605442ff90e3179117fe0f985ff25122ea22ffc5ff25122e3a2ffc7a30f8207d40f9944b147e32ac3e187c525061ae49448b6d0b7a2dfc7fb86490b1e45a4053d26f014d165e9448b588a4307cc0fa958903e6218cad587c30f8a1f042c9815103e60fa494187b9161201348b984b1100a14822c9c1510f821ee40f981f50b265324b5f91a52a161e8c3ee87312be221ec7998a3f1956226c34393c28b2705443dc81f30b26026c5e0459382a21f040f981f501862e3c5e38bc916da2eec5d48b590fba188c6e14305a37e0c147b0414b8296023a1e7d2c101da0d7a1e6c5330e1d0a9e5b08b8d17261e2c5c58327260107ce0f987c52ace05448fa87c10f72163c32e860502ee232c35041f38f8a559c8fa81f30b2e052c67341f38f8a559c35c81f3011e4b8427f959701861d4c5668ce883e70a9c3e2956703ea47d435c814701861d4c0f988610bfe0f34402941d1c090a9e2c782a6879b004ca028ce8854f1f14ab38ce683eb02341e7865d079e19243d18cc903ea2ea45c78e2d147e32ac0a882a7179107d66648151079e19248fa87a30d72164c0fa925b295507d60a683df1c16366c0d983cd2dc2004c2c78d0903e90f360d983df079a168466343cd8be247ec1e687a105f656d22c9d1f5079e053420d85931b370f7c1ec83d723f60a84ada45938b260f3c3248cc91b361e8c43d8a451a5642e43dc8593079e19246648d9b0f4638941c088650b7e398a712c6491e1221ec51f8cab11361f6c7124f0982a252aa712c5c30b7e45cc5bb4d9b8f46366c0a884271725366e0a88b93169a0fdc92d4cc98f8213be5d59153178d0f3e8fa814d079e382c0c48f08879f47d40a6859523f61f143e0954d09de023c95781870b2e0f3a2c9d1f5029a1f143e192c30b26382c3c78cc90c1616542cb808e999347d40a687c325860cc42d08f99198f33ac00945938d724dd4b6a44efaa9a545c27e860b02fa055403b84ef011d029e0538012898b1afc552930881235174a49401181222e340088b7d098a02440d8801123ca34d463140918b262e340088b7d0b7a2e9c0558b571b6202422c9cb8d00222df42c99687002219fc41c88bf0cce2a8612c8cc88b272f140d880c317362e345e1861901222d5c1d385931a3a535cb178a5107be2dac4d98331192a0d7c09880eb1c1642f40474593836200445c680c317362f0c30c8bb9178a02445ab8b07159e2a3c32486550cae13042da80f702063f4c6e58b6b1b82164c3f4890a8b2733cc6e09041147d130642d885f0b223b8c26084bb0b72041400990bf201e085410e877c89833b8c1d3859310be130414c81eb05460d849bc835c8983217c42d84c103ee08543be45938132025c2c98ee30b22217c0618cc703e23d9cb799505257e5f0a048cbc50362030c5cd8b8d178618642c18bb9160e2b3c5478dd1148a390cb7e404592c60b62008d719002202440a88b9b1b36106c02286131abe2e9a022cb4103622ee47128bb10e5e00446cd8423084a106c04881511736011411d822f16ae0e9c1988b8d1542404c1ef974906b92a8644b8b07159e29145ee8aa11aca150495e422f870608ba712cd9b08461094008809102a22e6c5a08383008a0ecc0d88bb9160e2b3c54786c90ed63b946d88b57174e0fdc18f86131c4a37441e28a45147e080c0fd896d132a2e342c190e101b624b4358964711ba24a44858ebd89ce49926cdc01101222d040d88bb9047621d46cd8b5707ee49544bb8cdf1a96396c1038bb10ed636c4a818dd09b3700440488151173601145a081b117722c1c5678a8f074e3b94198883910de2ec45d387270c263af496192c506be50a46cd4ebd86620544039850318f20f7c1af835d1b3703acb4293fc98f31aac11d838310fa291452588e917ba23c458089f11aca113c2268541038246a2048cb4103622ee411d838300222c1c5678a8f178a4f3c048876b233a25be6cd925481234f3c0088875178a2d040d88bb9008a12f4431810b160e2b3c5478bb10d0a1f9c3f4852316ae0cc41d380c317365f7c33f90b512de0f7c1af835d285203acb428091138f0254bd9496f8c32535c32b8907138e174a291c383063e3e92049d20f069501160d88045178a024c5d388391b621daca6c409383624e1c4bb8cdf008a2f140a88b9b002239645b5404580222dac46d8b57074e225c1f388750362042cbef867f16d610845a08bb9160e2b3c9c38327070608ec72389771c861f9c3f48981131e0ee40b0844e802306c45e19719168201145ab8d350156024c45b88c516d62f145d383270706148c324864d00222e6a022c31f178601144628ba7116e2f140d880c317361934b8c8b41071e148e5e28bb9279e34747228c30808b5c645a0833d03622ee4085886922021c9c5d894d9063e08ec4b593a708f62f0c10386ab071e12f45c684871d7a057c87080e31f2a2fe44b78c7927ee222c677849d0a460114a574ebd960e2a3c47f87b511f231bc0258ebc92d70e3c53a896b02e943ae2078fe09f4b081c9514e8d863e081c487916489cb0c7c10384e4845f0fdc18f8e8c836308bc62a81b11f4a22fc5d3974717193e961178c550ad206c262ac75f221a445c177c103286906c65be81b11a6a) (ReplayFast.packedGroup 6 0x7d65a7912106b22d32002c7c10136001415387b90f4607d40fdcf9f056207eca50833b16ba2e845a38b9306fa4f1219dd4a11d060cec89087dd063e2b2c5818a8b167e14846f7433b9d06343c2908c5b015907d63dc80050f820a9c04d87a3056207d40fdc1fb0637109c5e541fb884e07ea14fc0b1239507ee56d8a9b16262efc5ae8ba1168e50fc5c986190e6a0c7cab7842514ba108c98f80db0fbe43320fac7b90f820a9c00294a105621e8c04d81f5053e12348fd86ef0ed61ae4437833910c20de404781fb05460f7c2cb42b1951e2b3c5838bc3178a00445ab8b29279e0ac214fc7a30f721f0404d82a7000a47d40fa876b0d7241dc37a81ed03d605eca50829f151e2b3c5838bc500222d5c59482b186362e3214fc7b90f820a9c00291f50f46026c0fa86b90ed641dc37a81ed03d605eca50886f10c20de40fd83df23063d4a0fdc87b147e292c65588f1050e41c20bdc41b02f654aa0fad68d2b8207ccaf895192ac221ec0fa94b3147e03263ee922a800b0a9c04d87c10f721e8c2bf96bd03f64c8c514886f06f2494c1d59559002257c443f8a451496390c4788103000a1cd45998d0b1df61bfc13f400583f628a43dc82a710de0eac008857f0f82494caac95f10f46026cb5e887f06f229147218c1918fe1ae499183c503f21bd451f899512fe291c761927501b6034c209863f23ea10ec2cd80c90009040e59f922516d103263ed95f10f46026c43f8a4b11e216f47b0848d1492279c991927501a61f0c35c8099012a140485f87a110c20a7c17980c9067622d426881030c92049c0db869310321152002d3232be20f140fc87a324ea034c012801102be3cccad891cf1046158c2af8687056223f447289031256257421d82d3227e3004ad6819902822f942f18003000a2a7a21dc25123fe2c5445a843b2406313e0d2818a962b20243c4801322d2217c7124a2983f61f0404d857f054e1ee43d1876b2d7a494c60c95592be221fc5228a4b1c8623c463f8e7700221bae2de8f6083f71f0404d857f054e47d40af87b90f461ae451486eb189e0c748fd84570ed61c9cb5e8e7700222c540fd8d9b197e29145238a4b12da390c76188f11d065804afb91d5061e2804348972c83f72b0c5a88a8315f62e9459d8b8719f60df41fb91931e7e1f7c3f083c501b610940fd8be6989f51144304b15a4662e4256ecb5116460384ac94a298afe0a9c35c8b1514522b7437a848d189d32fe87e8f5f169d313e65f886095bb1f148fa87b90dde089c56e8809095a39e48c584d895bb006400e8add002653fc6b84a298d722c5443087b9054e21bc1d5801106f21f0404d857f2d7a1e8c848801d18ce09640fc8e1b14522d3c5cf8c4f21f928a68568f5f148a291c4b68ec31cbe28a270dcb91169a0c7c70d50918bfa11ac83b4b15854e1ae442f833723f641dc233848d162a407e80f85b2962b026c3e186b90132202c58a85fd20ee5b6c2349292a08347fc80ed72500253fb60db84549fa72eac0e18b2c9f4b29144a88e209ae305147584cfb974e2d4452e8b3a90ff57c443f4a29abee2cc22bfcce7117e47d43dc82c32202199c9a442a7854e15fc748970114523b9402983a723ea03bc437812f030235c2514c7c101365af42bf83310f721e8c7ef8cfb18323f7c7d28fd316de2ef45d58b2d14521074ac04fd3861e4ef4a378b1a9f4b2ccc5a28b3b16721074a088b1699f72f0c5d38b6b16521074a088b9a8aff0a9c3e186b92e6a21842bf92c319f63b8c7b3c6b9043a5cec80b950104a133ee40588090f12004c21c83d499cf22fc6af8439086e33ea2bfc6b92e6a0a9c2bf95e910ce1f0c04d86b910c20b0c5768ce71e1222c445787a1036650122bfc6b90afe3f5c7844f61ac722d7a784cee310c1339e35c886110161e241288ee3043a07da4edc80b0cd515fe1538db110de0de435c973519ce0a9c430858101361f0c3e087b90afe3c2420d804f0f465e04270847b2d7a276c7a085a901a60d8c1ef940f10f629145258e4311e231fc2e08b1b1652310458b4f4197222e145b08b1f28222e1a4edd6bd137e25f45fe8a4513b621e45144f098f721f0c153857f0d725cd4673804f10c23c24434901d22353c2635c973519ce0a9c43088b510161e24bc082511c4b07dc771457f8afe15247db943a99cf0e9c67342a78d720a9c3e192c319925fba6e1c7351401332619886b9054608742cbcf532a025eca153c7c1013647d43dc87a32a323324393876b0eda57040f981f52d7a148475d85970c32425c1534cc9ae0233244374d9ba1222cda684c64d1731339eaf4886e99930de4a8c95c103e607d429082a70c322e6c59c87350b2d0a9eb3b82a68b2f2e6c59c8b630fba5572290d4b3171507d643c8d0f148a292c72188f1270e1f745b48c41167d07ce5de8a291c8a084a04dc15103e607d42cb809a89df481cb0a41f58a421ee40f981f50f4613bc2cb8ce70d723d0c94d8cc91611339e0a88bbb17822f245b68ba90fba2fd45288cdf1c5a2e3a664c48d2bb527b6bc28bac8b2f14840fa87c50b2d13be3e081f309dd165e2c786b90b2613fc7a084b72b6a587467445938d723d0c7f692988a4307cc29085972b521f040f981510f72164c2ffc8cf191d165e290859302a21f043dc81f303ea165c4f685ff2d9127b60a889ed198f233c81e49ed82a2)) (q (ReplayFast.packedGroup 6 0x594405585bd16d61dc45af4c2596d21aac5398aeb1566454c599965116d6099c4648b6f1a6a4cbc5a445ef81862d8c5b085ef16de186487384bd16d22d9c3558aeb15663a346368b65184a21b445e8b6b25b653c43948dff148a291c525848117ba3b0c4788d1b166656c418787e10fbe0e0c11d8ddf190e3592746d0e71d1a2d9445f93c710d13a362f790e716c22d9c7468c25969250646124e8d874e4e722f7cb6721ce457c5a48b6101862d8c5b485831d1a2d941338fcf0bdd457e5b080c316c62da45b3858321ce3a345b288b71a6a4e72746c8b70d5621a4779877707be2ccc746973f1691439e5b090e716be16f42e28b65163636c445f915ea1cf2d7c5b08b6716d2171458d826716de22f466a886d0ee60de41d38b33169257c499190e6a2d3454c5b2971922cb2d7c2de8b60a2a72da48a98b6f22b723148f2515390ea12545b783a918da3a649d6470590aa1c141b951418ede094a897c38f063e109c9f24fcf96d619fc19e8b6909a63e045b8971916660e3c9918dae9f032d845b18583067a22dc47587a32ffe2d9c7e78b330e6a1aac2724c2596d22dac3648b6f25b64eb41fb8bf30dd256fc5228a4714962ccc474896d17ba3b0c4789141184a2d94b8c8cfb07ee0cf43948a7315d62acc58d83911f8e44bc99184251f02386c7ac8be4984b22fc612514196d22dbc5b58bf3148a23a45af8dd316c1446e8ec8bf08913080480f8488a1fb1dd4785447782a21eec3f98d790c7a3c6c31d84771de5438e3ee8eec9c031d4cb988e010de143362a182db120d42f639f87a9040a43da85acec311e228048e3941689bb346c027875f096213748e6900282672dac5a485c116365c6469a83a701560f247e6872716d2030c5b38b630d56160c30790b5116e2dbc6ff848709022d8c5b380ab0e4e2ccc69a8b6b14e62bac55990b5116e2dbc96d8c35259e29145238a3f11d23b0c4ca8d0d160256c42f381fd0fbe1f8427589af00c6002c09988e6a16b53745b850afa15e4f045b250af8c9a50645b850ad84423c6a84ac669020a34da607d2672bfa303a848c7a907e608248c68bfaa06f0e4c5eb8ce117e540ae19280db068d407e429885706ed3f5633588b29ec3251c1214f599a761b6c36c82012f991c4e38992d89e8f375c6004f3f891616a2799c8b711613c4e1c193ae9df75a9ca9b430387360c0a775c0612e2d318e1338c629d1719fcb30496f86f625ba277c87509dd38e6a158b689c4b0c7c9714cdd86f6337270dc6ab2d9d27ee35589fa9c2f0e3c79f494186f62502421c6ab108521ce26588729c1f164480f44c59006131232cc01d0cb137be1c892e89bc705448714d9b8b223d1a6b8d6892cf533ee3949630997f3bac8fd4c5b8b223f5258ad1c51c2d056e3948e0e82ab200c71c414982a240da047c149011d053e0a7808e81d303a404740eb81d6023a079c155011d033e067808e818b031404740c18182023a065c0cb011d02be057808e8037006c07941598036056200cc01902b52b7600c815882bb00640ae410980320422514cb1f1642404c59649899672186459b4933a3ea5f0a43fc5b90b6e19ec33c90be88770e1407094ec86732f6443287391681044606a87c523ea1f0c3e087b90f462f0c5e38bbd0e622e441c388650b7e171c2e18a35145a28e45d58b2d17023b0c6558bfd11e204445a296452c9a15fc20d94790672541a088d56316b604440c2887f0cce10ea43fc80b1012007a21dc8b50836378407b8d8d217e16d20c2cbcb2c9a0c6c44e411183960134ab18669020a16e409384a901d20614321843b022115feb2687db1eb222c433388d286730f7c3ed87c123ea03545e3838701362e7c5c885830f722f0c5de87310d7215fc6e58ee3202e3d9c10e94f3067115fe2bf8bbc8f23087477146efae763b8a19cc3df145a2ff43e087c50f861ae42bf8c37086e0ce4084942f011e47ec10b8e0b0546190c4c4836316b515fe5168bfd146a30f45b792911bfa1c1c38183688877382c047428797422e4c30c8f1282f731ac44e40d5800a1db43e08a4302f60354aad41f5aeea24ca06ac7c1013605ecb5e80050eda290c15387b90f464c4c73b84bd01aa2b74815931315ba09548f691d7197e291c5258ec311e217045538c2b1e260c7ca76931f01b623546f1830d0d225a0a06ac0050eda290c3d187c101360a9c0bd8e77182a4c4cb5e825517162d345c28abb163e386c5c38f5f063e070ca768a3f1496035447887911bc62d8446a90af0b2d05ee002876d14860954153809b23ea1f043dc87a30d721b246d8886f06f22aa421d885f1dc6075410b857f03ea1bbc151817b2f8e0a1a377c1f526465464af8887b1d16291451f8a4b12da390c65588f114ca4754227844d041a24ec94b457f96b62ef4b268b2d06360c7caab889d046231ac0fb83e105462dba21dc0050eda36c43e087b910de2aa452182a7087630542cb95190afe2dbc1098b5b2d822cb22bfc2a7000a1db4521843b182a165c9918db110de2aa41bc87a30afd165e8fd8d768aff5464af89094887700143b68db10f821ee44378aa906f2026c52182a70f861e8c35c843b0dea07e42cb81f50afe35da2cbcb5b17220c6c13b831f227515fe18e8e8a83eb448c0fa443b8926006c23385b3228216da209cb4f11b62d8a1acc01116510cee59c93411731) (q (ReplayFast.packedGroup 6 0xde433f810b063e357c5e58bbf15b62c4c5c18b472ec20fdca51830f12ee25ec72184250846352c61e898f2ed2097422a890702d23b3a6afcd1d14a6390c6934c63858621b41bc806b18c6339eae088db117f02b45aa48018c3e23fa161c56f117e36c43b58c8f1d1a339c6af80d50d720b0c9bd88008dcb16cc37293c89b1b06dc3524aa18fc24f9a400c66b0026025cb4b46ed85f6561a2b7d183117e199c43686ed1002025c2b78d8d28c6047c0e648018dda199c6d888bf10025f3c45994ff278d20068c18ff3035e357a376c8bf230636c440086671542203c40698030dda004a550c8bf230636c4400886d0cce19fc3be83a51541200633388010ffe20c400986a5034a3e328cec8870975464e3d29206a31b2e648b28b8aa30722fc77b5169916222bc21b866aa2cb18646794a79801a29e28afca271fae488a8a9cb2101c22e12897c23b114942be5a98b570f4a42bc90351178b8a2d32873cb4f04fe42c62e18b4aa15f292c4788b5718822cc27a3cf471d39363e5bc8b3522362d2a00fc4a9095a01349a5812b025a03ac0e482151b1e007a7e7c0cb018a04aa728c42b1ca11e163c2887c879722f41e5925f20813e261b389bc9f0315e49ae4f6f8c3e3e22791c31f19da424a760d773147d38364608f0f0cd622ba4c9c3fb113a398452c816d132536be9f190b09b4b36246db4d6f97b616da177cbdb0b6e16cc08282ef2f312f6e42d8bdb1dc500fe25b84b9007d304660881a915b93046b0f81a902b12fde60887e71edd297e1c08a1f863e49b221dc427143d0c6632b842b113d0b3e1fb90128267231481e406b96c201ac099875f16be490c5fb8b6b00d604cc3b08b33061e0e0c5b0875f16be1d4c5b384850e4e3834a8c831916de231477983df089a263c47482cf0dba1b64a9287a327350b3e7068b712a3201ac099876116660e0c5fb8b6b061e2d843af8b5f0ea62d9c242831916de231477983df089a262c6558d131dda263c721897d059e2bac559885310aa16a49368d270b8a369218cce0d2a322dc433f8bf716d601ac099876116660c3c1c18b610ebe2d7c3a98b67090a1c9c1678aeb156653c46ff92db148a291c51f8a4b10aa4d147218ec3195623c49368d6f24723f2c2e28f12826704cc167806b14be2dbc6d78b712a3210ec35b8319096245cc88b87230fb63b8c68787a32fb90c66099831888772c6c5fb8b61059e01ac96d843b169213747604daf82662c6c5b08db128dd297e437813317ee01ac9df8a5f0962400c027826f184b1afc644413382660dec6128b6f063e01ac9458869116e2dc4a8c8daf1d673f0c96e4daf984a2dbc52fd3bf14bd30965fb8b6b184a2d9c3748b3307523ec40354c2580d61adc18f833d059e57c41bd83c503f21bcc3d182cf17ee0cf4af8887d149623c45238ec316c255bc071831f06f60f1403586b716d629cc5758ab31d322ccc1018eb51b5e0c3c70b8b7116ca377c211911110724c745af4bf7859e01ac5398aeb15661d641338b6f17ee041c7468b4919aa56f45b88b1b1d323ad45994bf784ce2dbc0358bf72ef62d225fbc06b184a2c6c5b3826716de0b3c1178bf69d231d6464b4e0dac1a01aa6d7c2cf00d629cc5758ab3045e3ad45b38b71117e323a167c2cf16c12fde9458b3290731d3450042cf859e183c5b18bf700d61c4e35f85ef8ebe163c88b42cf80d62d94167875f277e2dbc30c827f16c50b3e03582cf16ca18342f7970516de18645b1858f0cba55942d984b70e264a6c7a145ef80d60b3c5b293bf18b62dbc94d861916c61afc7a142cf80d617bc3af875316ce1d645b5876116ca18345998b490dd22dbc4628ef31e2e5f5c1678e0d17f117be5a48b6514e62bac5598db1277e2dc45b7861916c634bc07b951906f63acc35a427f8962583a035c5ef16c2030c5b188390ed601ac30c860f16de2d944628d8080d72d840358b1b28de01ac58d8daf0bde20e43b58b691b622dc43ee827f2a323bb41c28a531c862f746368cb3166531b639a834d986221544f8427f98da01ae6d79169166620e42f7876b16d201ac6d88b71190e04ce0558b4880d701ac6d7916916660c3c41c85ef07061dac0618b6316d22d94326868901562dc45a48f8116de57e4af8834c80d720e42f78daf102645a459983830ed62d840618b630b0601ac5b280ab02664c8c7e78b6f2be209fc1e286a903f20014379406b907217bc6d7916916660e0c5b4823b0e6a1dac6d88b710fba347403588ac9b5f17bc41c876b01862d8c5b08b6b04ce42bc5b786191b5e50645b880ab19a136be5b08b1b28de4f0441cc83914bf45945b248398632454c59983830cfe17bc5b48e8d16d620e45a48259264636bc5b88e911aed20e618c9153166617bc7468b6b061e0e0c5b4823b16be1cec085867f01862d8c5b08a7315d62acc69a8839118a2dc4a8c8b6f0fba22b452f90cb1e460cac194930524b223ec24f88d698db17bc7468b6b16362da45a49281118a22fc63695f116dd3a363b28c82990f1f748974c6d96e254643ee817a984b2d842e08b650b8a4f045af45ef984a2c6c06185ef16e22da45b08b630b062d9c355946f0b8a2d7c6368b492646243c4b48ddd28fe54943bb95f1277e2dba636cd1b27822cccb288b6a984b030c2f78b7116c22d8c2c18b6916ce1aac6128b650c9a45a49d18b331692) (ReplayFast.packedGroup 6 0x8c44b8456f8ade4db45ac46e587d21a9e046806a8adf0eac2b78b19157248d22b7c3ab0ade1a6c7e68b4a8d37445c58c456f969a2c648b88b5507562c647418b3116a61cbc11d8a6f155e21bc436877116ae0c3cb288b5d02a215bc45b8b4f16a22d6c61a8d610f4a291c5258205010642d220bcd29264902b65aa8b31112e2d5c39a80ac84bb17041ac41ed97962edc4e28bc4823f4b0c166401b803634d446283a700220b0c0f68e992e123aec02980c304ba01aca8c95c103e6035435c869b023e105c10e8225110601dc27a86a70fb61f743ce8b3f07ce0a3cb0b46a783e63bb452c88f107ce39846208988882f004400d8d35118a07b474c97091d76030c12e806b05865464ae081f301aa105c1d386b90d360d7437b929b2a662f7c23395d10b661994408441787be105c11290d5058254cc3ce87db1cc226244d485208d37217c2c88ee3043a0d74a82919884bb5c2474c82c306621ae46bb8ee3043a0a8c7b3900f126620420f6c01b03da097405582c30d36201c4028715160a004a34dc6bf096b372c77182a3189a405a12ec1ed011a006c19880ab0e4e34d446283a70022042c161877d2e1609ec8cd842704ba12d45d7963b2fa20f7ca04951d09833b8c7f480ea896b023405587270022120c24287a50a424d146ff86490d5213046e5427b97962edc5df845d17421aac109c6191bfd07b600d80ab0e4e34d44628011058601ac0f680c32e160c9c1098bcb176e2e0c5df8ba10f4a12d2109c06b058607b400d8d35118a0e9c055877d064e5c2c06187270022042c8cd842104ba0f9c10997d10fba2ebc5658a8b16062e648c68521090a1e9435786ad147e535c8f58cab12fe451212ec8c5176a302c5cf421388420f9cbe887dd175e148499c41ed80d6006c69a88c5015600441618761042607b442d8f3a84272f2c5db9641168d07b600d80ab1a6a0e9c3b08053118a01ac39380110cfe07b41c18b3d166a29ac5718aab168a2cdcb74919328da12149989337148a066c3f187e511d22f944ee94150db107b63b0806b118a004416181ed2be62ed480c8213131d07b60f6830f168a464c52282139c86084a0f6d519021619fc0f683e707ca2b5c58782131c86263c52984531a2646fc536907884270c9c91c903b046203dc7de811f025a1a6c0e4827b0b7107b6226898f131a262c7218cdf130232ac8c98ad7161e0c9c81d86e51e49006e008810b058619fc12c801b03da1c9c10988c510da46ac8f2837904ba0f4c03593232a321a9c5988aaf15ce0c3c66589811de60f7c55683b9131e262c7218cab1a4e1b969368bf51a263512353d18700d50f4e46289cc84bb2314436837923ca0b0c5db8b8316ba2d1c1038b931b52260c12e90f713f232f4bf6923684bb0b0c18f8b1315362b6c46287a30f521e9cb58806b2a320f844458e3d0c661abc356947d1741084e0f6801b00220b0c12e87610be6084c1e9449faf922fc2109c01b058607b412e87610be619fc12c831f06f6109c665801b03da09743b082c30cfe096410984270be61c9c66f849f0b6616d424e868f01ee04146f0897b187a1de444186c50966004c15095d10f421e8c3ed8bf12da5127e161837b1a960c7c6488cdf084e00443248d1d14a629647248e43093e23c401c8bf31c6a2ebc6e896fd002e167cb85449f97ba390c5da8bbd147612742db80f706363782109c01b058607b412e87610be6004403586a717962ed454b8b0f17022ef4109897314a62944250849f1c862f744c0957d1ac51a9e00d82c303da09743b085f30cfe0964af8806b00225464353837b0d2e1e945d7963b01865f445c446a7976e2e0cbe4919284bb006c00882c304ba01aca8c952f0d4e2edc5ae951f168d1a9e46d90ae84bb07b400d877d0cfe096479d805304ba1b94436811f020a3a0caca944f10c212dcb018725063a192435346e58dca0976161867f04b2006c0f6877d1e7609740088bb716ba27163748b468dcb19fc12c801b03da1df479d83792b2a218425b831d0b6616dc3248669289e1c94353c2311c9109765e58b5b2b2a12dc2d985b70c9203dcbb641ed803619fc12c82c3277e21bc52181ed04ba2f2c0fd965284bb0b0c33f825900364efc4378011148607b412e86a706f21b940fd91e68dcb120c37281fb16a91b9612e8697863e1a5a353c379176e2d4c5da954b0d2f109c8c88bf084bb07ec2f986a70f4a554459e8c87175d07ee62d86bf2b2907b61bc801100d64c8ca8c952f2be207b490387a52ad107b65258cdf11e2332c838401b80363a640fd86b718b619fc12c85fd18ce07b443041fba77e0b0c06181fb0f461ae49f4401b9d32014c33f82590022006c4628867023e03dc12e40ad96aa3a0c056425d85861d4c353867f04b235dc18e825d0d2e2d7212ec2c3018609745a38ba117260fdc1bd861910fa44ccbb046a78636528234bcb5516623a0c6f4425d8186109c4e28989190e148208fcd850b69006e3a987271d32014c33f8259058621b41bc811f1a5e16d42db94a90cca1a3c69684bb003a097400d81cb0d2e1a9c37b8c2305962254acd86e48d4f1e8c67281fa8037049c353818700351b96673806a84bb15f429280751845047e436867f04b2047c12e86490dc922fe2a385b284bb21b41bc87530e4e3a6416188bf0586004474c87270ea603dc4368c631c9a)))) (q (q (ReplayFast.packedGroup 6 0x1b8c214890711f64f3c282442984721fa42148f208dc71ebc37195ce8a0b06fc1fd8784846b1174b858093018619fc25e8ebb046a52cc59f8b9915162c0c5658baf0e82195c32a87a51cae29145238a3f12fa3b0c4ca8e1514021f944838be5136a159c2438505284a60846f4423588ba024c3ee8483167a1cd42138383047622744568a5310aa2f7411a4ebb88ba594c0494e5789061e94a5988789cab21e4727d7d5147e26542f387a510f228fc6558a4512fa226c44f91c10fc606645f289ab1bd2141c24084ea9bd34df42d480b31a7536a6a3497911abe1934bba84831731357e5cd864d174d354e12e8ba693db4c8cb25445d88ba010c1d58fcc93131dac372c005050f1ae414341f386ea043c2d440438ed606b47e2876b03e61ae422e8fdf009e024c2588723209a010c2dc82310fb603dc94244e58ae6124427041f38d7200143b586f30de2089410e84e5092201dc24680f103e64b0c0478d1083e711740d686b9000a1dac37884e5009e07cc3cd85550a96137a272c0c32496598a0f9c06b0186024c14781f307ce13949c38b8d1736357c4bb44e587ce585c59f89890fba370222ecee508ba06b435c876b2202233c61184b1212a53e222ec6b90ed6001406182878de61bc454c8491091a15420d6c76b035a0a1c1bbc6b9214e1f0454c86f12fca1e7a143c1ad21de1b920d6c76b017e458405f81358ed6032e35c90a70f8234c4378924b0922123404c83530aa1024e0658bad026a024c5c981ad1dca42ea0d6cb47035a2f1409a80930ed60a1c18786b908ba1bcc0fc86f1091a12440658b5d2fd60e3c035980d07c254646a74287812604d40d6845d01960ddc5ae8bcb0ed61ae437981f91bd20a1a1bbc135012606b435c876b08ba1bc4248837707925cdcae0445d819604d404981ad000a1f0466341ad812606b45ae81350ed602ac1bbc0cb2ad906b61338bcb012604d406583f713da3744522975d165e0c7c75d4093968e11745ae838f168e2edc22e8b5d035a2e4c061943f0196024c5e58267178a2efc355872f040e394c18f823b06ee13944a5826313fa205c4f84093975a030c72b8b93177e1cbc5898a9b15b6024a0f6c1ed1869024e103838f07ee374488d83c5148a1ec4192832312da024c95341ad968e2edc22e8b5d019606b41338bcb13da08ba0d6c6bf178a11745ae8b47071e04d43af8bb7040e032c2588d5b0e46488c402956d0462416cbdc8105129a16e46a5929f035a2ad4758806a88bb04d422e83c909ba099cbbd8bca96034e9494d445d819604d45db8bbf0d562d1c11d838308ba55b2572d01307be0b3222ec3a701865f7c05f943f114a01aa0f6d45f148906e61f4806a826b2e4c5c191a3019704d45e288c91aa606e45ae80c3287e04d45e28bbf01962d1c7468bb708ba081c3558e55229506e65c98135178a23240658b831a6a544a09ac8130196006ca9380cb9fd223245e28ff3176e23145e587a501962efc5a3872f097a19fc54d81351866351c5238a1515ca4ec209ac0cb177e3fcc7f488c9118a07b45ae8adb15362c4c5a3867f097a2edc5e58bc5026a0cc43d2872f0d56343458086d903f206e443d83df06ba0eee1d382cc83732d1c5e2830f17961e945df872f16262a6c56d8a4714963b0c4788da910522b943f0850b0ace26d44db890711fa06e41fd81fd8706115209ac30f0f4a1cbc355806b07ce481c72795bf148a291c51f87df11d23b0c4bf8d0d16021b6441481fd0a16159c4da89b712aa241c47e8291083e04d41dd4fe990d21dc47f98fe916ba4adc0658b47177e2edc5e28d35165e030c5c98383061e2f2c3d2872f0d562c4c56d8ba1287e1864bcb8dff263e2914525848709020cac47488f1238e42ca0d5c1ab15b93fa60658ff310d21dc40f683d301860cf47f44ff38ed621a43b580cb118a23245e586b9000a1bcc06181f92b820a1c5ae8ea1843a5fba065c0cb1d4231dc3af93bf03d93a8663b8b5d19930f2426e40cb968e31dc5e2830f0d7e1d7c9df8bcb11c20de40658b5d1d421e8c3e193bd00d64b0c1988cc91ece1e249164ea18ebe1bcc10e84b12441032e3af93bf17960fdc4708379168e31dc5e2830f0d7e032c18f806b2a324ef47508d4e819731dc35f875f277e2f2c5a3837d067a07b447083ab172602345d082870c3207e4ab786f30dea034cbf091f5091a48840e5859709a2032c09345518f361e7c2a885009d9f4f04434876b0ebe01ac1618ecf1fd350fcc0d4f8da01e20427b3c3d52c325ecc17b871e9e770f4c0358ecf91b602b275dce8d0ed6335475d80ab16b93aee3b58cd5175a099c1bd83f7006607e4bc283c49c7b31040354de98bfe030a6d4ce151789361607580d09ac31adc8ef4c5f8e3a12e42da88b5035e317a1b6c30f083a0c9c1b68e43131e4064a068baa955b216c771871d155a1c7a3eac33105861f547154d5f99be404a6a2c10d28c134b6b268bbc99cf2b2c5818a8b084e148a443c5910b6616dc33488868b5f1d4c2d743958ec2163c35f97531b123b2400987f12b6d055e35f8f4325360e5427f84b702ae5952631c7f10f3503b607680d094d3039c0038a68989b1f8c32a8cac98471d7c6ad885b18a9302e566933f10951f563a997f0811301d43ea8088960b4434082979b0b652ab61259450938b22bc458843723fd25ce335901c9267) (ReplayFast.packedGroup 6 0x21658a88cf144d000e2ed808502ce2f240018d4b07da0c84859834505be2d1c85b920b004e0abc0d88cdf198a3f6c43e4003810a176c0b38bc9067a09541a480bd2a46000a05ec34904aa02140b382df004e06c44c08cdf07da0c845d68c9f198a21f415c851511ca378c49589bd033202f400381d92c0d0d2604281670bb62f246a58cdf07da0cf443e95231efd066666f83ed10fa0b7c4c08c0129ce07641a4416799be33141f6887d0a2a0b7c15c8027055e06c44c0832108423004a7381d902ce240c5028199137a0d262ef80bc83330ae43d940bd85be337c66282b907da21f428a81b1004e240c4ae88e5125626041909147017a05040408199224d000e19081b105be009c66f83ed10fa331428a8de3137a0ae4481895d0cfe26046a583450b3e18bc1a485df0006451a1a4c2df19be331415c83ed10fa145401381b118f6200216fcd4b06420fb41a48cdf10fa16946a583ed179a0e042ed8b8e855f337c0d885db05be2a4c0428813171e3eb44aa892526062f2464883ed10fa33144c08d4b064201fc21783490b3e036c1de89bd055e0ee216fcc9119be02144098cc50f4a45f41f6887d13020e642188b9300fe10bc0b395c905be076481c8958885f009c66f8cc50f4a0fb443e851522fa06c44c0832111ca240c6f1892b127e25744de820d05be02f421744318732009c66f8cc50f4a0fb443e851522fa06c44c08d4b06424c0c7d68903124a255449f82df077a0d141cb820d000e10be0ec9608877b337c98183ed10fa33144c083210b3e036c4de8141033228a21ccccdf07da021443e8cc50a2a45f40d889811a960c8419e8bcd06920e64012817111ca240c495891912ba29a42cf80db137a28a4a9182af885e10c415783bc94533004a738a29055d324666f83ed0bb60214409887d198a14548be81b11302352c19085d52026187c7628b9314f62aec472890311fe24644ae807f18f62f341a4839914d131ee66f83ed10fa187c6628515036226041908e9d221d02160d889811a96337c1f683210766054471d8cc510fa145488b8393192231ec1a28f7f05722394481892b127e257488d82df016644cc0a090130bbe26f404295ff159144ce040841f224f44fc600511b9736404c5c642df87da0c841dc95c905be44fa88bc5db19be0fb443e81511d89443e6f189bca1df2e343d28b889c7738ec66f8cc50f461fcc8774e3b99be0fb443e8cc50a2a38ec33f81510bb606c44c08d4b06423b141c98dd919220d147bf82b90b3e18bc47f8abb1d3943fe5c48619172d2f9e5698a9317cd43be4c08321137a107435490ff18013b5e35c95749d3b177c84581d92b9138ee43a81511c75378e15c944d0109176e6f1806d19be0fb42ed8ba120262e4a2edcde319be21d416185da9bc701b46f145538aa64a7a71dccdf0bb528a60408140934f0de47e645dbad7a3a72036c98119be0c845f884211ba21e8c60094e7051e176c4d386c900da318c5c580c30d562b145c2406d9a96337c1f6832100da373c8098a290186318e35f8c629453352c66f83ed10ea3b5c5ca84951451269e2ed881319be37444c0842129ce059c5f88515064245ac0d88d4b134e324449b49a78bb60de41c78e3b134e2cf271dc5db06f238ea75dd261221d176e66f8dd113021084a73816717e21454600832122d606c46a583ed1d760094059890311fe23ec49f895d122e24948778bf30bb62f341c880e722ca167c0a08081055e26f22edc1d90bb60832877cb8d1b9e0d622edcdd102ce108419e83b304aa588482c913f131602043f28cab0282176c6e44ebb868a0d241c78391004e07641ac890317e63aea0d8c1b115e52b162ef89bc8363337c74e86230c322bec57b977f21de2c2c061911701c22b7c0d88aff1d1a3a6446d41b19a96337c0d88ae306fa2b120d8c495232606c288bc0a1128143be6a583ed064243bc2cf95e2a1df43bc19083ed0c32352c88b80db2bc5445e19089bd19be331403d807900aa260488b892912b2050415795c8a22f0c844de80571a960fb449e808507022f32042c6cf010943be66f86192efe331403d807900aa26046a583ed06420e5c21683451802539c06d859f028226f44958c7d055d435630f8ce2a19701d4038864491eb23d447b892511fa142428990bba4ca16a26f1c1510126030c3b08de2a16b47ec1ed50b381262d1c1cb8bc8a0f3217c9738ee2a0e3116c275501d994a20a2807c45b09153fcea848bc89fd3129429c853f0bc53c86357832d121d3aee49f820c9b671f046468d81005a222c91d876f1b6530ee42e831d1875395eab9888a9c9f23fc47c96d09bd30074363855089cf1ab409e90431a76139c5f2423588ba08d4467903d1a6a5c2ca348cc98b824d6a299d34329e108d622e8cc90cfe117425e809301865c2c11a8de91c9e226c5298a5114aa2f7466f89b31d86395c54b8ad7161e2d145da8b9f177a5294b69830f1c2a10a441387a70f5214cc2b389b5136e241c47e861b026e325272bd30524b2395c57f8b97175e2cf454395f3303a186439a90cb104e449c2f14e4fae1634b43ee982129662cfc5cc8a8b16062b2c5d787a51c9e395a6f4d70b0126030c0088b9b17861864b17806b059a0f7ca6b423588ba5c2c04980c3046a2b3c5478b0716822ec41ac8b9b17862ee439796d90d560e6c32b86550c32)) (q (ReplayFast.packedGroup 6 0x2bec44b977f0c26028c05080a50d26192445a841b0f6621ac4148a15143a337c4788c3508a6269c57f486b8f4a2bfc772914915bd20960198b0700f201ec02b807d00aa01640218b110e6a028c05080a5131e278c50b88270fb61f74589977f05862bec30986930c9222d420d838308a5112e0198b0700f201ec02b807d00aa01640218b110e6a028c052844b142e291441387dd16265dfc1618d1f15f5112e0198b0700f201ec02b807d00aa01640218b110e6a2544225464187ee53922fdcb07014602947b28828889701e403d805700fa015402c80431622028c04f837d2d5900ce1c1803329ca38d41f38aeb084e0f2c589403380f201ec02b807d00aa01640218b110146027c4c7895108961cbc57f803303f208ec130444b92a201e403d805700fa015402c804316220d5e051809f2d5906c62e38af280ff42543fd917280d303bca60965880870d5c35f804316160e740348aff00fe2c1c3dc90d303f219043a782df15dd01fe05180a50e9617ec56481f9146a1bcc7618f2a80d3010c585807f161e028c052809d0e8a28d47618069123a2c1a034c0a300862c2c1ce809f0e8a0d5c435809c808701fc0d88b0f014601f403d807900b20154052805700862becbbd8b07089601a414187a51052285466f9193186a2bac0468af680d3010c03f8b0f0362095403487b38f662bba034d77b00d1112e03f8b0f03625dec58382550e821d3457f8aef00d30f2402788f2808706c41ab8255058631dc5838d0300d21d043a68aff00862bba034cc77160e0b0c58980690863109c71a41b180fe2c3c051807d00f601e402c8055014a015c0d88b0708620a0c3d2874110522b9c0d88b0700ae016403c807b00fa015421882830e82285c4a8837d211110c621881b1160e256403f8b0f15ce0d5c35f80a3014a112c37987db0f462094be28a14889725641ab86bf0de6026cb4f87a088630d5c35f8255159a10c4732871e886325641ab86bf1f4d06c60d883570d7e095464b8acd1cc90e5e1cb912c83631fc4573807f161e0d5c35f807d00f601e402c805500ae25541418a2713d606c42188a0483630f7c05180a1129a33bc0d8899115d63cb420d838f0895289e02b805900f201ec03e805506ae2554141807f161e130c64b8c6108de08c48fd8a0515d6000c4a649eb80ae016403c807b00fa01541ab895505061fc4573807f161e1afc4f58231140a25340d88aeb07b631843cd8f97029a5a7a502c2070146027c1c7826093d70d5c64b495983f201fc5878ae7014602841fb838f08aa59c44c749558f72318a2fdc74b0bf62b22320c8650bf7326c885407f92aa2bfc35f83570f821bc4853807f29824e7c2fd80cb080e34642938f1b0c82061c83c8e2a8197429c2fd87c10de234c406595328bf717ec74d407f84aa0d5c4aa8aff12b2360435f87c10de2429c5738377153217540a88fb30f361e7cbbf87f1100e146c03f88d100262bac3198663197e35a4a6149599b02099c45b845d118525561ab89591616340c4ac8b0b12aa2c1c3a080a30142281405f97a315d62bec034845329ca10841ef89eb2efd01a61ab86bf0146027c4c7899112a23b0c03449eb817e2bac05180a1014a27ac3d18829143a23c420e845293d702fc57580a1014a224c446860d116e024c32684210d2627ac71a4a0586ae255458387410d921afc12a80a3014a2b9cb81894d19de25446a58991142e2ad4a728829239e2bac1ef87a30fb65e24449871d0f323074bd8495987162554583874106ae1afc051809f10ca28d47618cef00d3473c034826892ab099c5858745073a0d5c051809f10ca21ae51a8cef04d210c61188c96877b1e6c4248fd105d20c5a1abc38300ae016403c807b00fa015421882830e4e028c05080a506ae2c2c3ac875f160e2bbc1de886b161e1e943d982c3012620a450e88f1084e114a435d7a30f650ef612a835716161d7c5778759160e015c02c807900f601f402a843105061c9c35f970312a2285c1de8b0f0f66167405180a5239e20a43ed87a30f365f5c400c2c11e351ece57d85bd15e516764628ef2877b028c052891c86af0ef451a8cef06ad0ef602b805900f201ec03e8055086244b4141435780ae016403c807b00fa015421882830e4e0954051809f2e0609a4885823103f20d5c2ce836307be0ef4577875b160e2f5c69094e48b3b217c94d849f8d7e127a1abc0a3013e1c9c134823108620954b8186bf06ae217c94d849f896e1c942d994550b6d0d5e393910b03f2028c04f8269046210c412a9703093e0d5c35f8fbd18523b8c1de925103ee2bbc57994050b7e425457d449f8e4e442c0fc80a3013e09a4118843104aa5c0c35f835d1f7a218c35f8af30b5a170c2df811d15de2bec88690952c363b8a218c75316161d54217caef077b170c5794399965e024c2ce8bc886931ae47a642df8d7e431a15cc29b07b509ee5c980931fe506661d1891082cf059c30f861d1205059e43e887907f61ebc48140bd81aa1bca049c0bd2f42024a05ec16701261db405e4167812609ec3b08aa9012609ec3b0819905be0ae40b38bc485bf231443542b997962edc3d2809304f62e0c95c849f16b909ee0b38bc504f621b45c98b8301260ea4a89427b976e2e0c5df872d01862e4c0cc88c504f506665d6809317265e848d3416781261dcc05ecaa910dd) (q (ReplayFast.packedGroup 6 0x1da03ecb9b04ce2e7203dc9af09d501e603c8bf321fd01e675f887880b31bd42338c6680af1d8435f88032ea61c7c12386bf10063b8c8ff8c5e80ab47fca4040438f4a2e8a019c043161600cc57180a100aa0e941d48ae715be015c5878af301c225048a48aeb07a62bea02bc03315c6010c5858055074a2b9c18f83a915be0de41fb8641131e25b46e78af280ab015457d8af300ae16f4577405780862c2c0198f3915c501560528043161601e403d805700fa015402c80a3162200cc57182c3118a23245898b0f160e3de42418282814b010c4368b0a81472bcc0528043161600cc57181b115f61d846598ae701462c3c44b80a1085e186457b8d2f011a03dca8c843186f63892217c043161600cc571876119662b9c0518b0f251649f456f41b1814a028c587803315c6010c5858761014232cc573842706f60fdc3c2862315e5028e0198ae300862c2c7d880a500662b8c0218b0b0ec2028c0508379074a0ea45738427063e114c4c78e4324aa0dc411880f7277e32042b28afa814b00cc571804316161d8458980a5200a2c3a052cb1300862c2c1618afb2efe184c0528043161600cc5718379074a2b9c7208640814b010c58580331f622b8a021c05700b201e403d807d00aa010c14180a50e862bbc3958b0303622bec258872700662b8c17796cc836310bc587805700b201e403d807d00aa010c14180a50e862bbc39e8b070af21c9c1c380a3036210c458988c111e6211c57587a3277910c602b805900f201ec03e805500860a0c052872b16061d0c577886b04620e1c2188427131e262c7218cab06ea347407b8d38885f015c02c807900f601f402a8043050602943a18aef0e7a2c1c2bc8727118e41540d8c05700b201e403d807d00aa010c14180a50e7a2c1c39587f11605029602b805900f201ec03e805500860a0c1c3886b046206c458894ad0fb643b40528b0710ca28e44788a2d17fa3bf4a7287b315d60f7c20d83d51a7a0cc43dd8ae70c822c3a0d8c0a5160e0e1c4328a3911e21fc421740a5870e015c02c807900f601f402a80430506219451c88f1146a30f476180a3014a256441487db0f461e9458781b1160610be2178431162510be435803315c609241c380a3014210bc20d8452885f21aca3988b48363015c02c807900f601f402a8043050625643ed886b04621bec6b18b1321da1e6c3639667116222ecb5b404390d60e1c03e807b00f2016402a8057104a2c1c0d8804316221cc435c8bd9146a3b0c8e787db21da1e6a021c42f15e6010c0198ae310d6091c4f541b1904a2c1c4f1874915de21ac0198ae3134e2c0c12381b115be27ae77189e589622c124f1c7a3104a2c1c1c380a3014a407443249a78f462094583838701460294398901d17b1209657996b700662b8c3b4807d00f601e402c805500ae170c2e38aef15be3ebc2588825162125ce42d8ee303d21bca435c86b085d10c61c3843090d700cc571886b184a2c0a4acc3870e7a2f5c65291ce923b03dc69b486bad6e20960198ae3104a1dd42bc886b161e231c48e8b13084e1ecc3958d8115fd2476412803315c61dd42bc886b161e231c23b486b870e00cc571886b131e26344c58e431a56337c6558865123a2c4c4608f0b11e619ac57589f30d3924763958aff00662b8c213889d0e021ee435c92551db123ce4608e0d1e1e1ffc4b9486b870e028c05084532032106c2138aeb162623047878fd4904b0e1c0198ae30146029458387312d6e21ac5878bd9146a28e476188f1105219043d187a5104a2b9a435c731070e028c05287b317b210742138a3515d62c4c76188bb104e1f6c8b4482595fe1dbc2fa47b3870e36446908e348bf7023c03b444b84161b721abc60d0a56307c730409f8d8a372a021c5c715bd00ce0198b0b00f201ec02b807d00aa01640218b110e7251240198b0b071628d4677807900f6015c03e805500b2010c588803316161ce41ab4033813e2bbc579803316260b0c2de8afa806700cc5878267160e010c0618af700f201ec02b807d00aa016458887350fba112c8e78aff142632ac5fa889b15d619347268afa813f00cc58785fb162622dc0a8977f013e2bec03c807b00ae01f402a805900862c441338b070e6a028c05080a50f661f6c7998a310c922bcc3078a190f462234830807518a21e741e193948f6700cc58785fb162622dc03c807b00ae01f402a805900862c441338b070e6a473c50b8bdd220238c414145fb80662c3c1338255112e112c22e8afe889701e403d805700fa015402c8043162200cc5878267160e1f7439a91cf142e2f74718409f80662c3c04f97a315cd027e0198b0f118a095402180c3067a0f4c767403380662c1c03c807b00ae01f402a805900862c4439a809f05862c4c3ee97a7239d027e4128951013e00cc583807900f6015c03e805500b2010c588844b1626120c57f8fcd0f65112e3d98afb112e5dfc309882512a2027c0198b0700f201ec02b807d00aa01640218b110e6a02947e682830f4a112c798409f80f201ec02b807d00aa01640218b1100662c1c39a80a3013e0de4b56444b912e5dfc57d844b15ce00cc583807900f6015c03e805500b2010c58887350fb621ac4f089e519be3b0c61a8aff0f6620944a88033160e01e403d805700fa015402c804316221cd47e6876b06f217ec0fc910a90d7) (ReplayFast.packedGroup 6 0x1d2c567874f156e00ec16f8aca8073171c5534037afba1c8a01ac26115a60e2c1308ad310ca00e45168bfd006a2b6c01b9074806b2aec1308ad306da0984569839515560e2c01d8acb088a2b0c33393e327262b3c3a5886504c22b4c3a5838b007200d451a8cef1c411116130886a886312c43b18bdb17dd105e3b184b105dd0e5601d8acb29222aec1308ad306db170c55b426180762b2c1b6903d156e111401d8acb06da40f455b8261158e00e401a80371a6a2abc18f8e9515560df43a382071ce90db61308ac700762b2c01c8035006e0e541338acf082e2afc35f8f430bde0c7455b873f06da4a2c55583831c42350c1b9436d80762b2c20b8abf0d7e17bc55b836d1586172c5534417872a22dc56d826706da2b0c130803b159600dc3268431156e11dc26e841688ef10c455b8395116e2b6c1b68ac30c9a00ec56580370792105a218c395116e2b6c1338acf06da2b0c1308ac700762b2c01c80350e7e11dc553928b15560e0c9928c531c410e5656b803b159600dc2188acf117a5dec56d8aaf0b262afc3538aab072a183475c46a7917a2b6c1308ac700762b2cbbd8aaf0b262afc2c7875904aa1a9c3a38ab710de31541d546a7917a2b6c1308ac700762b2cbbd8aaf0b262afc2c78759007200d4a57894d00da1fc435f806b1dde56522c9c36d158600dc326976c886310c4555836d00762b2c3b0881300ae3f1223bc36d0b962b0a218c261158e1d0456b87a510260db4561803b159600e401a830f119e054455f8f5f148a291c4a88ec31c4238546fc839b0fb62adc6118aa686db098456382c31192231456d8acf15ae1e942188aab0e820db2222c7b3157510c601d8acb006e4ae47578aae86db00e401a80370706388421393071295098601d8acb191e00ec565875306da2b5c9df8ac308622afc01b88b715b609843268417aeda2aba1b6c431157e105c1bc836d155e47544bb8cdf059e2aea1b6c875082e0de401d8acb007200dc08383a7256a0e945678aa71556098456d82c30faa0db45594261882e0e94555803b1596041c567830f06f200e401a8037084e0dd44bd8e4319de294c130889d03f21f6c6ab4431882e0de401d8acb007200dc0a88adb088a10c4942444580762b2c3a986b70bde3a2456b841706f22abc8ea89770bb61a9a218c7530fb63bbc2c78592882f00ec4708aca807710c420b8c210862105c37d8039007611dc35486ab158e0354222870f0fb6209456d87dd1aaa2b3a412c8b1115e4dec8ff4477904a11dcb5348258862105c5579317155e5a9c5018aab082e10c469a8aa71e02254c01c8035006e0e24412444594063c044a98431082e00e401a803708ee2abc7048aab088a20961b98375064e01ac7108427159e0f2c56d4445882e1114218447788ee280a3d9c5c5154d11de7808431082e21b41bc91d488632b4c1c38ad30f662b4c412843115b6105c33388f3156610744d3847715ad269e01b803906ea390c4c7897719be33cc1f3860d24ee113a4acc39f17b120965678731070e2f6401c8037104910c62188acf070e2562218c4310f66105c37d8039006e269c4f187270e6e1ce43958ab715562b1c0268a19084e0dd47218a530f7247f44234a1986f20e048a08aae93c7278c502ca351b21278e20b8039006a00ec6778c3d1aca1c3c56387db0f72213442382ff0ed22aac1c58268934f15e455b85c3157510c655385c71575105e20b8ad3007200ec21883871e2910c620b8ad3070e2b1c55d841715a610c45578039006e278c39387370e72269c55b8aab15b6109c97e8e4314a634742e38649154e1ae486e966893c7105c5698039006e2194412ca35145a30f441249a7882e2b4c3988acf118216fc56147b38f662b0a4acc03900761cc43ee916f17b110c62188ac3007600e420b8ad307263c5456391d512ee3c046a58a391b224f5c3938acf0d721ee446386f315ae07e472f486b95a61ece2df8aba88632aec20b85bf15a5105e01c8417158e1ecc56d886b08622b3c4ac8d62886321ac3d98417158e099c4648ac315ae2b6c01c803b086235944acca031e0217da218c0370e5a1cbc55b8aab2e322a9c0e18427086121ae3d98417158e00e401d8aaf10d62b3c4648ac312b23594396872f156e346c555495995b630f452a86fb01864c9455f486b8f662b6c20b8ac70072120c3ee8d6315ae30f405f8a5517ea2aca3d9c417158e00e401d8151116e0b0c45e8abf15ae2b0c56787291d1e30d2320cc170546552220bc039006a190455587b3155e105c56d8151116e0b0c45e8abf15ae2b0c56786130e6a0e3c7d28dd08f6719045558039006a00dc20b8adb117a2b3c39a87b3154e0e6c710894b18ea20965fe93cd2d4d1ece1618ac31dca2adc2de8aba882f19045558039006a00ec20b8ac311922b3c3ee87350e1e280c4a983831c41105e37d841701862afa20bc039006e19343d9886f06f2109c20b47b3807200ec3938765159e1f7474946418df619047088aae8c8309e456b864115b61bec55d80c3157e186413c8ad7006e3ae2320c76d14862a9c6d88ac30b822aea2a5c0330c263d7c43e85e30bce0aec2848165126d10be3aa86b70962356c39184d91b4607a42a58ee30b610a0e194968a83635eb45c240a5974e2ceca668e20814710e41eb8f53029e1b1478440a185460a6c0a7814509ea))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c2de8b94867706c404982c3172a427c5c241b194fe0ddc5cf88c316720cec5cd84270362041c5a78a1da51a25bc44e82310fb645b20d8c33b17361d940d888c316720ddc5cf8b99015628745a7433b83620ddc44b83851026233c6aa833b06f23f3400d4d5586ee06c45cf8a7f0fb61f7435c8b990ea65c2438f8b4f046213e6213896e8677230c14181b111862ce41bb8b9f2e122d3c21384f885072e643ee8b390e6a109c11d833b050622720d8c8c3070a06c44648b21112e2e1422e8af18b8a2dd250eca7f084e08ec4b748c39d322e144618af116e9230e1bb8b9f14fe5c64b808b4f22a6005a1bbc377017e01ac1c288c510c601f444b82791672180c5ba88c31d0e2e52461c86300fa1f744618b9886ef218c03e8897169e09e459c860306ee321c5cc460384f206b21bbc6b704f20ddc59c8b4f070a23145ca886300fa2dd454e90a310c22874478912900d616bc8fd437790c601f43ee8b990ea60dda1c2ceeb0126323c5cc838504f23bd21c2cd551dd6024c5cf8c8f17323bec5908385084e1f7444e8a531c862f746368b391c12180c5a74efb9df6323c5cc4efbadda2ce47758093084e29fc11d8ef5173e25bc69a8b4e9deb1bec59c838310c601f41338ed9190e01ac05f80ac869b0e14a068735069a262a775cef501aa2e641618b9514f22e7c35c88252202445440587f316ea41045cd806b07ce172c7754ef58d721d4c774cee91c3d3bae4d48b212dda2ce2774c5531ed535566aa8b9a9db30c9c216833a9d9f12ccb314ec58b862dd275fc66711690e261c48c30912b326447d47d18fa2225275ac23b186248e420d8f0d01253abe1f391749d571f6c3ee8f33012519f6755867c9d5b08ec7224e9d81321ffcbfb4e9b86665342560c3a3290525d663983b890a31f6c73c4101820203422bdd59d12e9050e0a187411581050e5a0872f1771033642880cd028615ea749d2d7126d39169928e45247121a643488c92ab53a3e44181269d1305842274e758dee3c7c37c4e558d725f6a727c739166939360de8b069c832d3c7a78b629c771aec35e80ea9c6b4b0c2d04e3182e618ba137cc131cf904a6094812704de0eb2712c7e12e3d383671b979d2835378e4f1890e9b9b17b42f48ad70c2a23fa6d8cff90f35368e4d98cdf2d7a21e443e85e70bc61eb43d5816508be14e4031807a9ad323744854d439862235269dc3f52b1929e6831876d14f134e67bb8b8a93db27b40354d2f86da2eba1a6cc7517fa0d32691c37b0d6a390c5854d2191ae23ea681c9fd187a337c52a93050632339e48388fa954f43fc55449ff954e2eba141ca5310aa27fa0b3cb3f09062cf201ac035050500ce019816697cf00cc5f34cc58066378a49bc033126d23d601988f4997f00cc72744e7806a00cc273443b806a00cc21d4ca5806a00cc9434aa1806a00cc5504c9b806600d47ac4c99806600d48664c0f806600d46074523806600d4291496f806a00cc4b74c91806600d49514c81806a00cc75a4c79806600d463c4c7b80663baa639c0332ea9318e01a80332ed529860198a6098bf00cc01a97cc82df00cc0b74af980662be262ac033006a44d2629c03500665c72612c033006a348a611c03500665552610c033006a3bd260fc0350066483200bc0350066005a60ec03500664122181c03500660c0a119c033006a08ca0b0c03500660582602c0332be9300601980351e252fa601a933a97cb00cc7d64b13806a411a588c0331df51ed601987b4961f00d4019971a961700d401996fc960f00d40198c72960b00d40198ee8921300cc01a8908960700ccabe4aff806a00cc92b4afb806a480252bc0350066295a4eec033006a277257bc033006a5aca007c033001d2bd601980351b992bce019803518092bbe01a803320851ad601980350d692bae01a923095cf00cc64c4ae3806600d487c4adf80664ee256dc03327c11006019840095af00d48454ad3806a4a5a567c03515e9037601a803301b92b2e01a9118958f00d484d4ac3806a34ea317c0330c5d2afe01a9110957700d4019903091c700d4471400b806a002a46fc03511bd236601a88d8956f00d4019906891bb00d446e48d7806a235a559c03500662f92485c0350066242a483c033006a241a473c0350066239a480c03500662402043c0350066021a472c03311c9240e019890280c700cc03148ff806623fa47ec03311f923ee01988fa91ab00d446a4aaf80662fa2555c033006a2d2c5c08a771d6a2cd2554c033006a2d4caa58a87167a3ab45da4aa796aa2cfc6738bbc89df13bc43c4a69ab72420459e4a0394062eca51ec3871d9928a6570851d1bd1280e5dd86ab14062eea41dc83b05f9289e324933294332ff463f4a0396da2a545a149e3864e2db24d3d5e7177d254e3ba84d890d732ac5fe8d1d2bbd213e3d0854f1a2d1ecebfe8dca814f1d8c35f80a68d4f3ef4bc145ef8e722ee22c9cc110b6d11de07588830251111642784b1147a16dc3618882855b00cc01a8981064e2fd47fb842d2076490493685432062021c05b895d05590f3e5cd861917190e565c98bc5176e18645f1438b876e0efc0b2914e86db00cc01a86190b061e9472a42618cca19a40094039a5360f3a01ac26115a62aec01a8038807719a43fd403595760984569836d00762b2c01a8417155500d61308ad3006a) (ReplayFast.packedGroup 6 0x34843bb8b4507061dc45e1830f0ebe2ef411d876b176a1c9c1618bab10ce167469a8b2d1fa6364c3ed880b069a47fc7a54d939162271420d8015252116765a28bc3061e2ef43558b5b2a2a55642ce8c569a432e041618d09975616f45c84c6d858646d25f0c6bb0b22372a578c6bb08d21bc255cc1f9017b1ae405e4a6381b6038c690488f91c63d823e3ce151bf62cd2320d0c11abe1f746844177824e05dc06845499206259a260c1a1035204b21b0cba1084e0b245ce839d0cfe0d844638b9b061e2b245168a39195623c422981951dda1f943f189dc86ef1f7463643618cfe2e84213864905922e741ce8b9f11960d845cc823b0e7221945168cab17fa344c97592fd033a27721b0cba1084e0b245ce839d06c2294c9468d2b169e219404e85c30b5a1c9c5cb8b750d6e27ac84a8da486c32e841648b9d113a1f6c6d78ec486af3264229433b9de62e52164c2c917360cec59c830f00fa0b0c5ca8361173e22dc1bb84c1111a223cb1387c9030e0d5c5a780bf1fc201ac1d3841d164246dc4c78e430ad25fe21abc361173e01f445b84c10586589c0af888d0f462e141648b9b06762ce4187835706ee2e5c53f8207071e15241f9864111d225444b68b0d21ee377465f464186c22e7c03e88b709820ddc5cb835705922e6c19d8b39061e22343d18207071e15241f0806b142e38542cec7db138913061648b9b06762ce4187807d06c22e7c45b835706ee2e5c1ef84c10f461f1c8f88b4f040e0e3c2a4d195131e285c73944c187be0b245cd833b16720c3c03e82c306c22e7c45b906118a205545cc84c1169e02fc540806a89830ddc5cb807d06c22e7c45b82c320c231440aa8b990d560f7c1648b9b06ae0cec59c8207071e0c3c18f8c571a9e106c755436180fa0b0c5ca8b850b822c8403e82c3172a0b245cd8377172e1e9480d8a4b11e229144748b850b7a2dd419d8b390dd22d3c1d38ab9173234340fc836106ba0cc471e436186762ce41bb8b9705922e6c3748b4f074e01f41618b85172a16f45ba8ab917320f7c1b08331135201aa1b0c07d05862e541648b9b06ee2e5c3d2901b148a23a419d8b390dd22d3c1d38b8510ea16f45ba8ab9173234340fc8357148e3b0c70a87db06c203bc26084138d8e1902164c33b1672104c5a7838f06ee2e5c1038267173e01f445e82c3172a1fcc66b859d00d63c3cbde854905920c7c72f875912d22e645fe8eb48b3b0e3c1038a1b1ad5104e531806b08262e641338b9f00fa22f41618b9506762ce42ce8d351641298e1e5807c8b3b43cc952441384ce5dec5cf435786ee0ceca5c8b9b00fa2ce45cb874716ea22f4397903d173101f61ab806b01260cec59c8377172e218c53f841300fa2e7cc07859d169e081c190838f192116765c28413173631e45ca88c91a6a2c849e08af08827204c1ab8c79172a024c19d84130b3a2c8469a88c51d9d16761ab833b0126204c2098be11026298c63c8b950676167411a4be195e22e12182c7e50609298e1ef835700d631e45ca833b16720ddc5cb886314c601f4912898f12da5e8c55a8b4e94c70cec59c838306ae01ac1938093301e0f7c63c8b9506ee2e5c5cf89d3173631dc9e08b9916ea1aac618912f14c6390c2c0849d14a6364c2d9435781263b1c5cf835717c22d3a1adc7592d210d5e1bb833b06b60e9c166809306b60ddc19d8c79172a109c1d383791d8e2e7c5cb8b3907be100c20292c313a62e6c4648c771f2e15dc5cc8d990d0a0d5c28e87db062e0a843ce49d38f4a0c3c4e94abd87be1014c008f3486b70ddc19d8c79172a0cc47638b9f16722e5c0ac83df080a0d6c55e86c70546305c3ed886d10de232439395ed17350d6e1bb833b18f22e540ac84051d8e2e7c0498b9706b63b3c96492512b2a1afc5cc8483173623244364ecf98f22e5419d8d35119208d400d415986620d7c1ae96852f96271c4dd817915ba05640754ec798f20f4c5ca4c7985062e125f0c377172e0cec59c8a7f084e148a587c7e315650a0e19d8b390706024c5878283017e01ac216832710c601f419d8ed90d7e16f496e8b748507024c4318b0f00fa0ddc19d94b904ce2ce45a78413063e0df421382830d7e31e47638be10ef24b7454e4ec786762ce45a7837d06ee2e5c103831f0b02407c6654c79969e19fc5878377172e024c19d826710c601f42098b39040e0c3c1be831f084e353c1f983df297229fc72b9627111a05f43d18e0b17c2407c4bb898d142a2ac45f48a0097c30cec59c8b4f06fa024c4318b0f00fa0ddc5cb826708260a0c35f8a7f046619247718ec72b292c3e0498b9f0cfe5af41bb8b9706762ce453f842719020e0c5a78ecf162a2e64355872f17c210a434296dd0fce31e458783df07ce0fec5298a5100d623fc4be8e4300420b3448b8c3127de307c08580e510ae16a2767c33b046a4272461c8f912150cee5c288c3172a0cec59097192139230e19d8b2122b60cec590849517360b0c04983a906ee2e5c5cf84831f622e6219dc8c306762d3a6aad3a111390cee2e2833a918729fc07085c50b822dd45ca877705864efc0498017173d0e162378ece86ef06c404982c3172a0a1c5a7837716ea3b94923433b9a362dd2143c1b101260b0c5ca8b8521520a1c0f2909c850f0e140d880930d720cf445e833b06ee2dd4143931d00090dde0d88093170a)) (q (ReplayFast.packedGroup 6 0x2294035815907be10142098785036e027a0bfcba7117a05fa143c28702a20b240e98f11174d0a1e43a8b15010a2e9c0e98157059106164098b7710ea2d441fb818517460a24374873f17e61e9459d8a4511d225b41ad86d9119e51a442a8e952d9506165a88813150621d40c285af050e05440468093119e01ac97882af131a44a459d83a90d37310c00b418596a20fdc0618ba50592061473b82cf175a29144b68e431d320dec0028b3b063e30c435c8b5104b22184aee91fb187654cc23395d11c1d16be0c28bad03a62d441678a4511d20d6c73b86190d6e3a6459d8e1704b216bcaca95dc86b72ddc5d186e91ba62cec02b8ba483a739dc30c858316ee0e9c0e98ba305121cfc3d28dff10f21aac4378a4514962e943b088e912fa23c459d80530dc216a418781f901a60e0c80c83652436101403541d39cee18645bb970116760e9c05590c3148a21f4a9e83df06621b9c750835c830b39dc0c28b5110ea225c40988cf0c32074ca348ba30dd23a5459d41d390ea225c40988cf15065bb46408b3a830b21d444b8813119e05fe69a8e76826705fc0e9407d802a01f40c288c502664adc5a5413382665e8c34d41f5960e11320c2c185002a07d403582c30126099cb5493be83eb061400a807d03ea04cca9c806b0586024c09988c5277e21b41ad8b1f07c20cf421083ab18d61d847ae8bf486b723144368379067a04cc02493bf0586024c1f0832108420d6c6238dcf0ec2030c5938ccb18561aac81a435b918a21b41bc833d0266012416180930642108489d41f5802a01f413381b186b22df42e28b8c830b0f4c00a413384ce006a03ec015118a04cc9df877700fa34d413382c31e76024a03ec015118a21b49df8777256e0eaa00ac185002a0b7c1ad401586b606149e080c3002a2eacbba8b9100fa160c0d88bb5177a1aac5e581f5125a294c18d889e83eb0c7c1ad81850ee22d6c0558868830b0d6c5c881b1176a00545e58bc3030a2eac6638bbd018607d46d486f50e5201f4b5e8a53168a08d4a8a88e9135a452a37ac35b1a362d6c18f8015030a2eac5c881b1176a2ef406181f50d5601f45298583125906161ad86f51a362d6c3bb8b91002a09fc03e858303622ed45e5831b063e0dec0c28bbd09624b742188f570d52289a0c2c6ab205a061237acb91002a0d6c13f807d0b062f0c0d88bb5168a08d4a528b5b06fa0c7c37a8bbd1a5a1aac66746f586b600545e5875f1f860c6c96e414f829e0f5a1add22f0dea0d6c9458b4486b71bd400a8bcb03622e444158b81176a2a5c3a389bf067a0c7c1be820713f227ec046807d063616f45d5835b17860c3c119823719ba195c32a83f307ea09646658ab31a8e2c3447e435b91921d6464b823103622ed4103837d063e00545e5923912ee25ec6a38cef219e098c3d182ff06b527ee4df86f500d606c45da820706fa2e043a3801517962e4441583e1156a4a9c4b4898f17fa44a46328bc304623a424fcc1b1176a081c5c888530b061b745cf89f9011a32f455a806a89a7134c0e249bf970234244df922e8deb48bc0d88b9110562e045da8bbd0b7a2eac37a8b45274e26fe5ad894b9a6a232400d46f597022e442de8bab245e125400d42378fca08dc723459d95d61b72269c90112690d360788d1684ef02cc2f341b184ee06c43b28868836309dc269810716b606c41a6876519062eac00a8bcb10de0de418f859d18f2391411885fd8fe245b22cec5af0eca1adc6c48107197636dc2fe44d3869a2d1413b876519062eac00a8bcb177a1674055886f16b60de418f8ead09a62e7a2cecb2d04ee1d946418bab0362412a1a6c2770eca320c5d581b1170215ac842427783622e045c8917b172206c45c0801b23e506c600a9101069a233c3b5886f06f21b245e58a971722117412a81e5074a0c6c5ad831f04fe06c437a85830c36185c2ce898b12d2299413b88ff127a08340ea81dd1dc64d3a13fc27f01851bd63b5886f069a005422e83a516b60c7c5e58b9103ca2cb4070831b06f206c42c1859d137e25a42d4827708f607e437a86a910b64d3a2cecbcb063632ac4878185113a1aa45de87db1ab50d363b58c83002a0c6c4348ee516b60c7cb8c8b45002a2f2c5d5876b10de0de45c883e916de02340d897751d5a160c9d18bbd0d524b7200acd21002a5c642ce4015929634844fd834d02a20054372cee50dc900564a58d21220222f45e18b45061e27ec5de823b05860d3443783791fa60eac00a894b066227ec1a68d33aff631b610e80bc92973484a0c8bb513f62ef45e18729069a34841618c6d165a5c6443783a71295315e6ed8d331bf92c4639489fd142a359c7aa8e1b11b246224fdcd210b3a0d34b8c896b82a21afc401871f0e3a12bc2558d170daf0bc4732434d869a34843bb8b450ee22f0c187875f177a1dac5da86ab0e4e0b0c5d58151059216744a5896b066211dcb5e8b910fb6160c4f889fb18ae27f436b81f9138238ca4b5c383047601ac803929088ef054461b833117d6027c00e86c70546405c73c8d170f36322c278846129d607da04fcee3013e11da4a5cb4507062f0c1878bbd04762ed43558bab152e2d6ca8a831f18ae5ee44b587df129a252c67794d31a8e352c63a8bfd132238bc72d83470e1a472c6ef87a707ea11640588b108b3b0b0caad401580d64a4420e8014869b) (q (ReplayFast.packedGroup 6 0x160c002862304ba1aac3d2831f263d0abe0078283000a188c0a882c90b060df418f82ae86fb22f40a882c90d52335c3f9864923fe271441288b105e657c43d187a11102138c86b42af801e05441648583000a188c01e428383a6003c0a882c9000a2d54537939716a608b45ab88bd1a7e5482116c5830c4630d43d2872903da2914523931f1bfe076c5ee8ec301060cac24084870016236470d89af1566193c27592ce83a7003c02b800f03a6013c042875f207a12c445e900283a7003c0e9800f045a3c44008422d800a204c116800f02a20b242c1862305060df439387530ec2219c40186bf1eb60abc3248a3f132a178c2de84e3166a4b945388d8f0f6601aa1bec00f045a054440186bf1eb63bbc8ff8acd109d0a0e1168f6b001d08b6007822d03a71d7c0e9422d801e015c1be800f050622ac45486bf2e421c7438f9477045a53440f884b920450df60078283117a004445588a902a20b2400288750ea61d8443380532a7e1afc1578a4b11e2073c03583e70dd5073e0a8934700260df423081cf025a01547718c110826382a1bec6bf02aa1e6c27d82a31f9e5652157c623202621e4a78816507be1e8c1988db0850715a400741e588b626620b2cf5f10fa3744b7894c4810b1594002400f800a003c04281650506026e06186b701350596042887502ca0df42ff4165800a188c04982af14a2337c43c864d0b0626cc2f1850910fa0aec2f38165010a1b241bf802908b6018c4cf81e486ff0df41578a5317ba25f45288005012619342c185d5010a003c43a86230b5216f42b280251d322dec5be8b351f3e1f746d1914c86fb02140078093000a188c43a87650b7a159474c80ab15550abe157800483cb16f424541678166058c09f4085801e001431181670506079466f837d011a546403580c3012621d4193858f19960e0c1bd8b35010a2d2a1bec5bd000905060a089271565059e0b382afa64a024a0b3c62314a2337c0f281670591079643e80c3011a57c458a94f082cf188c0498a5119be21f4326858d0b7a30d45be83f72c5e2d2c0358b1510ea188c0498a5119be175443e83df0b7a466c1fb85c116962c742b580bc82b3294466f887d14a60ecc1da96ef224a553a05ec3a702b1003e00280bd03ca059c3b880c3001e1b940078fcd017a0eac00281e502ce204c04980c30592193431182af2c5e01aa157c6c90c9a160c3118331055e294466f89b310f2404c2f185e70b820aec28481651d750abeb8797fa801f001405e81e5055e532c00280bd03ca0abc8e88005017a0794157809301860b2432685830d56003c817806b264a294466f8ae4801f00140f2809301860b24007911c855f059c3b8809301860b24326858310ea188c05589ff154e334435582af0fd21f9c1be80252ade29ba1bec6ab0c461934668858306fa227c89183f720265c8c522437d8c9a160c3118a5314a224b466f89b3063a21e480981c70bce0aec1ef813102ca0f5c2d088fd0882063455942af8c9a39fc44d83df14a629444968cdf13660c7443c85e30bce1e8c271813115c20f5c2d08ee3242611020b3c09301860b24326887508ba08d42f9831f055e00440b3837d1d5a2a2c69742af90ea33220c2c1f11a2d02f600280bd0c4606146f58a50830b00140498185011a4c9416441e590ea0b7c6634185817a0014049806b0bb629440c2864d05061c4c06141859a3a024a05ed719000a346c88e400f8c463b046e840059506003c0028185017a2d44157809308ba079434d42af817a2d440c2800f02a2472415781e5188655ba157c0bd001e0614157835b82a22622157c00f030a1dac0e940bd801e06143b582af03a6003c0c2876b01aa1ae405e83490de208749cf8f08855f0614007800510ea08d44678e08830b003c0c2875f01860b242c18ba3174a47241574185974606140618ba5059247242c182af800a2e9c39486ab0f4a003c25e8a8310f237fc98f8a45148e12042438329065600d44748bdd1d86235c4dc8e1b1272159c6e18829061a293a0e9c05712d50616002800f10ea52346634005801e1dc44378cd501262a0c0c28b51162a4ad41d280c3174a2ceca6682c92392074c42a8005055e1ae45d142af8d921cbc21486852db23e4c37187e7093a340c6b2400583a60c9c035800f0ee221bc0c28b51074a2cec66a8b15174a02ac049800517460b343428dcb080a1f6c8058ee2800b074c193806b001e1dc466a818516a22c5443783a5000a3a8437941d3801e1dc466a818516a22c5406182c90b06472443783a516762e940558b230126109c1c4897719be26f4a9e8aa30d521aac19887a310c22e8cbf197ee830b003c3b88cd50126109c437837915060cf400b831f12de310cb8c8eb32999026e046809b1c0105fe1bf842d24c6041e8df8ca4801f39dc0838b51030a2e9c00788bd1e224c541e5806b18fe176c4bb400f8126041c12c8b511506109c18f837b18b225bc6488697001e1b3c5d28ba3020e06145d38b51150639dc0bf809325162cec2138a1c82ff22f4647410796ee21d40bf82af020e4ae43a986b7174e2cec0e982c902a2023404988cf00d627d48af8b2300b207e466d42af82fe030c16481d3174e1d94143c0ab1ced05fe43a8ba3050e030c5d282c923921aac2c181d3174e05fc0498e77074e34d42b580ab167620bca6684270706) (ReplayFast.packedGroup 6 0xc0604280051d1a006c33f82590586024c4f6827f9d1a0b0c35c80d52b2a0e14443426d965217145be4235810a026a0f2c6b70ea651ec826826d00b10216002808504fe0b22042c875000a0b0c0428e8d03a61174b8c876b0baa186460a81e5000a0b0c0498875010a1dac746845d03a6175430c9719182a08d41588427147e32ac522896d113e227432487dd08622c9c1fb9092846b448c0f28a3f1956227c44e8649086244820f2d5f910f2165c3d1835a810b00149e08005058602140358093046a236c0428235000a09fc16488750586074caf89013147e32ac522896d03ca0b0c0498431082e19248499000846b001413f82c910ea0b0c0e980852be2024c8098cdf00d642bc2f9928b0eee12c4210931326462f6c66541d39a3608d2042c005278221d4002800f011a0b2430c82c3010a074c2f98dd107ee29144b681e4850f0c7c2138d4883cb5c64849935a83a71ddc007903d0962105c6b7843118b62f6c08986990cca19a48fd88611f3a004c968843f0b410596127825119160be480b408590ea001400780850ebe12c435f886f1ab61c8c1d58805212a416a042c875000a003c16185f3011a0b242c18093010a27fc00282c3012621d4007808d059218642418aa8810b0c7c5dc801116522ec45a082070d5633b46ee400f8586346c9e08234800b00140b2800f04b901ce708804f81aa0c02007c08503a6003c0a882c9000a013c0398e110b7a0792116c8df123107965bc85bd16f629dc1164073809e07943248165010a074c43a80730efa0a1a039c0d50d720c040398ee310c24a6c2d9868f08ce3952039c6b9003a08741998fef233201cca828fab074e0d72180c6b92fde0a8cb9d879b05f209420fec0d325f1013e04281e50c9243740e9804f0ed634ca027c0050c46003c0a882c90b06013c43e8a4512fa0abc04281e51a3605940e981fc855f00a401285a883fb188c43e8a4b11e2291c76186890d0e0abcaf981fd16790abe3d2814314020ed2027c08503ca192486e8d1b000a003c0a882c902ca074c43a83df07ce01ac9d4804f055e30d43d28143148e3b0c2e086871afa0ea47fe42af801e074c042816503ca19241f3806b21ba0f7c9d4804f1a36001443a8b3d0706192486e93a9009e2ebc68d8b3d04761cd4af985c10d0e2c941d483a706ba209c0fc9184809f346c7728be10ed6013c80184ad002631b49ab97ce83cb00142e08005055e426415781d3010a001400781510592299c593822d164a384458b81e51fbe0cc425e876b06021e8c6bb835bafc63b8a180c23b061e1cd42c1862320364b3c5228a4714960c044a88ec311e209a47128ddf1186012a157c08503ca00140b281d3001e0544164887501560d6c2de836b186a1e945228a4711d23b0c15783892e320ea479383b5845a2cfa1d4c3a70fb611da1c4c22d2d450dae1ad808501561c9c1d38d3503ca0cc4007816503a60544164800516f25c641b583df28520d74b4283d52f9622acb4a8c111b150dae5d78b3d04760e0caf98a870766160c311887510fa29145238a3f149611dc4be89511d86265447887db04d2179c41192fb00965df447a435b810a0e9c0f28331001e00140e981510592160c3118e111dca5cdc5f0805300e6486c075821d06ba0f7c43e8a3f132a178c06a84e315c106ae0d583da845b1aac11641e5800a021419e81d3001e0544164862300d616f42e081e50f4a1eb43d5835b015645942c18a45147e23a44be8995055e178c2f39181027a239447f8919133a039480785a886b715945938d1b07ce26a458b41e5810a00142e0806b0c4607942b28d1b14e22c5a0f2c00f02a20b240358583000a188c80d8a3f132a179c09d813d2302291c7618a4512fa23a496785c10b7a021419e80ab0e4e0abc180836b03ca0d6c1becb0710510dae31183010a0e158c2d48f311052039416d891712150c06298853d1e610abe1b58a7683cb02140558727074e003c0a882c9000a406c522897d067a074c2c1862303ca16a407289131232245448388e506020fbc79a82af15422dea1adc0050d22003c0a882c90b064b3c298856300d6188c80d8a3f132a179c09d813d23022914474927f06b623ec6e38aeb20e237fa1adc00f02a2001480d8a4511d249fc52588f107de2c1c20e8450855f3f34b8c8baf26362cf2141c071080606ac3234165801e021445e8d352f7502160e9808502ca003c00282831d320d6ca904283800a4474042c165001e273c141816503a6003c0a882c9000a0abc042810b00223a647cf837b0c46374418f8583148a25444b6892d2c021ac435986232ade036c46c88f70b7a2cd40258e22810b0214157c165000a188c3b5927903a625b455c8e5e850705940e9800f000a17045938e9906b65a8a0b2c005001e054416481d305060abc0b2862306fa2a2c5dc831f186a16f43d283f70dd20decab785c1071229145248b7b078a2cfc06980e301b62c9c35786ad11d2390c4f386cd04124d4464d8a63036e0dfc87a437d800a003c0a882c903a60a0c157837d02c90e2600781510592160c00286230b824c7c3d2835882cb160c3118baf150e552c0b2837b2ade17045228a3f1496036c721892d132a23c435886b311b2237448f892906fe179c1c48c39084a51821c4c0ff2642059a1bfc91f0c96193c55980ff22610df600781510592)))) (q (q (ReplayFast.packedGroup 6 0x463c8ee8e1511fa21dc4988455032607141d089b7159e14d417183350acd0e861ce830f159228e44788a351d861d2c1c782e71c2a21dc22a81b723ba21d4656956b0ab65af430692f6871f0fecb1242e788361d2c1ce8ac9146a3b0c1c4830f19de008c173842b2ad61f6c43a8ebf2d790e263d595468047008c013826a85cf0b9c20d839d159228bc66f836b120e23ec3d696ae86d721d4b5e87df0fc61484ab586671eb50b961ce8ac9147223c45168bfd195628d47618a2f19be0c3c3a58a1b089a4d8c7e5845310ee3854500850d0a6e0dac53d93b111f623f4504893105ca0204536819106ea08ec3f7436b873a2b2451a8ec30e9628e4478830f089a21dc70a8a010a6e28bc66f861914fe170c9d842e5873a2b2451a8cef145e337c187874b038a0d6c172833486b7205429b887b120e0fe447d4355838a11521a8c7ad06a221ea19ac3a121b50cce71d949486030e1c18f8a2f1a960d1451c88f1145a2ff453291091f8e23fc0589050858b0e1c21382b10d023472158ca5911e21a3213fc08500f9050e5c58005177a22dc085827f175e2ee469a91e510da2d5459f8143200a0de43be84bd0562263c50b82c50fb639c44e2946a858b0c3c5c58005177a22dc16181511e4e1e8c446906107be3c5c22689c52f4a3d2a158cb55063e2cfc5d78207151623a44a8896d161a29d48708cbe84ff0b0c0a88b8b000a2ef4136c8b714f108d618f913083cb2244aa64103a7ee43c485690a681bb030c58f97951d2d02161618093000a29ec0618b8b010a03740818159acee13e2081c2c301261db474683cf0fba001419e8875084e2274521862081bb0b0c00288752e1640cc002887505865c2c5c480c3170a021430e861f01262e2c1fb8a7b067a2cdc8d093c11b3e0e3c21496d916e6239447d891901ae294c4b680dd19e1035e18c908f120d021616180051716030c43a80850d925c2c16180931ba2292c4788a451c86001453d911316163ae4ab7842706f612546a28c2a810b0b0c0498dd1147e32ac0028b8b17123a348718b8c800b021400281590036035c35f810302b209fa06bc1e501ae0b2406192b902ad035e0428159000a006c08182b1148a291c525897d1d8623c4a9c808502b2079400282c30126160c30c823525723684157867f04da2c745be8b350f4a0c3c1cd8f271402471c3f287e301ae121c2b389b5136e241c47e842b26c5035e1cd830f0c32160c15785a91bfe035c08b8ac308a62b3c1b6426d82b209b42e28b28856318640f2808502b2001400d8103202653c41ef8dcb059a5024771426d890a18642c1815903ca21d400282c301261e9439f85c5154637fc533935b148a291c51f92b911d225f47618cab162e16a47fe92ed063242f479385610a6e241c55988fb01b22b0a0e6c0b106e1040e0f2808502061d4cb808fd7000a5c247ef82c301263b8c04d82c903f601aca8c83271996337c8b24103810a0564002801b010a056413680050586030c164861903ca5c04049804f00d645941f38dc114961f74478810282b30014746800503ca232469a8c77010a056442d824f039a042404b866925b216ca127c85b0b6e16d433292d8839b07940028c77058623240ac885d10b6030c1648d351c32021443a80930226093c0e68099012a4b649d585b306c619241ef9013147e32ac435889f05424d520e6c8c9034615c40e6424f919234d40898c771c32093c4368c8310ba030c16183552d0a08a41ed8071058a432c21e8d99106215c417e81cda5b2004c443935682b300140e6857702b215c4009818d0562390c0f2800518ee030c1648619119234d470c808510ea047cb2d830114a2337c2e28da68603001416195190126344c776806b03ca00144648e1918ee0b0c04983010fd20b6c1708eaf167d0c06158800503ca232470c8c771026239c50887eb1c86030c164858300d64b7c3558fba856307940028c7701860b244648d351c32291480983df059a0f9c03541cd82b207940028c77119234d404281a3839a025c33486a5034607bcac141cd802619940e64159812a41b404a809903ca001463b88c91a6a02141588ee302b219242d9919d0b69056600282c30126347406182c90c32160c0f28a511366179c6e5815900d50ac604a8099003a042425d90bf0b6d09fe04280050586024c11ac87526be3d420f2c00504fe2324904800504fe232411a81e5010a21d4161809318ee4c5406183c113fe2a9c16486ab0b0618641fb887d15562914242972a84ff08d40f28085000a006c43a800505860ac404993130602030c04686bf00d64c8ca8c85db12ee29441b78bf504fe236a180c085000a0b0c049867f00f2337c12c8286846b02145a5823513ad09fe3ed8231270908d60028235010a006a11ac0050586024c0428b4b03ca2d4c537867f119208d43ed827f18ee4c540618b55272e0f045988e830592604cb6c84290fce186489782590dc601ac681938d0ef212742d985b70c924d64441934505421b1467e427f866a001211ac00511920b0c049912303ca021444e8a5317ba48244648c77262a2d549cb83c12c9107960f28085000a3a3400d93130cfe096411a82c90c320b0c049827f2bf24c8ca8c919083cb00141808f79010a19643b6867f04b21adc62d882d03ca1c6c353935719b10c0604280051d1a006c18083ab11c1) (ReplayFast.packedGroup 6 0x2764538ba10fb6192444d8a531a560274367436b972e1cac1b5409d85922e744638b9f0c42219413087fd17321cdc39c8b7516722e142e38b2100fe02745a746cf8fb60b245ce88a71742192444d8a531a56098417c8d910d4b2e6c1648b9d0e961d2439896fb16722dd45cc86b719111546b5585508d37000c9a6468d8e961d243988b3916ea10c45cc42e785920b9c5ce45fba076498c07c8aae8a1b0c7c92040a185420a6c050801309e213ec2fd44839732092459c4443a4da32921b5c7f117310d6e3d788fc8627239449a4211a37e241c5f241ff8d562fdc607404184460ccc020414991e62e82011c2c9173a0e1c53f873d0f4a0c4c011814917ae30cc7618c3d047e0ca45178a2d27b631bc7aa8cdf17fa07fc1b7842515420d6c108922686b70fec22188fd0a1620a2189c2c9173a1cf450241498046120c0a4425f884a2aca011c81305922e7439e87a514fe2b9c5b18b991b2228d4761825f062635f41c38be30a1a008a189c2c9173a36445168bfd145e351c1c388750d5e3ee419485350db648e420d820117422d3c19886bf10060c4a12fc2c9173a1cf46c88a2d17fa28d47618a2f19be351c1c387a504be14dc414835b0a6a106c221836b244d0d6e12f87e302910c4e45a8f2d1ed60a8416ac66b11a5052653f82c9173a1cf45738ba11b2228bc66f8d4716c60e1c3d288750d92204c5f88be3169e0cc401185030a22143435486ab0292478412f886115aa14bc576402394fe0b245ce873d1b2228bc66f87a517e221ec1fc838717c605cc51a8ec3145a2ff416a8ab11a8e23f44a1802318de0c4c121836f08861094411835b10510c4e1648b9d0e7a364451a8ec30f4a3c9c500853704bd0b561648b9d0e7a36445178cdf1a8e0e1c3d2885517c621ec36d817320360b5212fc2c9173a1cf46c88a2d17fa32ac51a8ec3145e337c6a38a7f070e1e9412f83fb07f20c4c97684271a3a21e429a868d10aa1b6c2888af705a91a361c3836f24da308c343d295121514d67dc832906dd0c4e1c38be30e7a0e1c6c8825f07f20fec1fb8a2d17fa28d47618a2f1a8e1e94189885506521b6c288802380463012189c7a515621fbc6108a0b1422109447e894906de0e247dc824285ab0b245ce8bd7145e351c15b87a50e7a29fc42a81db06562f8c36c8c1f0a2238c212fca2f19be3cf212dc3a30ede54420b0c68d172900be20e83e105922e741c9802f147223c42278321145e352c1a2816914ca37644c083b727ba54a2017c02f05922e741c993d710ca2b245cc874916722dd45c285c7082e2c82017c2c9173a00bc5d083b3301e095c5fa83e107263fdc689814102c2113a0a0c3e10642263c4c6896d13020d141db952905c2066c0598163028105861648b9d005e2e841d9980f04ae344c5fa83e1072629b43468161131a113416d8ca482c30f841908d4b13020d141db9529022e0b840b0425787c20c841c98a5314a229644b68d2b130223c46ec834510ca0edca94844f14ca113412f816905aa063c0598a4c805f00bc3468667172900be5cd83e106420b245ce839304b610741898a2f145a28e41d08d4b17fa23c46ec83451dfa37f4532844d005e095c058810d0d0d0c4e0db82c9173a0e4c432868d172a2304352857916ea1cdc3a78b990a6a2ce212dc2c9173a0e4c34d88650e4e0ecc19e8ddb1282315c4c7898d01a603dc4b68e430006376477e8b9f03f208c412d88b91db62ce45cc872b0e6e2e5c5ba87cb0df24e3c1d7848d10b6217435e88b30626480c068469ba42e28e234bc5ff17091a464af83108d1b0b2489c468781fe0c444b289228cb31acc46e409d85922e7453f88650b861c9c5ba841717321cc45cd8faf095a02745d08253887625b4721930d0b362c2a04ec5791182199c87e949b0392004a03fc2c9173a1884432872700fe2ce4026841707462e64129872b172d01fe1648b9d10ca02745648739172e2e6c03f8b988c430b241c38b9c8bff171c59045db859236445ce45af87ce0b245ce874b073a008c671458d972e05445db4571866e4fc22b5cd0109623b8c2dd40c7a6263d0406380052b55153e3aa86b71006029ca3d871d0872091c908453da80619aa29ac75d118214c222ec61d08b914c635f8ee88a4312c491144cf99a64aea25dc4cf1895125621c843700261ffc3dd8c4b0a9e1e741e1888c890b497c787904088ef0e8c7d4445d93a22914511445b92b62b5a1e7c24108460dba1e0c62b11f9084610882c9173a2f645208a2e874328e44788a2d17fa109461c844e84230b245ce8023170a18b43158a7f10ea1e8c43b87ad0f4a084447f8b970a421ae449e83a117b108461088b850c5a29fc31587ad11fe24f447e89310f4a2e5c35c87a305922e740118b3914360f0443283a1945e352c1d043c18f4a2e5c3d187571ac22d3c1648b9d10360c7c72f85c71a9e352c212898d06a908465c2862d14fe18ac3d688ff127a1e945cb86b90f460b245ce802303f20844662820d064645541dad5a70b3e49321d4c81703262a821d0cb9716720b245ce85c30b4a2dd43b791df169e43ec1a24193889a064c22a438fa5f61c2c47f81d720710cd61648b9d0b8e2e12173c5c317090b96485832b124203fa171c39d0e7208ec4328bff25f9008e172839d061e2b2451c88f1071e1d2c51a8ec3071233bc0118a1b05ce)) (q (ReplayFast.packedGroup 6 0x1be6190813b125a439237aca870e523272377c1bd0856113a0d5c1ab07a91bae583837b08aa0c1c1f98ce68dcb01ac5b646cf81262f2234cd67f2f651a3618a82d08d030fd41a244d589aa049a2ffd7a51165176e3dc8d7a856322741588e608b5f1e648b1949e892b1b1c99641cdaa661e6205ac0b50399120e2108ad30892249c47e82a922cd0ab66898327055a001c55d43b588420ac43408ff68717160443040698d6e38ac3aa806920f10dde3a5826a86c303dc6fe433b88de524a19ac6b10e06235c410856311f50b263f988b9092a22c20b0c32511b904a68ab838a820f24044ec407f9b36220a01dcaaf239500be77182a32f85008e0b08107169e00bc5b1833b0076008c9a3833516420154771807f173e22eca0d8d5d29fd01fe011833516420cec1648b9d020e2d3c0178b6300764d1c02a8ee310b60c7c346839310ca28b45fe8a2f1a96397c0fc8f5b1b0615c2011c2c9173a01fc0838b4f005e2d8c19d868d072621945178d4b00760cd45908e0d173e008c9868e5f172e034c0fc86b906c222d48398105039216d409485711dc50d865c28107169e0b245ce83930d1a01fc4328a2f1a9600ec0178b63145a2ff419d8e0d173e4c3406d8e5f07ee0c7c5cc8a3911e2337c20d93631a860ed443e433b974201fc19d8b390d32120c5cc433b85922e740838b4f07262e84213868d170a2194516802f16c634ac53f843b173e32ac4e68361113d0b9e15197d8820f0b245ce807f05ce2ce41ce8ac9146a28b461e8bfd020e176c5cc833b1742109c1bb433b820e176c173807f02ca0cc42ff8b9f00462e5c3778d76820f0b245ce82e716720e7403f8ac9147223c433f8b63020e16bc9128b9f07be0cea2ffc67f080e0cee45d833a8bb70b9c59c868d05922e745c2803b0d7e176c5cf84071c1a2734bbc8ba106c23b8c2c88d5105463d4c3ed834c8bb70cc403f803b00462e5cbec82a30bb634dc8b994b7289d176e1648b9d1d8a2e12083cb6305922e741ce807f159228e44788a2d19560c3c33f8ba1301e041c536845285cf01fc34c8b9905ce176c7a284831741176e173869917321a341648b9d00fe2e5c2ed8b630bfe1e8c6c88a2d195642945468ba08bff2e5c2ed8b630d322e643558255067a1a341648b9d00fe2e141c3841d1b220c9c7038a2f145a28e46a38bfd11e214d40378afb1379176e34c8b990d560b9c34682c9173a01fc5c28331080e176c5178d470d4a0d741d185fe8d4b07e410f8bfb1e3637b2173c07f173e0b9c0118b9685cf0b245ce8b8500760b9c5ba876f21ba1ae4b3485fe8beb1e8c2fa455d8aba1f7c410469985922e745c2803b08623b1234bd4850b651a3603f803b05921a345ce431381a62b02129c3131c4d05e60bc8ff082930a8c771407f9736094c5a782c9173a2e142e385c316422dd42bc807f145e337ca038b9f0d2e2e840a488c121d227cc5b14697970a0b245ce85c316ea171c590807f147223c45168bfd19560e1c01d867f084e227468e87db1b5e2e649758ca514da067422982e325fa0bfc59c82310746420a129cb9b005e2d8c12992ad173d094e0178b6305922e741c38b9b170a00ec53f85c316ea0524213843b04a6390c5cc862f923a3782310cc530e19120e1648b9d070e03265ec80c914590bde473901485db28e44788a2d17fa28bc4c0841d05ed027615086b91e5900ee32482610cce2e8401d8e29173618841648b9d10ca2b245ec84830d4900ee1768b9f0c420b245ce86671742098401d8649013a1c9c2138d1d14a6294452c8d2b19be23c431783f7169e1a645ba807f0d2d1a6631082c9173a1d0c39b9065172e2e6459c86b715f918be43d844d0f460bfc1b5c8490d32212a17bc32707ce3bf480c83b704624bba04ec6210cce2e84324842701390bb617682f7169e00bc9568b6285ef501c176c2c9173a199c5d0864905da2d8c7fb8a531c8634ac1c38efd04621a9443242ed87660b245ce8667174209841768387084e0bdc11882f11c8249547808a390d9d0bde3338ba1084e192435285db1a0e28b2176c64905922e7420d826105ee0bb43338ba10d4a0e1c76942ed8cce098417b803b0c920dac3178b9705da10f2317c2c9173a1d14395874316722e64a198b7485db0b245ce8ba10c920dac9568b9f0836227c5298a5911e225b439382ed16ea1d3c39b8b390dd62e62176c2c9173a106c5d0864904c20dac956889f14a2337c5298d2b173e1c9c176803b0af2212c3d18bf1170a2d3c2e3807f16410dae1648b9d1742106c1c3809d85923b4c5ce403b8076276c5d0403b813a2ce41648b9d073a1f6c3248cad0e961ce45cd803b173102761648b9d013a1f6c324867f14fe0dac5b1889b301e294c5288a591a56337c47886e5173e18844c9886507ce33cc99b844d0f464b5c28a82ff103618bc5cd85c31f022dd2372c36b16c600bc5a7809d001a1f6c324836b1136294c6958b6305922e740178b4f1b22501cb7d436b85922e7404e87db0c92109c1c388a314a634ac2ed87270dca2e7c6c0836b0d9d1b9639386490fb60b245ce88a314b223c45298d2b12da1b945cc87f12df61bae1648b9d0df60e1c53f86c90d6e1b9c5a785ad066259a2373c3f712de0c7ca9a46e58c420b245ce8bd917361fdc13046cf97360b245ce886515921c9c3a496fb1672040c5ba87c11dfd) (q (ReplayFast.packedGroup 6 0x291c76180c500e62e2c5c487a50e5207b40fc80b106f20e0c84b835d166e5c642028b731bf61f6c61b841317d6027a058c0bf002a001400380bd018a01cc5c48b8b011a008cb5e887d148e3b0c1e58b8d148a2f743d28e1b11d2270c5c381ed0e52056c53d80b106520cac0b3842506ce242c6b284590069059e43e8a4b11e21e1403781bd0382317c55940c5811a02fc00a80052d7a21f452588f1000e02f41e586bf0ad2015c40190d920d630dc3d98053074e22ac3ea81ce8163023401180bf002a0014b5e887d148e3b0c5228bdd1c86001c05e83cb171a2e1c53d86fb079e01cc06e8b890d561e94394892d1c3616242c5890b155e24844d18d6506e612942e580fe800f02fc00a8005017a0f2c5c68b8714f6023401196bd0766218c5a6831f1ba20fdc1bd956f148a291c51f8a4914960f147218bdd1d8626544f388f1018a2e2c1e780dd01ea106c0fa86490c9622d44858ab30fb624f44d1892702ce001c05888530b12116c5578f550e221ccc7df40b1925a17ac0ee846311b9001e721837b063e001c2c580b1125a472c35586ff04764bec10641f583ea162c13b41f586f6094c0fa8fff0386158c2af86ea83eb07d407342538382058c34984550bce157c40c881f10a61624557870a83eb244c48a890713922a842af85d10d26111c61340f5969a0decb328d3b016a3f1c073939901fd037661c84250f0903160fc8057100646846ab8b88817b02fc00a8005011a5af401180932f2a34745288cdf1ba22d3443e83df018a5dec06e9319011a02f416640dd86625d1402740c5802a00146e88b4d170e233c5c68d35186a2c7c5c485cb22022dca05fc08d04ba024c12982591dc6031405f826703ea03744498d591a3a294c1a6959501ea3f7419a40f5811a099c05f8e4301260ecc43180ad004603d408a434d9c86008c35486bf015a0c7c49680f58b06444cc1040dd83ea0974049825304b23b8c06280bf04ce0f7c205834d086a565435f80f501ba347207acee3110612ca06eca511366294c046802301ea04c464a80dd169912ceb8c94a681eb390c8fd8ee301ea034407b9765084e5db47459664886b4fdc36284f51d3e21821a6c3df03ea09740498253017e099c68e808d0766218c52c88f10e36008c2138e83089a0c3c5988d0b0229097645b89c52f3a17fa0fac8630c9207d412e86ce83eb096477180c5017e099c04680231abe19345a881f51126356459d8c87174a1afc7ee9595066b093424f41f5811a008c3268427017e2d441bd831f1506195c32a82671abe5e541ef93f70a060cd444e8a5314b225b447890e103e90cd620582591dc6099c046833484a7096477180c5017e099c04680230c1a224c72b83df08164fdc45b85030126109c129889f113a0cd63ed86410d7e21841e393b684a7109c5298a5912da390c4788335170e2d4454197652126186c18f837b14ca094c227433594b223c45298e4312da109c30a860f14f62d34b32831f06f6299463583450dde23f448f8f62822b0c7c1bd8d1d2eda4e8c7248a5314a204540f1896d1366179c2f180b7032e118c46e892902ce1a0409f425d946222dcbcf40c584b2306c5fc85ed1e122fe40628e5702fa1f0460d826710be09743c483d905f65e743b587890f0e47ec04688110cfa1dda12ed1fb04b2306c0628e571ab22fe40be83350bda2714a2d825c866b1b5ca3b83d884bb47ec0628e571ab21f04133825d095245e212ec267018a1f044368379011a024c18e885f17f2057c3d180bf0b6619242db825d1a3a03dc21a8c06818b096460d8bf90bda057c3e087a3017e099c0468023116e024c389885f063a47ec3b880c501321bd42598657086a0d3468e8a5314a2295452c85b71c8626cc76188f101ee0cd4b3247718e2647ec18e885f011a008c45b809317f2057c3e08c1b0f4602fc13387db0f0e1e243b8867d0eee09742d98657093a226c5298a5114aa29645ee89b31d8623c438d833523a62e223bbc85f096e2fbc50696548ee3217c3b5c5570aaa16ca389c25918362fe478485ed90ba1c4a062c88517f2057c3e08c1b0f4609642f682a1002606340a286f523f656541eb80c5189d1bd645b80bf04ce02347718861063a097425b834c84bb008c049825d0c9a1904bca9791174a160c21386ab2359097668e8a5314a2295452c88e91c8626cc76188f10e360cd453d8b87169a2e245c5837b079e1ca467d825d157e208219ac71b12da23a40118583125a4e5c19a8baf15162e9490f8233167e5c64b51433580461acc37a86ab17465c4c213976d06f639242f38a65016e1bfc19a45ed811a22dc60d8d170cfa1e8423a846f0b650d36938871c84b3023400e86c70546096460d8bf91ea6382c0be81451cae22dc3b2834c84b302343bc82a30d8e0cdc05f8267004637a45148ae1092a5f0c445924b0a321f6c45b80930bda19345a88259063e109c1bd92dd1c8e3e34a668f191e7117b60468023054628a444588b701262b8427187792f8612542c086c7017e099cb878a5113661c6c2f681311d624deca2986ed10221dac69b80488ed74a2c2dc84b11539164e14d83d507b221748fd959b181211bc2c9452b8a5614743ce4765a0e632d220cc189083115c636385708ebf3d7c43d83f716a11cfe0428b4c84bb43043ee825d17191c6e6a98b8c8e271b143c6808f07b5) (ReplayFast.packedGroup 6 0x29545ee89b31d8602f4133801101561c9c06a902f0b12162c2c1981f303a608453d95af0fba056c7aa8e1d056a419c55b800b00f6031206acd390b7a5a8c3558b78817b0e9c0079786810b0054b5e962e80db001c0358093001e0e9c03e8049015634d403688cf2a3200443be83270186008c3268d1d14a226044d9811b17f202f430785830bc640bc27186a92cc61e643cf855721ba021205ece6b1715021614796851bca0eda03ec049000e021403e87db0d7e02f43b080d50ea60e9c69a88b702ae546404980230c9a34745288981021a4edc08dc07101de43aa086c00700d60c9c14786d72d0a0edca2d83df2c55035603e87db0d7e436404f40bd8fb61afc7ab8eef0e3e12e494d8f43030a3c2203ec085000e01f405e40cf819e2e32062cdcd0c2217a205ec0bd010a099c00884dd036102f60428049000e01ac05e80ab1a6a0f249458727116e024c5fa8a5314a229544be89b31d861f1c0ab8023019e183c06240cf96e63a1c59b40c58c9a160c2de8c95205e0abc8c08b79027a2bac53040bd810a099c26e809f8aca0122042c0850ea61d841408015013e055c04980070092008c309864d0a65027e04287610ea60a0400a80050092001c0a880230c26027c00880a597121e9460c409f82a202143b08fdf0119021665980ab05023f7c0428151011b0054002800f000e01ac20e8f40810b003c7e2407d8ea61adc0654049800e003caee807d167602345d3830f00920e6c0428ba518fe1cd44bd8e4319de263c052811b08a502160078863013e1b3c5c380050109027e003806b064e003caee807d167602345d38049073602f4003806b064e2cec1cd86bf25ba027a05ecba5299a22b2046c00f04ce023204fd7bf16ed02166ce801480fb003c024810b00fa3ce4955407d8092042c007807d002a021444b8d6d1ced0216024810b074a001c007807d002a21cc4b4897f17fa32ac1338ba700d62d441f084cb01263fdc0bf97290bc23c9203ec00f01090126024809f04ce003c591800700d64a2c8f28279174a030c5c388b71746008c04986ab0b0643048228bf48093027c02488b7001e01f42b48ba48093003c0248007037101260078b87013e099c1ac8b3b061e2c8c541800700d60e9c02483c916ee014c05e8093084202ac4708ba305120c9c1c182370d7e055c0118583017e23a44be8e43125a42f491c93ef27021ab411880f71f7a04ac096902901a606dc0d385a908a616e40f78617131a1c5468b8aef13025d4205fc98f14a63f2c2298d130632134a05ec09f1b3a012604f800f174a01f40078b23013e02f40248b77174a2cec1338359000e01ac04987dd17ea294c86180aa817b003c04f826706b22e945918d35116e415a04fc00f011b0054042c005170d01f60078b230df6001c45b807d12ee479463f407d916e352c8f288b7001e0544003806b167629e469a8ba3156a2d4203cc26d002901ce007800711d501b61338015000a2e2c1338015009f0014007800700d62e1c59b80c3143658fa007c07d000a003c0278b4d257201f40028875058640ccb80970a809f003c03e800514f609fc027928b163d013e03e800700d60b0c049806d131a25dc1f384210722113c1c8903b021a005a007c07d000a001c0358b37001e2d34161809300da26348948b8d18ee09fa007c07d000a2cdc003806b07ce0b0c049842114f621d419e800f16e6252c58f839b008e013c5c689d3061e59f43a68cdb171211344c7898d1322254466f8ec31c4233cc1c481d7041e026c49f80230c3e240a027c07d000a2cdc43a800f12962c7c1cd800700d60f9c1618093084229ecbbd8e8d01862e2c5c480231dce1a1411d96d91c861f9cb47898f14a61ebc18c830280935ffc0d6401b863e2c4a003c00700e6013c03c86b900fa0014161809307a6109c47083790036074c5a6831f25b9006e0038073009e01e43a986b90036316c0fd8c670f22012203cc6b90fe21ee446497271a7e0732027c07300f2013c003807d000a1cfa03cc07301aa1ae4003807d000a5c1c39f4073800e01f400283d3058601cc03c970b010a232470c8b4c80f3001c161809300fa0014039842714f6023435f876125722d344b78231270a1f6c64b889d171a294466f807880e7001c03e800517122cdc046809f171601cc5c687410f4a1afc16180bd100a201c00980c5017e0cc44e3830f157902fe003807d000a2cdc0468073017e2e32062c00700fa001404f8b8b17122cdc0468073171a1afc0a480c4817b001c03e8005013e2e2c5c480bd05463b8c046800700e601f40028b37171a1afc062cdcb017f1ba45a640bd800e01f40028b89166e023404f8b8b00e62e3435f83d30f361e842308c170dd2001c03e8005011a2d3419897792f9606ac23a80ce80e71afc3f888c90eb2569438e80730e3d02c636b87a0813f001c03e8005166e2e24161809307a61bec4c288c9010a4f045a686851a6a1f6c166811f080a1ef42bb8d99109a068c174852a80e71b5c9c487a080af1afc1508fdd2d3e33a2003c0bf002a001404680bd0796001c0398b8b0d7e5de402b880321b21ecc7718053092a39e414187d527e501ce04f83df000e0cc405f8015000a02f41e58b8d170e023401186fb00e62e240f681f906ba53541dd409f800e0cc405f8015000a02f41e58b8d170e023401196bd10fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378c2c18b8e826b5d6c5178cdf09de542a08fc0052b5504364de8583172103769038f5f16c9033e45585b5110656aa047c7bd1f2e00ac05287f302a2033c61b8485106e20fc41e8057021a5ea400980dd202e0a8442e86c5011e0f72086c67901eb2c242568d9b301503763f98c3700560544bd48013116a0a8417e884f0f420594237846912a62c2202bc6bf00ad03561c3872b10ca28bc6a393db0d561b6c51c88f1145a2ff44d9831f1cce080410489bd20fe0f3c2c58ad711b224a44b188ff062218442e685071bbe0dfc09f85e8819f00140528bb310261fcc061802b1f2e1ef45d48bc702a2408401187a31ebe29144b68a4b11e2035406786ab17761aa461b8485106e015e02b95c681ab057c0a880230b02035406883311fde17b443040d1800a16242c5858310ae2a4c7c780d081ab00142c4858b0b06215c54983df258603465ac96c7045e397c58982010412070c56b8044819f00140618bc702a2008c3d1802b17523d7c51f899520421ef47cb87f3263e0c74242883d063e2d6496180c7116a5ea4067878f0ab21e4c5c740cf87b604c42f584e31cf217b43d040c7a3fe22ac7b640c38f76380c45c8d7901861eec16487f302a2062420882c7058212ec9db86c51b6a4f62061c7bb11720b243f987d3111a4aa48f888b10a3a4e52045c1510d7e387c0d9866b01160bcc4b88ce908de345a05ec005070e1982052c0a50057230401540a581861ae43f987b90f32029406380bd1611031e3dc87f30d72209445c8799014a054406388b52dce033c21c849507a20f0c00981d11dc613ec2a684f10b7618fc2a893ab0315033e3f980c7116a5b9c3dc86b90f3202941a986f30dee1d9ca9940c78f721fcc35c879902a219e4925978b1ced030e00286b90fe61ee43cc81511752031c59588251172070c5e390210186033c42587671fcd033e00287b90fe61ae441288b9178e029417482bd23fe0c5c45a85db08362d647c783910f09030e0a885190a8a210406140c78d721fcc3dc8799014a02ac05ec76702a202f428c854501872bc428040bd90960ba415e8317009a137c27084ad249502ae00280a181422ea2052c7b91dad02865bf809f8b7a2e3a04dc00502a2337c00186e511e6408443e409382a2008c5c896bd192902368fd814e810b3b8c23c407d8f3602843cc407990b616d2039cee30b6501b607480d080d7511ca49404f800a22c416a88b4809300147b582d51eb5005636296f5185d0046bb181b3035e182cb6f80d0801f0c9c6f940078d5e139a002c06d001e001c035800500220fa2002c005011a1bec061876d04f2290c0424011800a023437d80c3001e013c03c4005811a1bec039807d0022001400a877d200900560028011012601cc04f4005800e01ac04686fb018601b4024800f002a5af400295f12a8210745a68a4514960decab78e4311e2145c07a4093916e4792008c00700d6023437d80c3004601cc036932300fa01240078093013e0fa432680111a3a1f745298a51148623a47218bdd130241fc39380d50e1624b4384981f303a604c2508c9d1605023603980492e96023404d808d02a2008c2b488b7017a0052046c07300924a2c2b24073815602940a8802300da02f400a88b7200a40f4880886d0e4e0eac0a88023017a005403688b700e61e8c741800700d64c8c03e94d9028602345989397302644ba046c3e1135229ac59b8b3d1a161aac4cd808d137a22942408983142e25dc4fe8e1b160502f6003806b083a01f40368049000a184c5c68b4d1c2e2cda055c00700d602940a88023112e01b499180491ada005400295f10c26327c5228a4b12da390c478841d169a0dec1a280dd01e902960039519001e01b403583e92e3202ac06180a5018e180cae940ab80da003c003806b01260fa4b8c93132a324c8c35f92dc814b01f4003800f00da536c049806b2a324c8c02480c300461934b058a5911e238e467f87dd0d56160c999409b800e01ac007806d07d101f603e8759013622f4298409b8126099c00a8005000e01ac0368049169a000c21091510046163c143407d84ce0054002806d0092003c003806b10c62d3406196bd19e6008c522896d2eee1b3c04288bd04ce0054002800700d6273c98a8fc1171101ee0a8802280db01f4024800700d601b4061808504ce026c052807b17162c7c5c6841d1a362cdcac08ee680f7029403e80c3013601b4042807b000e01ac01180490b06170468d8b27164a107458b86ab0d45029604d806d06f23ce47ef409b80da027a046ce43125a1aac96f4085802a0234002909680f7001c09a406d80da05441d3800f000e01ec8cb8fcd2e32004469a88b7002a5af400280a480f701b403d88b71a6901ee003806b02a2008c03e8049001e0054b5e8005171629ec5b983e719e629145238a3f149223a4761897f13ce02ac02787270ee65c0400895af171234e468695bf1afa1e946ff92a10fb61f7c6fc847d00f61a4c324864f116a2acc583841b12ae04e489f8af280f70704726406d8092003c003806b012601b4772809b00461934042806d0d7201f4153970701263b94024800700d6099c008807b17161f74067407b800e012403e809300da3b9435c82a72e0e026c13380230c9a582c5298e430b7a596a036c00700d6024c007807d009201b406197190046193468e8a5314a2) (ReplayFast.packedGroup 6 0x8a12ed32304a61b940a1809f1fee0f84bb68e4914a229644c088f1034e0edc69d844d016e0aa40efc1df194101b6441806c84b30f84ae54005800a133a129c0052d8d08be002891a8453001473a41fb800a378a0fac00513c507c60028be6803f001400f41ef800a15fa0f6c00521bd07960028c48824b001409241d7800a16b20e9c005075d0746002828a839f00145f641cd800a3a8a0e3c0052bd506e600292ba83670014a8341b1800a55120d6c0051f1d06ae002950c834f0014a9641a3800a42aa0c2c00529f905fe00295fa82cf0014a7b4157800a37120a8c0050761053e00288ca829300145a14143800a2ea2086c0051525037600288d081ab00141d640d1800a2f02067c0051199030e0028bc68183001446940a5800a2dfa050c005171d027e0028b58813700145954093800a1e02047c005177501e60028bb280e700143c14057800a1dea00ac005179d0046002802b10262ea45e38b8f0d9e188c2de8b7f05be2eec0088b6d21be58bc21083e719e6150c3f486890ca6291451f8a4b120e390c4bf88f112be278c95d845126a60eda008c005171e2ea42de8b7f05be2eec01595ab178e204c00880230d9e4c9400286cf0c9a160c1d986231526294c5288cdf1366374443e93050a96179c5ac83df07f2071c35581310662344447d892d0b42249405d813f031a1102008c00517522f1c5c7862300561b3c00a8f8f10fa28fc65580570022551423940578c923b24846970f113e0a8407991fb26a900562c783311122005484682d6802b2244198801103ca41b47bd80568023163c03980792a9a00540088f7b08325a0203cc6c7092a402c1518337144205341ed92af28450046aa680151ef610642ca91fb002101ce2c7833103ca22447bd80150c1613dcb6292c3002100560a6801501e5004667585a10b2a004400940579982054c14e8010808b178c2f5819b267900ae04f87f3011e026c24a8ee3090a011402b80c30056029403c80730d8a564479b407982a25af41988c372f52004c45a928f0c9204c403c809301322742039c7f3011e026c24a8ee30cf222fc3f9802b011e026c04f807302a2030c31f8679092a3b8c05295d50b6a12b42a695ef092e14b4961833126fe0d7cae682731095027e04d83b3008a01cc12a8057018600ac05281510046204c04f80a1145e5d6a050c0052d8e05440118cdf01422e9468f8b54814305440118cdf0ebe352c44b80c110fa184c30f861d1fb22a0c5a887b124ba0c7c01988ff141e0282060ccdf1a8e0544011889707ee53141fd83f914de4e5c3d7872b006623fc50780a1065200d460286dd09022d32050c72b10ca28b45fe8a35187a26f41e78ad7047e3d5478a85410fd9027e00296c7152e2eac5da8bbd16b61cac355831f10ca28bc5168a391a8e352c4d989bd20fe2ff447893df0b160f3c04f83f501aa1ed42e685090a261b741008ad711b224a44b1837f062203146ef813e813f162c2c1831f242a080456b896305b207040e18b128137204c052802b0186015c039804504aa0544011809b2eb628bc5168a391a8e337c5fe88f1013e1cac4a780c101ba02843d88b652bba00cc1f38327070e259c22683cf0621030601580a50186015c02281510046026cbad8a2f19be027c3558b6f064e0432050c02b014a015c022815100465d6c5178cdf0c2633ccac4409f974a2ef430996ee81372ed45b38fd919e6291404ccd2b2eb50116002807304aa015c061802b014a0544011881317522f1c5d9902101323e3c5ac809b131a00147c7887d148a25b45ac8bbb0d562a4cb63831f1cb624b4100820901a22b5c0e08044813300140a8802b018602945d98057004602640028bc7204200145b68cf3147e2eec35581428133001404787f3092a3b8c0508649116a5ea404c80050056027c5d440a1800a1fcc061802b011e2f1c0a89021090a0cc403c8495116a5ea4771800517522e3c2de8099a6de2dfa03cc151004647fc06382a1251e0f7c3ce813110fa138c90e85e880e7001402b808f018600ac05287f302a2008c0398099012a571403c88b50c9202841508d3d0f361e741ef885d0d8a138c280928f00ea10fc09880c104525254b5e83790bd227444d88d2b14925c4443e8bc6814301e4409815100461fcc052802b0186015c03988b50c92001416990ab0142408430983872e220bb45b240a1814200145b68b432c7a4aea050cc13147a0e1cb88826f0b9229cc5b28b6716d22ccc6718a370f621ebc25e823b07f6279c47e8f15295a150452b4079800a01cc04c808f0fe60254ae290bf0056054421b937b2a761b142808519019e5162039c00500ae030c01580a50fe605448ff88b500e60284bd48013035e42ac03c87270b6a1604b5e8135147a562209ac005140501e63f991ff116a01cc0508013035e023c0a88079271201d428c97f680f31fcc04780790f3102860028057011e02943f984ad0a9a151c3bf879d10960af474e40738fe6023c039849523fe22d497f887e80e747fc0394057811e1fcc0a880a1092a3f7461b944700ae546c4b840a1811e05543f986bf0f36054405088a105e207c403a93892a36130a050c0050d7e00ac6cb8b090141023e0a887bf011e04d42b488372d3e325c4508c60826b001404787a3018600ac0528151004604d45e38bb3177603743558a3f0287)) (q (ReplayFast.packedGroup 6 0x18067718c5b09e517feae88ae100260f4423484b28b23104c2678ae10b2117e63f28b0e8b6f1afc40285b68bd717ac3cc45f1a01617b436284f28bdb1e6451085eb87a601da2f4c19b1566329409e85e1158624b22edc26128e915062a08f248bab1b6437086af056e0cd22e8c66509720b642d982471dc5172e35587dd209d1726407959e8b7701343b784e08a4b14942be45b788261e622d6c6b71b11165e03b8595829a12822c8c55107a2163e2098459096515fe1e984b28aef235c53045658e6a1cc40a44533886a14ca2b1c0f309411576334869e8ab32634226407580ea01c42664085803a1b0425b80848aa3106421f80768a9f054c23483d710be12822a5c4351a3105a64be81690b51151e05985a88a8304c4250453d8b82050a1afc35f06c6088c0a8446b88d63b7229dc0a10286047c2de8037014914ce1e884b28a574fd4446847327ed147635e8daa8a2f0f7c1fb8893018501fe771807f0b6900de35b875513d645cc25880368a0f094c12d83828a030f2c71543eb90ae1934959889a8053189407180290b510eb63ad83ac8403043455981f111fa08041f5440588da10140094259885a096468e44fd813e094c98544c98d865652238c1c1037a339a19dc37b013d09de1db83bf18e604ec559426b9fd22bbc4ba89a0840b36f45a0874f16f9022e102851d00562d5c04f8b310e962d6c813807b011609dc73e408b840a2d6c28e8b3100562d5c04f874b29ea28e44788c41169209ac045801d011a1e8c3d281551fba0cec5a9420584d61474046808b0d82007427e8b51117645a411494772db60812135c8030119081643084710e49022e280881301162d4c102826b0a0e02343ab854f09170b34024426b840a022c5a984fd16a2023445d85070a9e08a629e88b2840b022c5a9808d040a1d544b54205840a1e8c046808b16a61adc409807b100605543cd8a9904d612ec28d822884d7153436b8970840b2cc404f9027159233840458b5316620c3c04f874b204e13f45a8807b159208145ad827710f1081651c88f1146a3b0c45d87d707be39ca045c09f09fa2d4404686c90e7a122c1298bd7145e28d466f8ec319de14745989553140214dc13582050992022c537919f16b5132629b8b31099244ac28b451d813e13f45a8808d0cce10c4b7b448b89fa2d4404687a50915145e27e8b51011a1bec537807b112e022c3f78b5b0066283a135c09f146a3b0c39e8a01061e33bc5178cdf1a8e13f45a8808d14de1b8413584c701164ec45ad448b96b6022e40188bb28ce022c7b5445781ee04141b994311b0d023604684fe847b12944d089a511b208f4473408d80562d5c0468b53013e094c5eb8a2f272e115c99189bd302201ea22bca2b04a602345a9802b16ae2d6c04f807b17c609de30c8b4c811b00ac2958b490a3a2d6c28b84fd16a2027c5ab82770d922d54537807b04a62f645178a351382337c4d98ec3187a4bec7aa8b4d0b061864809930524b239f41ef88fb11fe199c3d18dc7133a14c45428533116a41cc046845711ae0ebc2d485c3091514cebd4859710122f7c17945319dc600bcbd48f528a5714745ad809f04ee01ec5a6861904a63b3228ec4fd16a22d5c5aa88bb0fae0f7c8648b490f8233dc16589a91b662cc228bc4fd16a21f6c35c851711761f0467b8c8d05821e6a28bc09f16ae2d541298bd9145e337c28b8b5716aa1f843ef87db0c9222d420d8a3911e234ac5ad8a6f00f6094c5a6861915f221e455988172d75145e35c87db09fa2d4413b807b0cce38dc5ad8517145e143c5a645179b22027a287c6190b064bca286c6f10dee1dbc54c45079696523c04f450180562d5a27fcb5109fb46cc04f44fb8b0648148094383870e0e0c0a444f79046143c41344e7839610fc34f44dd882612ca02dc05d00b5001e09d800680030c8c000404590ae01121c2c4b7070901f624a807c8123567c04844cf80e2476a266c5d50c8900662ea80188997175456e415d8baa057225dc5d50a01008e30480228967180401144a18c0a008a079c0f30045052e0a58022893f17c401144978c72008a242c5f90045051e0a38022829b0534011415382a6008a239c637004511b6339802288d3198c01144598cbe008a222c65d004510fe31a8022886b18cc01144198c62008a209c4fd00451016337802287eb13fc01143d389ee008a1e8d76300450f2e2c7802287931b0400e84b724450e3e013838e87871ca44d6405b80b631ea0b7c4271a45007e1d1801e800300040b7436998ea0da21c0c3810a1908de2198236877721546a143858d8a0e121d8d27f193500a60148c24875f186429d43ad882e11121d5c39321210e9e35c9210874b18eca4b4391aeb202821c4c27f1fe901b6771806c86ff1da463443678e6615721acc02514c50d4e2c8849e869b1b0cbee4349804e315219bc029183d0cd60138c04862f542c0614303a9de1b3a17ec67926dd0bce3628f3681971ae406542f18d7e1a9a176c37b26190ba60138cc485b31afc7de42d78a3611b216ac7271ae10b3635f926e80830e8c02042c9870e0342163c7c506910b0e3618d00857b457406842b5a7fe0282153c6b729bd0a767318142851756243724289ac9e030a141d2f50dc90a06a38814284ff4044367427997a2028213bcbd3013d09ce23384cc84db181c01142678c16) (q (ReplayFast.packedGroup 6 0x3440a391c30eae0524187816723861d5c0a486b90f820574a99818b0f3e0a3c37283df22e905763e0802d2562579411397f4828f1b3c25a815d2a66051a0aec6b90f821e7c2678ae11e365f641e390f0828f164435c87c1005a1bc43088a33153245fc3cd8717028e18ec1a984ba828f1f040168611013e052418781f90a2e337200cc16b036205ac03c80a1039e079406886cf014a043400c808f0fba057404f81d5086a0f2c22284a10262431437281470351075635587dd0b0622745298a5511d225f45ee892d1d8631c442183250682081c63185a8835310d41e586f50bd6111425084dd07ea102414d8153002603cc8fd83d505f657120aec16b00f2006404786ab01a21b3c3ee80a1039e057444e8a5311d2270c3d186810b0607d4496415d8662101c0a3854b1a32191c78d829b2f961a64362961f049d051e3ee87a311da270a00cc16b01a21b3c37d86bf04561b9400c809f07c2051c0ae816704aa04942e8825304fa217c77181d5048e1a1c4b48e5b03f207dc14c8f1b0352224a13ec3e106421afc2ed8287100e1b0a0d4c3e106421afc78b857d03520a3c16083b700ee260c4c081cb1c862944143869f0b5640320d4c6bf0f3e1e6c25d880708ea176a0aec4350796111425081312a522604143414782d608ac3728019013e0f8419086cf0df601e405081e501a2029408687a30f922fe47fd8f1b0292051c09285d103961494129869f1806192413086af0d5a39241698687111e25a406d84fc828f05ac04f86e50f923c6c5fc83e107961bd422284a109ba0fd421e82530262051c0a5952920de260417f8558803308ac124812502ba062c8f8840f0c7606a421e80188353199440284f10ada3e420c5c2490d7e22344498f1b0c761a540c588611dc60074ae182990cf9062e42f869682bb09243e48bf91e36103c07781cb031609f402980730792049c0d4815d2c3d09f6a8e827d18b64a6a00cc47d100e098400985db039204147718019036911f635f84f526d64a6c43090bf03921572124c43507961bd422286811d3612841fa814b17f108ae35f816b00f202840e781e501a21b3c05284b5013e094c09285c504563f74124807302920f24300830f040e47ec1518cdd07be1a62124cfdd08fa1afc2e886070bb61f6c42f8ee3113a0a8c323824714a607dc1ef81f9254d08ae18f847d01a219fc3d18bf9039608ac0a4830f219e08dc47480be84571f2478d86bf0ba2149434f866904c208ac12483532b291a1e6558bfd1a264bb418c86870bed12d635f8331080e372c25a8ee3054658620b5c16b1e39155635c9533091e1e64ae8966315c2220c13085550b711af694d92b12fb11a0621a86f507a63dca2ffc3871df911f6222847c8bd73c6c22283cb0dea12841e9814d00ed05ae213816a83d711a4009416ba0f605ac3e081eb113a294c69581251b221c9cba086810c023f748e141eb8d721f043ed87dd0f321e6ca99802d057e07ac78d90f10bd6089c1a7c5c316f5089ebec8611069e089a2f5c1eb17165f64308834f078e5582299c14b094105ae0b58caf0bd511f621a86bf08fa5e24299447d900e2014009815304da0f4c3c393f882d741ec0b590870bd628b4655847d145a32ac38983190dea0fd41e9843517fa34740ce85ff0b8640ec5af45ff817a0e0c12991f125364e422f5c1e51b21159e530837d8ace0df223ec7e30fca242c4a287dd0fb619fc23e838717ae170c5178a2d16be2dec5fe8327194a160c385447d870e1f8c3f2890b128a1f743ed81e517ae28bc5168a391a8e2ff447885c314ee2dec35f97891e3617fc2c1870b10aa00d424092d4837f2fe42f5416b96e607941c38d91145e28b451c8cab17fa23c40b58b61064e49b42e782ac82d71f745c58d470d7e2e245b98a7b0fca1f8c3ed81e52f121c4c78d890b120e25142ff847d0e16214c2c58ad70d7a2aec29a81bf102e29840b5845288fb29ec42a803508fa4b52385c36f137a35fcbe9825500e517fe2228533886a14cc1e983f527ee01dc2b1814d1c1514ce73c85328b231ae43e08591086a1c2c2ff83d327ed1c4e18c8711888a10d41e586f509420f4c0a693f727d51c2e21a88928deb111421a86eb879612ca323c8931e3618f4323456387a2158a361c98128250c8e53283ba82c30c8c0b046c1827658da27bc1dd11aa002c46c830f140e2a8441184f70f6d136602b84d88cb7056c61f83ce820f041c32d46bd8f4e37c2353cb67163644b43958b33082e2da2264c5b30b6a12dc264888289eb1b1427a87988d470f4c01186378c6e054c83646818e4e1474102467da2fe12ea33ccbc508422daa0dfc44d089e06ec0df4673883a2daa337c331014641ccbc4466b89761e82331cd950dc1191e14b8647138e132a330cfa30b69197e1798012881b103456041bf837e2c1a211c64d19590e4e3278ab284bf108c12f4301872628e44788d3b0601197637281f52669148635b87550a41191660685b28c831aa40ab879a8c7f0f4c3cf46398c324e2a31bc14d0c6a402c079463587ea1b143cc443388661fa41208d548be30f2c2f846338d863b42318c58320fe3cfa1edc85d0d8a03cc1ed4625879615fa30ad3ed0045184635b8ea68c170a84405879a8c133d5438587090482314a303c4951fba3b8c2ed46058d7e0b3438f82470c03098430046038c92) (ReplayFast.packedGroup 6 0x2d720b0c04d1d1d042600c80970112040c3e0951901961a04393876f070621945178a2d19562ff4aef93871dda582c6a091430cae05845b441038d721f048b98755096210bc40290a718b6051c24884bb1a61022604b80190f821ae4083815d021257643b281030b221f0404490f11ea63c6c31e8ee30b25022635c93f70816124404484cb1d61073e44990ad0de5040e35c87c10ede3cbc08141998ede36ea0c5c6e5019601043aa81b9029104de2b9849103ed042635c87c12f121e6c78d850d108a43c2083c0970d721f040ae80190eaa533c8538491091a4fdc08191fb15321a6204bc09706f2041c03c80a101a21b3c00c8253017a0e0c115841717f2023c34081990fba1aac2c181f5205a3bb204bc10700f2028406886cf003206c409b86e503ea025c04786ab214a294c7218bdd125a37f451d858301ee127422285b8812f07d437286cf012e22747238a530462390c1b081ce812f12c40fa86e50d9e034433f87db0fca06440c582310dae059c0a48e491dfa092418786491c8616e42d980bf1dc6408c0858097021104de08381b100f2028406886cf021a00641a084bd0e22160c143889d14a6294452a88e917ba26cc76182c9011e1aacb2884331476358c7aa892d0042318c02d831f04fa08f432b85e3192a0f0c22f81370aee1b6211ec6ab120e08f449c848108950b2608381b10d9e1c4400c834101a201e4143889d14b223c45298e4312da02842c1810d0cfe05ac25a8149013e081c119831f21c217dc6ee86550cae3002143c6cf0fb61f74047816b096a06440a4809f04620c3c10392c70bed041e1c3810684fb195429c85e283330cc42038d1904fa0d720a3c3cb088a16ca083c107028e2dc45db8b9300320d044328a2d17fa28d461e8a2f064e37f477e80f7046206640e78bbf0d56359c24e85b926ce11120e7cd370322201c130419980320d044328a2d17fa041c0a38b711dfa08c46fe8bb717261f6c0c88bbf0d5603dc5b88327145e26f42c08583088a16d20c8c4b123dd051e0838019050e0d044328a2d1956546468e8eed0c9235041a08865145a32ac5fe8a2f028e2da48a1832724da05862e382ac828f1f6c25886bf1a6e1c9407b823125f9041e0b08bb7039e2efc3558711172600641a08865146a30f4143810713e22d1c5178d470d56160c4de831d063e171c5ae8b2f080e1a947f1410782c22edc00c8341050e073c5df8b930e2212f44328a35187a056c3558583153628e44788a2f0cfe26f4010831d063e0ca45ae8107084a051c5a3830f05c606442294147880e28bc6a386a503320d72083c7df0b0628d47618a2f136627046a38aa1020e051c46c861b0902179c0b185a8839f05845db8b9300320d044328a3519de0a1c25886bf096a05ac5ae8b47040e5ee4118872505e2425448841618e2200641a08287097a19fc1648865145a32ac0b090e3175d05864328a2d195634747768865145e351c4a78c4d145a32ac97683191216268c5598a3911e22ff46a587dd2286226425381cf16aa0c7c244816121c237842fb8687158603e460041cf91321f744328a2f1a8e253c5168cab25da313418c8907147223c41698b3f061e3f2c53081ce85a722643ee8c4d10ca28b465592ed0632242c4a28ab312762ff45178d471a5609542e380bf102e0c3429a8a4f2dc90b2625a8019068221945168bfd19560b2468e8b530c92109c31742c9803205ac25a84b1050e0d044328a2d19561c449768c4d0632241c4da8ab3124e0ecc51a8cef1d8628bc4d989c11a8e12f433f82c90fb63bb2164c6bf0e4a08c436b879b276e1e843d1815f09c65e3c1be81d50b06121c30b90ba850f0b245d88bc500320d0443282d3145a19e46558d13050d0d063938015045e12c435f85d117b616c2143cb6b171a21945178a2d19562ff41898bb90d562dac5478677064e49b4143431389621afc80642d380321c44189886505a628b432a8cab279e227a189c01502d608ba169c2d310ca28b465593cf11390b4e00c87db05a60bd63938f7100290b4e9e78bb1171a19fc4328a35145a28e461e8cab17fa23c438982d317721fa4043890712ce24bc17a85c705f6071402e959885f7114c616844e85eb0b8c11d80f71aca347424e86490b710b4e37d84b505ee0e045ab428795b626f20a3c907044e01840a3427d843e3c6a115c0bd2ac60e0a113cab3120e23f45308487138505862c189c11a8e26f40b0848108ca1b742ec905e83ef0f4c29641d5966e4684bdc41cf8e7a160c5eb8a2f146a351c4e08ec32f1e051c24386170cc631742d441a987962fba0c5c4b10e420984218416b896210c416187630cd2098462d8d6f0e4247ecb0f82f5196a0f720a3c9b50acd00660b586cf01a200643e086b9028e023c3ee81a90dca10845fa8a5314a225b44c081cf013e0c841f083b7051e1e7ca99818a839f051c0b580d10d9e023c3ee81a90dca2fd4528898114a625f421080192386024c3e080a10d02088c2c1802d08f654cc0e790f10c1a3c6c2d483130249073e3e086b90f3e0a3c37283df03ea0eda0d4c16b0d9e00640a380d1011e1f7435c87c102ba027c0e781a914a606c444e41cfa1921ae43e08f1b11121a5414d84cf0d321a3c42f85b2835325b43e090f10a2e4fdc0c585550249062eaa1802c82bb0cc42038d190d061a620a3c01902d6)))) (q (q (ReplayFast.packedGroup 6 0x1924328865300b6240428185cd12460f2c9fb80ff04ce382c1fa80ae82c71eec44e889f0fb6192431a84950ac6125c23980770bda4fdc14d83da8267001c3dd87f10d7e1e641e986350c6e3f7424a85ed23f64fdc1eb8d15092e158a02dc6510ca6016a08accab17fa110a05dcb8717160e442138387145e28b451c8cab17fa23c45b096231fee3c1c9b08f830a860ab448380ba82131eec31b84071a325f2c24b84732d55041e00387bb001e1fc435f85b7243218d43cd83d3253647c47b98497093e12140df85ed05320afc14a843d06c6004c07595ef026606d206ed325170d02ee0e1895f05f502c642e8f4923f5025e56d8f8880b7021c238896705f5001e007827b01ba041c0a180a1000e1f04006888b013e183402d83b3012e160c326811480b7003c06e80070f82222c6468189001a041c0b381090821001e0838007011e02c405080d1001e050c086827b00f200540d381cf0c1e160c44d85cb14a6294452a83eb017623a44be8bdd078626cc7618d63147616a42f1906700b6078413e816308be2a7a0e7c1a7020e003c06e827b030a08dc00780dd039d069e0038015020e01e404780b101420344007814301ba09ec324864d0ca2194c0c283cb013e069c37282010466125c2ca4233a7ee003c06e8f94840311cc2bf41a78d5610845fa832107c2294c5288a55125a23a44b68bdd13023b0c2c2858719f6358c1db906705ba0802003c107001e001c3e0853a800f069c0838007013e01e405080d1001e050c086827b04ba160c2de85c1014a026c20b8233029109760d38107000e003c06e81cf04f608de372842104b9069e0078107028609ec32681a7046e29644788a511302294c4b68007013e01e405080dd0676073c69d86e506420f84a9484fd14ca0d0c1db80db2c0908de08380b1001e09ec11b81b1114508de058800f04f622740d3c00f020e050c13d864d01ba10840e786e4800f02c40838079014203440078143021a037413d92a9030a18342c1864d034e29444d985bd192a178c29e80a5013612d420b86e5029239a40fa865d0f52001c1c18236834f003c083814304f603740c2864d1b9212d437240b1820e034400780dd04f61f6c3ee81a706760a1c1648a51136606c40078107011e1afc05081430596183c2c185bd0bc6029427184b10322375405842cb820e003c06e827b039e0972164c00f04f603740838287001e347413d4287813e03443f181430c9a22640e786e507c2050488141a7820e0344007827b0fba023c35f87db0142050c06e92a9030a18342c1864d034e29444d985bd0bc614f405284e301361e643d08bf9030e060c23b81f78dae06420d3d325030904261658db2820f003c06e810903aa1f6c6c08727001a094c4328a2d1956041c13d81a708462fd404b828a83ab1f044458c8d03121ae43cd87990582314403b41a7a1823bb2084c107002a003c13d8109034e094c7788864834f003c13d81070212094c0d385bf2285073e72b849708e64fdc7ca41a7974e03245d24109820e005400780dd04f60614084864d0b7e450c6a84109801e041c13d90c11de202b2083c00f01ba041c6c08755161100b63e0879b0f322a64a99802c820f041c0848a531a5616fc15a8d908213041c2df8108830b4aa424b847323e23e52084c00f04f63bb415a8b890212003c3ed83871b2228d45168cef17fa2c2435f800f04f612c40c8900d1baa08c45b084b503a90426a4e8107801e037413d81070f8200346468d8111162d443ab80b916ca20cc9fb4107801e09ec0848a2d1956041c7764109974e2e8c39e8d90820f003c5d3827b0fb62e8c39e8b87084e36441c38a2d17fa041c118819114f9041e0079743096a3972056c29d1b21025e9fa852b092e3392033d61316d22d5457a889d05b613b2023c39d20b90066023912a801f0064463806703621eec007888b015a10d2007d407013e0c7c12980a100f2073c04786ab255a1b941f080970b0624b442c88a5001e3c8c37c8983197a09040d383b7179a04f407f913f18fa248a033c019280e07dc04b80ad02122e4c5df8b5d176e160c9568b7100ce041c5a340ada80e1eec46392ad0d72323444581851e2e02b478d42498f3e12ec165923a821300640fb8097280e094c3dd88c710264ab4a8c93230456094c4c58a2d07225c4443285c30b8e040c08484ed05fe3e04b378b7a845732ac5fe815d1dda344c18c92eb1a4e0dbc485823f0e0e1c0c380845b06d107de00c81cf8f761fc435f879b030b231c6bc88011de505766558bfd0632490457a41079726006446385c31706171c2bc8775165e27a402684a9003e138424c8dad020d04263538b5e820f3c5c3e84103a6e22d4a056c2cb22fe1e7c91d84ba812f231c21a8d7881130de412993d1070501460a984690941006602880d10d9e025c00c81b10112023c3ee80ad013e094c18f8c8702921dbc3e086b9113a429c0e78a5303f20f7c7d040ad80a203443678089011e1f740d8809700321f0435c889d02ba294c37280cb1c8606e43b781488113025c00c810702050146044809700325464081810926460614b468051177e55ec5a3405184a602b46a08050830b042412980890032025c08186b90f821dbc28e81cf214e360437883df1e2e222476a81f9091a59b40c08161030a45746df8bd90e6228b490a8cab214a) (ReplayFast.packedGroup 6 0x23c00a86ab01461b940fa841d152a243c4cb890d125a27bc4ef898b136230f44c1815b01761e9c3d480c71eaa359c13580090946117c11e864f0bc5031e3ef8817102a11c4349845118e602da05dc6ab0b0624b44c1890d187a243c50989ef13361b6c70d848704ee44fc15581d9067d028e00680570142001400381430b7a029408f802b00f6101c19880a320e6271406393a900fe004c7058e79095a132c0be918b082a4e4426c400d80ae02840028007028616f4052811f0056003440186bf0962105c0c884c510fe1b5c8c58415276e136c090811a81733edca3b801d097502de325839280af0014003811f1612015c02080690f821ae404c828b019610741938727016236442df8a191459015e0028007070e00ac584811f016e00546c88a2d14722ff44788057051610741938dfd01ee02e463f85bf016102e61d1804d205204b433d81b700fe4374a05844e80af02dc00280071612047c01584070662028c83989c5018e4ea403f80130d8e382c73c84f10cde190c8c5951d00ae03d205bc0050056001c5848803001a064417a828b046236445ff85fe81632e2cabd8b3680d30104217875509222c048f880688133101c2988dca801f1ae44018155054e1e6c36b897126ee11bca9986bc801b101c19880a320e6271406393a9002630a40068bf90a610036198840718520b6477181e902f2382a003c8bb256d0016002800f001a094c003810d02861b3c050809f0c9a183c9928583063e1704bb693a314a239140f189b30bc6325423180b7032e237c02dc92301fd001e00791a5001a094c02d86b9000a001c3dd800f023e2c24ad084ff006e1d9cb9e8427063e429c37881f9091a02642df8ba52af62cec28e837f01d205840c0818321e1026618f842714f62e1c06e8b8b1c8a294c5288a5920fe59dc11f896d11e214746928d3b015e08b4073400d80b61ae400280070f76003c6ba800d0132050c36780a10c9a183c992858314a226cc2f385e30a7a04c4271809b0f3e48647f586d720da1fd4065973b080e0cc46828f990dda16f405c80a481330264003805b001e0ecc06587671611026602d86b9000e1eec007811f16120a2c3b393b30162346434c82c70de25964151848d02fa01b202dc005000e1eec007809900b602ec0a186cf014201e4326860f199a160c817810714a102eeaeb91a5070e0ecc4098b0905be0c9c05d9757045628b204cc09902861b3c0508079013e4c94326860f0b0629449d1810793661aa40ab91770bc502668d2810716120b7c04c410784a6204c3268b8717462d442c1831f020e5d5c16f8b08820f109c5178a2d137a1aac0ae405b800a003c02d81430d9e0284372864d0c1e160c9928407066229444d985bd0bce14f405281310136341470585a11a2a11040d780b98b723b8c2548d8480b7003c145800f234a016c00784b50133347404c8a5280b7003c8d2833d000a003c32686550cae2a0c5c38ba30b060e1c21384b5174a1cac3558865086628bc5168a391566242c6a38021137a2ff4478893b124200d424095a127b61b7407f92d726ca4bf2002c0050d72001c3dd800f0212016c083809f04a61b3c37283e101721da428e91c3214e1bc41e8973d03f20884246837f179a052c4b4816319564412083c0070f760014084805b001e041c1f48769214e14741e8822123861ae4378848d2e7a0dfc0a581630c9254648d288131fee095c27f4107801e0a2a02dc6b90f76003406587671fd60f4ca998f732bca0452002c05b00f2028436780070f7606c4083809f04a60c7c00281090dca0f8444f825914a6294452c828f12da260447886411cb643845328f2500425812084c0070f76059c00387bb0c6e4fdc70583d10266042468a82a107b64dea084d3f707b20a6c08a8892800b016c083809f063e094c0d8807901421b3c0078143021a001c40986490ca2194c0df83cb0212023c35581330dca00141f081891306263c52983b7089a2fd417082a919321a42099c7bb0c6e4fdc0b1826705360fd485a4109800e1eec00787f10d7e04cc16f879b0f321b948b183e90eba2bf4319884b062a0a92083c05b036201e436780070f76041c084808f0dca1aac0d38379070602f40c2847307a6224c1ef81bf113e40bc52885810c2906fe32483cb040106160c287bb23e23dcc24b8077062a103410f8e4b06ba1a34075885d21da0fd47f58284834f016c367800702121b9403c8107011e1aac0fa81b10142003c0a1810d1026047c2de80a5034e227c8178a5314b2390c4788e6d20763c1c1e7823f01ee052456583a3009a258409681b705f5069e02d800f028602842de80a50796047c367800702121b9403c8107011e1aac0fa81b1021a1eec32486890ca2194c100818923e23dcc4c7849708a601dc17f8e4b00fd0626721892d15b639b20b3c47307a61a8c57083d082c708042508115892e01da02dc0071026003c58491a505be0e1c213805b051602ec19385bf17462e943958d9108660454516405b801e4694213800f1612001c16f91a500b616fc5d18ba502c61cac770405b801e001c08482530f7618dc58482df234a568408f881314f62e1c5c48b8b07222d345178a2d14720c7c6a38d4b19562ff447883cf06e230c49ef805b11461f6c3f38635092a47ec057806d157617c4377840507be168202dca3911e2)) (q (ReplayFast.packedGroup 6 0xf2c6718637013104b60158b9282070ffc67181711971006e015801b0206421a090c60d0942046e0a68f970c6d040e000801b176a2edc0628baf150e040c2bc811b0e4e304c2e38b25009a27a427084a91b5a1264294812112ee2c2c094c59b002d04860008bb519be000c1678b67285a00ea08dc001176a2a1c129811590ca34ac21d4109879611142bc869f1bea128200dc0c50206006cba68057069e04241298864821328bc51a8a2d187a32ac5fe85c31706337c98184bf2e9a351c4a7811480af0004a70401b820603142bc81090036015c3938c130e5601345df8a8b087613844b6847b1cbe0bb436986cd0b362b6202bc0c50206042400d825302362efc3558a9b10ca28bc6a38cdf0912573c25f930311f62b1c02b411b84a603144328a2f1a56351c4a7843a822b1aac5fb811394be303a00dc00117962ef400086ab0e562a5c129810b10ca28bc51a8a2d091230f46558bfd17ee0c7c4de85871596297c00d4109820603141298109020e24444328a2f146a28b46a38cdf187a32ac5fe894f097e4c0c52f85c703fe2c9a084c72b284d041e0009692820742c40008b5316ba03140818b5516b629bc1298865086628bc5168cdf24ce32ac5fe96a50196404c55182bb260a035c47d40cb84a615e45ae867f088a139c8918f97113a32943ed926d0be24c8a062c02b0196027c06280f500f2052400086cf018604340d885228197000406280cb169a2e245c88253018e2dcc3a18865145e352c07a91a11cbd032e00080c50196094c2e180c701ea2e045bc8a77166a03f63a28207072e28bc6a38cdf1a96122425f930324d240ac47d83370b3903d63f8875d0c09032e06580c481d311141e585b48197170c5a580c7a12a1d6c1d687fb1559031616f8124817712cc1fa8562810b0fd404240b7888a06a2058c6af0db5017e35f805f0ec612c42369798815f192432683cb0b6500ee1e584050075026630684a080d34294632903b064e10b4094405f87960b0c35f856b014e044c9ab83f504cd00ee26e84a102a6004a016c3cb07ea0e1423c400d879612cc250868f2b1d002656186d8800f2c9420b8b78800b0d040f24001800a00ac0008005000e022c03d802d0142034400681430b7a029401d86e507c21f0435c8009011e26a40a4876f214e14743788d311dc611ac24882fd097500ee05081430b7a0294002811f000e00043e086b90c1647fc26b807f005e14c4bd480130812102c75881052cb24c9cbb785b90ede1352016c00704a60004002808b00f600ec991802d16120a2c20e83e10012017c2df82790162066490a405f87c210745d38b87053a02b45d28583197248545178a2d1472491406d8d4b17fa23c4191402d80760004003800500f622ec016403b800e0004002807b0076047c58487c10d72182c8ff807f09ae007424a8ae1005e14c4839918b2f5212ec204840b020a3ac428d9659264e16e4bb785bb09a900ee5158004805b1f5c78b87c10d72075488f8cf710120b04124401b923e2acc07f82348013000435b8007000a1f04401815522e654cc308802c80030014003800d000200ac0a180a10b7a170408f80790116034400d801500be023c355807b0b06022c129831f001233b4870400980120c7c32d8a1513fa27844bb807b0c1e04340348abf0076192c3ef86931ace209c223849d06e203dc43f97a50b7101a618f89fd13c226344bb860f0b06193c0de84251bbe1a4c1b88819103a065c07e8d671622242422f89ef132a179201dc60f0b06089c55f8ab3120e242c4fb88e911fa29844908cb7090e24142d484e901b63d8c01d405f811e022c35580a100f6160c02bc31f137900a6362849d1f69006e06885bd014a01ec2c18079021a0dec20b84b1029208bc18f8207061e006c4a6893304c5006e1038d471382352c586802914ea0d1c81588fb0b4e1672004ccfb1962015a000c007001a094c002808b00f600ac08f8b09063e00042c185bf17462e9c5eb8a2f145a26f45fe86ab01762e92000c08b063e5684584811f0056094c03d8a7b170e2e2415a8b8d1b2228bc5168a371a8e352c4d98bfd13ce0eac05d8d3917160f3c004858b0b120314057801b00be0704000845b11b2242c05b80c6803736445178d4b14f65684584811f013201a400d40c58bae177c2ee851100020312004c02b056a36445168bfd04a6022c18f811f161202ec0048a2e818f157c34940af9b2228e44788a3713ce28b45fe807b031a193c0de84251bbe41cc3498de1103203dc651849d10fd02666c88a2d17fa0c7c1e78a2f1a962e346a383ab146a30f47618b8714f612f404c85030f4e419c7038e1b27b62a840fc91a1121611ec23f83b1009a268c252870d046215c40578ee309520bcc89b4099957e28dc4f38a351d8623f405b8aa10d26026441340bb90061afc258845710fd028e83f8659137902662238449060101a61f0828a80af08241f98e5a801b001445d807b0cce506c77b91150cc21d9477181a5074a3bcc00e86a109763c6c95795c2801334e44de4007800a01ec19e80570142160c00386c91e8a047c0a1810b0b7a029402080690292023c283823b00561f0435c80d10132159418786e503162a044bd83e3152a33bc3598e2104c6012c107893b11ed001e02b8079000a01ec0508583021a0cf4015800701a2050c30785bd001a) (q (ReplayFast.packedGroup 6 0x48f1401180020042113c0012ab5013e000804e80930004024421f80021182107c00126b507be00081ee8413000418d41ed800207b20e6c0010399081e000963484070004b394201800259120f1c00105110786000961083ab0004b8541cf800251a20e1c0011b4d07060009548836700040d941bf80020c5a0d5c0010355068e00081a2837b0004ad141a9800250e20d3c001152d053e000814e819f000406740c38002030a0d2c00116b5030600080c0833f0004596419980022e420cbc0011785064e0008bbc831700045d5418980022f2a0c2c0011701060e00087d8830300045da417d80022d120bcc00116dd05ce3d8835a82cf064c1aa4163983a045ca30415b8f5e189c73e41578e5621945168cab146a30f47408a2f24ce1aac6a38cdf02aa28e4478815714da10ac988854905f5055e39586ab17ee3a040ff808707f6259c1388ce282ab1ec443d82b70db5054e3958865145a32ac51a8c3d145e054c1f890d482a7337cabb872b0d562fdc607814b885a2a420a0c865145a32ac06b88fb07f64352053c0010ec6029c21c848a82670c84661412d8f56187473e4115884e1ad2089ccab084e347444e8d13033a2aea02ec001152e2dbcad1832107c2095c5fa8ff71a2605042768e51089e0b6c64c895f062201740308a6513aa120a07ec4270dcd001e35f87f1000e1e6a073c3f50f41038e3ae8c5b0fe2130c1668633288e0984b9740b180ba080c1848a750696115419281c52776039a04bcbe30f4a2f5c5178cdf10f605cc5168cab25da28d4761873d189a187404b88fd0632031204bcbe30c3a2f5c5168cab25da2ff451a8ec3145e26cc3d2873d056e0acc703882310a62154356926d018a242c4d58ac3128a13acbe9836f06e6226481f401b97c61e945eb8a2f19be21ec0b98a2d19561cf46268c350c3a006c47d92ed0632241a00dcbd7146a33bc7618a2f1a8e1cf415b830b0dc220a41bb84c71e51001e2bc875b18150016000801b000e01e400281ab01a2000406180a100f6023c35587a5013e0004061831f0c7100161298007000a050c05080790036034404f85c1013616f40528097082e08ba04bc00101860c7c04c809b0f4a050c3118879148a16f40528113012e105c0a4409792da23a410380b1022900161298001000e01e4061801b01a21e94050809f000a01ec30c8879148a25f44b68097045e079409684170135025e0008007018601e404f801b01a21e94050800500f6186443c8a45022628fc4ca8a471d86390c4b6897d11d2160c37d810d0b4603f44a181ad0dd213f418f8ab101c6036c31c824315d61ab477e925511f6237412f89291d79001600d8005012d04b630c858301c237bc36a85a881fb2b2c07e862d01c602642d483250902236207ec3c111fa0ec4243812c812f000404b8a51142a25dc00386cf00f2030c00d80d10f4a028404f810d01fa2914474897d02260c7c93692ed0132031447e83b10c56121c2c3812d81b616a208ac207219e40ac19b40fd80021b3c061810d260603f418f926d25da0312089c3fd0412465207ec4bf24b223f2062cab30bf235346be40978002001c03c80c30036034404f8cdf17e5001e000801b000e031404b8b8717122e445c6970b00f6184c1298be2812f001cb4d801b012e03161298001018a2e445c48b4d00362e3453d8007170e2f8c5eb86270c2618a45178a2d00f6337c6558bfd172612fc92488fd07023e1455940c5800e5a6c12980fd000e42e408f8b090b7e105c06240fd80020c5c003c0010036001c5a68b89172240dc5c640078002006c07e8a87176a2d4ca628253000e005467188650c3234ac21d858c800f00045d88bb50226163430c800719c5044e5d88113000f08bc3a485c7000d044e0008bb5150e045207ec01b01fa025e00a809700f6022c1298865145e337c167800110ca28b403d8583177a1aac7294097800200542f9825310ca28bc51a8a2d1a56351c61e8cab129e025c81b8cdf097e2f145dc92670d562fdc57f409784a6025a07ec01b01fa022c129812d00020a244328a2d17fa171c2e18b2d1702199c25893e31a6e0c7c22b40fd803603f4089812d825a08bc0f284170e7a0af2096c25310ca28bc66f903720f60b3c05b4113800203f412986fb00362a5c1448bc3179621945178a2d1a8e352c2448cab17fa0eac976831b063e17dc52f8d1321c2241c04388fb128e2c3412140fd84a600045ad801b16ae2f8c30c90e6812f000400a8865145e351c4a78a2d195628d461e8d2d17962ef4a56889d2da6226c355819f0a7e025a00dc00101fa006c00840fd80362c24129801b01fa2d345c4812d00022e445c38a7b05be2e2c3958865145e28d45168cdf187a32ac5fe84bf1f1639bc08940fd80365a6c00d90b901fa16fc5d2802b00021aac39585bf15062eac8d28865145e28d45168cdf187a32ac5fe84bf26062fdc50f8c0e81fb000400d90b9023e16fc20b8bab018b2a0c07e8b3a8037094c00d403d8002030c89e86de8037031400d8079011e1aac05081330002027c06181ad007a0d1493d89690b32243a01ec5a50b3600f2099c01b063e027a098c62b0dc502661ff862d01c649ea00dc0c500362e2469c812d17162d34129800117221cac53d8865145e28d45168cdf000630f46558bfd097e2d845fb811302be3dbc1ff8f97088a) (ReplayFast.packedGroup 6 0x19c02e80990146064c5bd8b3f07ee1d3c67186191715028e04c806700ba095c13181250cfe042c058861907ee338c2e18e4e8133019caf0806700ba095c03a81850e6e21945178a2d1472352c65588f125d60c6406b892f12be026412a867f1026042c104819905f60c7c87081c480eb01d42c185c314ee05ba03acb7300ea1cdc7be406780ce0ecc02e80a314de06945aa8b4d0c32160c0548b310e72011c6718e7d145e28b41fc83fb138226cc65592eb211e0c640a08ab30a26142449390ba8153095c0b080048147095c002805d014636fc0b081b3000a056405485c710ca058e39c8b1682b329ec0ac41618ece15e435c87b91ae641b4a1687991096004c2a6827509bd04ce53d8a2f145a28e466f8cab11e23dbc6e88bf125d6035c306861d0f4623ec6f3942d036e098434f40a384ae001402e80a302662a2c0c98b8b167e18646404133800a095c05181b3000a095c02e80a3021619fc05885830152219439c8a6b02dd02a65178cdf15461e8c35c8d7320da02a2058ca7b166e0fdc39c804719c628bc5168a390c3a352c65588f125d60c64058814081471d9c2bc89e9095a004c3dc942c80eb29ec21d406784ae19fc033807500ba095c0518bbf03122d745b8980d2be2000c5178865008e1cdc5a38b8317260e6430c81c9020a01344c3927a814701d40c6805d014605840d381a5032606f41908163030a1cdc4328a2f145a352c4c0907f19563764099820726c2423c0ec813d827a35a20b1c161034a028c1f08321037a064c0d3807500ba095c0cc85830b8e08840cf8669089a113c0e4810504361ce40be804d087a049c7b481b482c3028c02e8257000a1b2440995f102c229bc5aa842103a62d2c39b816283a7108400285790ece2d3430c90131b82292c3ed88f10f722a242264161814600143648003131a546411e8a8b0d6a25b407e40a380ba074c5a440998b9e067a03ac2570cfe01d4033c09f00ce1b3a03ac0a300ea06940c981850e6e219451785c3049101d605196f7014602643068075177e2dc45c183ed0e6e338a03ac0a30132183414183ed00ea338a051c005013218340b0818916ba028c5b8416184ae00143b3809900ba080c0d381a5032605e40cc83210b0606f41f08221089e11342e381b705fe067c10d873902fa27a402684ad095213940098233030e058412282172e19086e2c1832110ca32e45178a2d01b640d483f8cab0d66236456942038132183402e820316aa2d245a685832be257e46718dc1148a1bf4991892c840700140e980a39ad607e46b940998132017400286c91026028c5378b5d034a2d545a48b4b0e6e10840b1c8651d9a28bc51c93110c3a032e66f88f11d26481a051c09901462efc0c48b711706000c39b8c848147026402e80cb034e064c0bc81bd030a0c8439b8865145e28b44c08cab04061b0484793611fee178409e80a31215032e065809984ae15e402e816316ba06945a48b4d2be21864210962f01321e120b1c25700ba086c1cc800529f60c8413895f1000636fc517886502c6186427d86fd1b81058e001898d064229ec58f842102c5086e02e821b177e06245b8980d172657c4001861909f63b344bb86ff1cd9086e002825700ba074c13886b9043509c619087670af2064c0de819907c2160c11084ed089e0bfc0db869f0f7241b41b54221931e262c695892d1956219437e8bf48437095c02e800503a6000c52891050ece15e434f81cb0f9e01fc10d973d00ed074e0bc8b6914e62d84090c58302dd0266324922880bb095c02e80050d6e1d4404c80b7024902661e5882d007e03a202ec05d01321b3a02ec05d01322efc5c98257000a11141e58121145e170c43285c7008e2e0c3938b2f168e15e427389e9009a1f3c25684e500ee0c54110884b03a60be42ed4121879611140c48b5d19be04846e8409980ba095c00287b902361ae422283cb0942099c3068419087e15441fa85ed053647ec3ed869907ba0f7c20d8e6106fe06ca02ec257000a01745df8b9303121b3c5ae8b71000625dc51785c3170615e43b38399008e2d1c222804d09ce139403b8efd04420c54118970c80bb095c33f805d013e019e04780a10dca030c0018a51131a0fb4190810d01322c142108bf51ca2113c68987e909a50176409805d00ce5bdc409805d00ce032e1418003145e219403ac0752bc101760d2805d04aa06ca033c067169a032c5aa426b8c1a48a2065cb4904ae09ac5988739008e3b34516860d19562ff40849361019509ae00286b90af211142e38b190b76139c248837e80cf57c4409826b10ca09c413b8003131a294403a8e5100cd09de5b48047166509c61358865000a1ae412b8445102609c40018977131a294403a8a5f00cd09c62bc8b610b8e5cf458d84e706fd09ae5178d2b1a96324c21d426380ae066212cc7390e6e2cd2006c4450019095e12c800504ae1ee429d425d9612047c1e583ac84b30964002825712aa2a64868425984ae0014584811f058627aa0d9c2090365095e00891a504ae2e945a88a8303162e1c094c12902dd095e2df8b4d033229ec5c583f7084e13e416282b10e02338a124c19900062d8211ec0030479090e2df8198847b28bc03a8864846f20d434f42358336178a0e6d115138a5ea4bd281cc80eb000c4bb869b0e023192000c00100e908ce00084cc845b))))) (q (q (q (ReplayFast.packedGroup 6 0x225c02e802501a2027c08680c3003a1bec0d88005063e005c35a86c912da390c07e898d1316337c6558bf11ba245f49768d1324da1eac0b88ce6804b094c012801d00ba2d5c01d874916962d343a58b31082e5a9201dc02500ba2d5c0358b31061e022c5ae8865145a32ac9768a3911e228bc66f81a514de448c98893631a26227c2298a6d007501ae00e802500ba022c002875716ae2d744328a2d19564bb451c88f1145e337c0d28a6f2246227498893631a26227c3ed959f012218cca23818d007705ec0b189dc804b00940cc8057004a00ec0c4801d2916001201dc05d004a065c002801d00761d2c3a4817d030a105c0ec822680770094213801d0332094c0028865145a32ac44e80318fb645cc02b4025800a007402e8031004a02c401d8749040a2e0c5b985c90b8e2c740e98b08807702c4012801d07ee094c002886519c628bc66f8bf10f4600ec03d807510063f7424a8c3700d500ee3d1860d003a01745c9808d0c3200ea058c0250062007412980050d6e1d5425880b1159219145ed8b47166e06d447740b1803a1d5435b84b10e4628bc66f8bf10f4625cc4f2948b073100960188253000a1b2400e86fb016200943a48b7314ee085a012c25310ca28bc6958d4b004a0452058c01d04a6001435b875522e612c43ed872304620c7ca5f4031800a007402e8031178a45740da907a811b2f1454d8b8316e21d245734031912e0fdc12980050d92007437d805d151e4f3c35a831f002e13e44b68e43006250846f080b51316043c089405fa5da058a027c41700bd007602e80b100f60234129801d018604340d680d1011e0c7c00280a10d920b3c30c84fb148a291c525956f078a1ac43598e431d8623c406d80e111ae236449c891f009e032437f836f01fe472a064c6b3022208341dd80c914b904469b192fb01931f7c12f404f8f561eb41ac401d8162094c002801d032601740cb807b0332160c04693d70d720444364831f145e41fc4de804f07c205e430583df019214c42e181850b8e067c081c2fd0bb5013e35993d7146a3b0c18f8731034e48541d08cb901b6236427b8aa11bed007612980050162023403d805d07ee040c5dc8b8b1b7e0b3c30c831f148a338cab783c51c8634acb2f80d30b7e07e40ac80ad009a199c03f812916d200748fd80b1011a0c7c129857104620dbc8e5841b01ee013c7588127034241ca094c25301620234081831f07ee01ec5c58619078a13ec0ee82cf149623c45228e4312da0014364841d284217fa081c0b1011a0fdc12980050d9201ec094873127ae04b46718a2f146a28b451c86190c3e337c6a58ec3187a2ff44788a7b22fa2fc472f82ed063e05b4081907f069208ec14f4129816202341fb825300f601745478b8d059e18642e3831f148a338cab784fb1c86036c35886b30dfe23641b791cb123e03fe21280fe82070ba41c740c980ba03040e6404f80ba027402740b180ba02c4061810d013e06b4068808f02de1b3a058c05d04a6001436480b103122d745df8bc515361cc49eb83f7063e28bc51a8a2d14720e8467192150206337c7618c3d17fa23c48be8bf1079e1eac0b688ff11fa3d5449e8ab3041a08ec1e691dc816304a412980b1040e001436480c915162e2c10bc427063e10ec00b85c712da390c06d80fd1bc2044c4c5412984a602c4103805d17722a3c0948b8c8193094c064416da0120ea40b688fc82df1f740d8816f002e39842cf80a08163017410480b0840f01745aa91231a822d5a101c7ab0ac23cc209bc4190f8604da0f4c3cb088a1544312859683b310c425886692f35074e3ab8417291218020e4d0952f1a45ca0c3cf5f030d06d63aa89eb22e612c46dc880d23fe3ada01dcfdd007506ce5168cab145e337c8b989e50fb60f2c01b889b0f4619340c3caa3170d05ee9248ab3237a23f20b1cc4d025a339a0b0c19f0b8e0662013c29b0aa1009601280271a4905665648bd9167d04ce028858f0025048611f8f5506e603ec55041078486062a058c193015335040cb405d84a60172051ccdf23763e0c0ff405d8056017204cc2290aa622ba03accdf202601d204ac613170d01d61248b4c80bb001402e875104ae01d43348095024a15e425884312879025633480950ea21adc06381c9020a18042dc948900b2014c0f4812722da4c9c0c382370d4101d600287510b5a1adc3fd80131e0a36dc8b98eef15fa0bac00287510d6e01d43e6849320ed01d600280678ea2212c1398ea480bb0174033809f0d9e023c08680c302420282033c05d04ae00140338075177e06245ae83f7014606242bc87671726186467185c70e722cbc0548b4680eb0264b7b80992bc2026402e807504c50266033805d04ae001405880991b7d02c612b80050ece15e4033805d016206cc0cc80a9020d02c612b80050ece15e4033805d016204cc04c856e82672d3405496a48163095c002806700ba0fdc058809902b2186467185c702c502663b385790cd20724082869f0b72000404c84d120f902c63b38579015202c409985830b8e299c0b7413387ee2c7c53d84f9084e1c040bd40b187ee21946718619026502a633481c9020a013434f800101331394b6b812680cf01740338bbf03122d741fb809901472e0c39b966b19c502660c48b5d07ee017412b800517261864671873902c22d1a033c0672dee) (ReplayFast.packedGroup 6 0x425413d93370515049e00191732f1a12c43aa86b71d522f6c24695788223044400e80b9002d04563d192db10ee1e6c20e828f064e0eda05cc8030d7e01ec25885691eea064426280c10dae199c3cd8f5b0a3e02e2088c003002e1afc00e84b1022a044443281d70e4e0bbc1174115802e12c435f801d016e09ec145804f045e21945168cab17fa403206fcb9301be2d82089c22f1cf904461ca8a2d17fa32ac5178cdf002e40345b092db154503863b184b105863b8c41640df95c62e3206ac0030d6e5ce204fc6192e9d01d600186b72e7a1d6cb9c8077096216b47828723075a041407789730b7241e43d1864907be496c8d2401d85be005e00e801702c1011e09c861b07ca037a00bc01d04c6000c00b809f003a064c0bc819700f60c9c0cc8bd90346160c5178041137a1aac0c0401d813e0074ba0801700f621945178cdf008e1864b754047813e0074829907a803b005c03d809f00ea457406a801d0ede414c30c8047148a34ac5ec9426808f000c2fa8878803b007400b866700f62b440238159145e28d451c8cdf1d8623c407086190b8e070a070c047002e01ec3a5812d003a2e2c53d8b61240e0f9c1878ecd235e05b422a860d2d424772023c09f002e01ec5dc8b8d0e721864023407580060354020801d021612f404f86c9002e01ec33390dd01c2056451789c119be04448d780750c32160c1579259202646e4b7783df00c635dc1939079133e034c318407580ea2e2a088c09f01c2056451a8cef145e337c5b48a7316c22ccc398930524b2388c11d835101ff23f457440e197722dac33991b11681035604f801700f600544328a2f19be53c430c8b611712464c5c640cb99f2000a023cecd16d5007608f81bf013e011cb5f8339145a2ff400e8c7e808f011c584404380862e9a023c003013e005c03d8041002a0a2c4328a2f19be53c430c8046813f00ac00b4075966e10748d840479cb22e1a012d499000500762df8ef90515005e00e8193031206f40548003003a005c6ba81a2803b009400e8047177e2dc45e2873100bb59ac7664047800600740128017008e2a2c5b48bb915c603544324047800601d400ec003002e027c40980252a3200745b483e7064e2e2c809815d147d0076a8c8025002e017400183e710261b246ba801d008e2cdc1939013045628fa02ec003002e35d4065401d88420f9c5178a39003a337c4789013240e33cc53d805c819700945398b6104ee2ccc30c8583145e28b4695873919c639f44e08cab07f20fec847831925d60504480845d0a2624ac2a3813e804b00940658bbf15362dc45e2873115cd032e0018025002e032c5458b6917722b7c57380d582b25d0412d8dbe8197000c0128075aa32005c3648d4116d62a3c03a97410e7209e45a0825b188900960018017004a027e5df8b712a320c9cabd8d75168d023620f92d2804b000c0468b8b2a32032c33f8813002e1b246ba8b3f013e2da45458a3f13165bbc8dc92071cf60092046c00301961114a8c80170d721ee46ba80d514a6390c695808d10ca1c9c39c82d50b8e0b1c2bc8137162e139c03b40d5888a0f2c33f8eed1a3a344c3ed87e90c6a1e6c3cc89dd07a6104c0c68013280a0a542a8853300ed032e8d280cb01c21ce406a915881c3005c0678865145e28b466f8cab09de3bb43d187db01c21ae42d7879a81fb35d400140e1802e033c4328a2d19563bb43ed8a2f19be13bc3d1876701aa036e35c83bc81ab000c6ba801681972da4b098ba507ce0ed494e962e819303ac09540b58e620af2058c5ef1681028e12c8b7b0e9e2cfa046cb8b0f163b9a045c767092241f203acd4110ca3b345178a39003a337c478920700bb4b5c012c515126d00762109310802f0074a8c8017175e2edc5b38a87171235040458bb10e4e304cba685bf1746000c5c485c701462c9200bc01d2a32005c5df8b9316e21aac39583e7064e13ec4328a2f145a28e49888d4719be26040108bfd11e205541db83b903be409200bc003003a546400b802515162e2c03a8727002a304cba696bf0af2023402e80a3803e27a2046c67f07ce11140468a3f13165bbc135844e804b007400b872b10ca28bc51a8a2d1a8e337c61e8cab17fa253cabb80250146023200bd51916d229cc395801710ca5b641718a2f146a28b49888c3d195649ac0ff401d832605e40c48181003a0664355872b0cfe0c9c4328a2f145a26f42c1808d885a0c9c6558bfd011a3fda04fcb69085a0c9c6558bfd134e02369208d1324da2772045cd4110ca3b345178a39262218ac065407587ce21947668a2f145a28e4988862b19be32ac47895771fee2fd47288895089901ae0e785bf03a901761f3872b164e0c9c02e8977131a4c3c81d405d87ce337c4c08cf3240e0ee43658ac4804b052c0a9908f2b660c9c2168c65055a41fc2fd401d832605e40c48181031606f43958865145e28b46558bfd113a3e0c2e682ac802f08b45b48a7316e22d9c4098156800b0cf4001c25300d60094050809f00ba030c00b86cf00f61864ab780e10136034c0d69013149623c4001800501a2007433381b5268e074c0a480d500a60c3c7f6812e800700143648025003a005c367807b00ba034404f80c30df61b94001841d12ee263482c80a10c3235ac7a3936924a901ae00e8025002e1b3c02e80c10ad100ee1e88132802f)) (q (ReplayFast.packedGroup 6 0xc003801700820e1c022857900b601f403a8b4717262efc30c873901b639f203ec00300821fc43b3809480eb000c03a805b008a15e40038041002e031c03e80c914a2337c55180db8f4601b2067c1c5032a063c64a406d80061d9c02083310d720b1c0b280952e7a0074b9d906d00ee051403640c98006001c0208017084e01142bc8767113a1f6c04ac0030f721ae491f82c72fed01f659b8739171501d6001800700820e1c4328a2d17fa32ac02d80450d92204c08580c700ba2cdc0ad8b8a80bb00144328a2f1366337c4e08d2b0216005c1d985830c320abc551901305764c1449b845d0a2614242d49265016619d202dc045002e016c00340238aa2008a02dc4450796135a022d1a500060114003804100b62cdc39c842700ea2e2a02dc003008a001c02085bf1676109c39c8075174901160018007002e011404280cf00820e1c3b388651cfa28b43d18cab084e22743ed80da808b000c067804106621ee435c81370236007402e83d101d604048364007800e066402b800703320604064809502fa44b45168cab145e062408580450412344c03e8319018e064c97586ab05c62404010805a80fb02540be912d145a32ac44f8649113a1f6c2bc84e7018e000c0be80170662064c17181371f2e046c31a80f707a23612022c107000f001c78e80030192001c534838710ca28e44788a2d195628d461e8a2f19be038c33f8017008a04e46718e7d07be1e8c15d81330d7e1fc403e8d1101e2181a099d6e31a8e253caf08319026504e608586190c3e187453d8b892d720c6447288fb084e347449a889d038a0d5a022c00314d20e1c00b814b0272338a003c0e30192005c1d984bd02a60e1c0b18a9b176e09fc1818b93145e28d42c1861919be26cc61e91f71cfa4c1400387af02e62efc1c488e513421aac4958fe9137a117c0224163897a204c0638141870e042c6099711013e28bc51a8a2d04de351c6778c3d19562ff44a78141167a2ebc0adc23b06324bac847842724720b9497e4141870e338c15d810b06320fec0b981ff11ee109c59f8af5009644ac44e409f9826186430e8a7b166e2e2404f8b8b2db210a40a041538006038c00b811b004610642a892c305365f2a09cc3df023604e4011414b8296005a011c0030662008a003c7a3000d052e00183310c1a008e08d8137004504e601397ca81c72c248d280c901c60b7c042838718265c441378ce3145e28d451682bb1a8e30f4655894f01ba3474b4d85bf0cae2e94099c3fb03fd038e06780c902661d6c071413398260e1cb888a2f1a8e253c51c88f1145a2ff46558a35187a109c68e93111a2604cc0a985bf1cf62e8c9e58ba525fa0674607413398265c445178d47129e28d461e8cdf166e2e245c38b8b2db2056c11c8af6819304cc0cc80570006005c09c83a3009a1dd42bc956313d20a34270807708ce10542948ae12696032209cc107026704cc09c8f1d029603d4ba6414b84aa204c1c380f52dc621945178d472bc2253c0ab4139803e04ce58491a51026095409c83870b7e2a0c5d184170295008e1e8802302660f4c71a415d888a1baa09bc00302360572071c003002e046c0ae8003002e046c19883d1026e5f2c2d08d111a2a110413381af0f2a1e5c1fa878f01c617b20aec2a31c161b1c96187bd0c7d054e40985bf04ba0e1c5418ba30297055c5d2413984aa29ec5c4838702ae105c5c541378006005c1ef92c30aea005c08d87bd07a61a8c42382670c1a1f6c3248e7e803729ec59b8b931712027c00d412982522a3a088c731288103b610785c703a9038e07680028173041401f88830ff63f9200fc00313d21dd400f4017870e005a04fc39d166d02561ce817c80bb1e643cd83bd07a6104c338949e805b11640f5401d8ece3d2200bc02d04c6007400b80b9005a098c016818902f2005c02e86b70eaa06f419384b123f245ca02ec02d003a065c0c48179002e06045eb8a2d19562ff4189401d805a0074131402d805a044400b809500f601740938a2f19be045404f8878819b033c33680cc81bf0c640b14095802e0444016805d024e28bc66f80df0f4621e40718094824f000c35b88650e4e081409282ef0446016206fc00300ba00b40888017054e0814432809501be0a0c0018111005a005c153820510ca28bc30c89c10b060abc5168bfd1956049c571923c812b00b400b8095025f000c1e58ca7028d04563d1800f801e000a02ec02d002e1d4406a8955114217f2016c02d002e200c02e811103ca21945178cdf29e2260435f8115240e0a0a016c11100ba00b40f28865145e337ca7880e38c32037e53d80de80bb00ac016811101c629a4141805d005a04440718a6910ca28bc66f8283240e28e44788a2d1956204c00b86fb19e6052c30c88772c4610847fb844d0a860b6c17b40e3802e1fc43ae86331dc6038c04a412999525e3a093c0170df62f140938b6a812b044458440858c320252016c0030222005c35f83cb010a000c00b83cb0252044435f963300f600b416b849a8253000c00b81110fe21afc1e58129010b283404296328253000c00b86bf0c6a58ca093c327085a49049368af48223005c0888127000601ec3aa86b710060b1c7cd93770e3a228425784ab0cd5049e001801702221d5435b84b122e61c8c3ed88072f1a049c5808521214255c41a681510f46) (q (ReplayFast.packedGroup 6 0x4bc0018007004a0e1c73e88650c1a186430e861f145e28d45168a3914f62e3459b8cdf1d8632ac478830f1d96280443d855b0a6e0fe447e804b04be199c914845280a3006c003805100275d04020801280a3005c00d8025008b1ae401bc1650346054c77140258006005c00d80cd039e0f7c012887a8007006c3d18003001e000c021801b0f4600dc00b800702f603341c38127147223c4102812f20f61adc0228ce307be0b9c34c404b94f6017c5c940458c3221dc59b96291725000e00380450006004e08880b08007011400b80430036001c0018093032a3b8c00981bd0cce13ca009c007000641ec1c38865145a32ac02585c31716438c5c94003802e010c00d80070f46004c0228051070e338c1ef80cd097a012c33393a909ae01fc128885b035a01d40018f0301ca5a72025c017000e010c00d87a30026042c022838700a2338c4328a3519de01ac2c18a2f13820abc51c88f113660aec33f805d0f560fec47f88e511f224d402580cf060e01f45df8e23168d01f64328a2d1956037a02ec01b0d920172035c2bb14f62e3459b8b8b07f61eac07f8e2280a30e1c021867f000e042c30c861d0c3e21dc53d8b8d166e09e46c887ad061e28e447288f1126a059a022c01700361e8c066805300ce01040d781c703ba04e2009c0cd00f611140a780130832154408381af012a15ec09b97b3023a06d414b85b90dee119c075401387961114066815d09420144350869d029a14642a28107035e01dc0098123012a0a4c0b782d08037010c33f8007002e011403580c900fa08bc1c3811310ca18645178a3514f62e3400d8b89166e337c7618a010cce3c9c29b919f268e1f6c25e8055186e01cc556407d819201ac003841703ca01f4022800700d6105c0f2907b00a609540648043002e033430c8a7b17120e1c6c88097145e2e4c66f866710f64d1c1ef80551dc6016c07140c980d6010c00b87a31fba0324130909517de00bc009406b808a010c33f8007002a01ac08183870226219430c80dd145e28d453d8b8d171234e45c5830f1a8e337c7618cef187a280436c96771c3609a4263919e82070114003806b04aa037400a807c81bb001c00a86190c3a187c53d8b8d17120e4469c8b8b070e28bc51a8a2d1c0e351c66f8ec3187a2ff40aa8e1b11fa05c412f853480d7001c00a80450086005c06687a321de186406484bd00d60e1c67183df0576037443886670a624ea408140dd800e00541c38865145e351c0948a2d1956050402fc31907f6017a035c0c90f46010c00b806b010b199c04240c9800e41ec3d296e2810b014c026807f092a202483997a909823ac2035c00710e2011400381d50c32005c3d18015084e36441c39311145e28b46718d4719560aec0948d1d0632227432487db092a01fc02f907a808b010c00b84450796132400b80070086011400a806b00fb0e1c73e406b800e010c03d814f0796111400b80cd0c1a057402886a10d3a072c28c8545020e01dc009829307aa52d405d807d0ae1011603d80cd0f4607a414d80b903ae1a62021c06b00861adc06480070182005c06697ab04f6021402281870e4e28fc0b18cab050216fc06e4085800e005c060806b2f5609ec02187a302f6021401b8204810b01ac021838710ca06cc58440438192021403580431612105c0894043819201ac00380c1002e1e8c02181cd0d7e09ec5848417070e08bc21187db03ee1e6a0acc053037d044e00383870225032600b806b07960712056c3af019101ae00380c1002e01ac0e6827a80d701ac1c3800703be294c6958159293a02b20efc007084e22748a185bf218101ae03580411611077637b9533091e076657080ea80d7001c0608017039a001c03541d78d8e0f6a003c02b000d001600285d480074ac400141d386be000a0e7d2cd0005071e19980028083010400141c5aef2000a0e1cbd5000506feb7c8002837b2f8400141b59c76000a0d7d733000500e601c8002835b41e400141a5858e000a0d1cdcb00050686883800281d703ac001419fa536000a0ced251000506567eb8002831f5f2c001417b854e000a0bcc1d7000505de9a5800282e3001419a416faa1e000a0b1d6690005056e0e3800282a75cec001414baac6000a0a2c979000504e671f8002826f4dfc0014133800a1002083d2c300050406962800281e3344400140ef9d52000a072c0ef0005038e1ae800281b7001410540d586ca000a066c3310005032600280e48173100c0014095844a000a03ec219000501d610e800280cf088c001405b842a000a029c3a3000501160c380259dbe2912003c003002e0cc4003802500b601143a880c700a6019a022c04504c6005c003805b0af21ee4036405b820e01160228f1d0006011400b8331000e0094029805b0e4e028c0338003000e005c1988025008a016c05186b70e4e03543dc80cc80b7000c02280170662001c012805300ea1d4402d80679fae000c3a886b7066200946c483c90c023b8c05c85b101d61ff417581770f9e019a03ac00300ea011400b8331000e00943648813070e21945168bfd195628d461e805d14f62cdc5b98b8b084e0c64975823b27de30c442a832b0c4101d600b8007070e21945168cab00b601d444e87db0d7228840f44075802e106c0018331023647a40f4405b808a2c22012c0030746088c1998024808b) (ReplayFast.packedGroup 6 0x34745298a511c86143c1ba80f7049d007e00086ab021612f400f86571216272c2e9401f8006186468e934514a629443d18bdd0a1e1254386885b0051007600880230019006e0008011001a023c03c86cf04aa008c00d86570caa00740008003014201e435580a503a21cb4219890b156624f400f96431545007e00b80030f6205cc98283fb148a13ec474832901b631c200ec0530af21dd44f4804d029613840bb84a91f2e10540ec812a8037000c00080a10c32160c12a86ab1a3a4d145298a510f621ebc474892d19be00841949305003e05c419b80a50e5a1b72006c001000600340a4801b01360e6c03c86cf011e10a4008867f0dca10841f381b9026a25dc7218cdf1302263c5298cf31e4a02342ef8ca48037000400680110cfe1b9403c86cf0216000c000808f029210a421083e7070606e434289771c861f9c4c0898f1d123c92006c0010006006c05e86e5011e01e412a809b0062004433f86cf08420f9c22283cb003a00f4052872d0866003430681ed0f0a1f9c0dd89dc807b00042bc81090eea18342a881ed0f7e0c5470940318006005c00080a10d9e1b9421083e70d5613ec30c858320260cbc19681ed2c5e291452587e70fd2195c4be88f1008e242c55981f1127a05cc240803d0b52036c08c806e8037000400180a1002219fc37283e7011e01e435586cf03ea13ec1e58445003602943968433003a00c430681ed19e61f9c51f89dd12fe066c792403182ba1a3c0a3401d8002000c37283e71a3a58bc528860d1302150200dc5790eea27a402684e108ce10546d684b280230004008401780020432001c0c30003000c00081788007005c0018001016a00c200bc01b0006015c05180030e4e000400b86b9034a1ee4b9e801d0073041c03b81510071015e07e801a804b1aec00e401b800600943958030800700040bc80028027200c01580cd013a0122001c01b002e000c00080cd0d72004c0e989bb1c16014677181a28027004c01580011b2228e44788a2f19be02f400186b900f6005c1ef8107202621f443d85030f862e2c53d8b8d0c3e1eb447f816d00ae032c09240138026000405e4013800205e4028801280bf1ae406681e901720a6cb0c937280b703341e8815305460594122805b020e5eca028c05110ca28b4655805f21c600c202fc0010579016e35c87c30c7d015e59b8001163e21945168bfd146a30f4b3b8cf51eaa1c3c35888dd01f21c1202ac107019a03c41ea814d2d550146000800301fa1ae43dc801702a204943b3808b003a0694083803900ed012e9278048808b1afc06680b703d201cc05c829b1ecd010e05c829b154a12140c74023804602e4066811b0572008a001c003003700040b040078d7e033402d824727e1000e00081790036001c03d800300020e34b888a2f146a351c66f8ec3187a253c021826f1ebe18645c68b1f17122e2c59b8e1b0b9e4ec2021c001057a1e94012401b8056001a009c0011449001e00080ed0026000c000838d0036338c13782bb2e2228bc6a3894f145a32ac51a8c3d07f600940188007144900c60008dbe804b0004a2b401b813e59aa009c0170236004c0f480b90536063a009c001023d001e18c81fe8007000c03d802b000e186400082bd0b8e02f45f18b24800f000c015807b04aa000453d8b1f171a43bc5c48d39171625641cf812d17c6381c5178a35145a187c6a38cdf187a2ff40aa88fd02e2076c0904003800203b412a8001102602f46c88a2f1a8e253c00180010b8e2cbc5928157164d000e0008b1f17262e245c5839f02ad000600b80cd000e000c0cb800103c6004c3a5815902f90006012800100060e1c0038017019a06644328a351d86006c0ac80310401006e00b800100360112012c7a3003600940008387002e2194021800f008900960018001002e033403d80250a02064a012c003041206241c380070151006e0008003003500060018387000e065c4328a2f146a28b451c8d2b1a8e3b0c65588f1004a05f4028820114021f6c29b855b0006001c0cb830f03020e1c085801700ae017c4e280c10cce22d420d84372f52114c0db869f0096064c02a800110b63b8c0f082a322fd012e0038003032e296c4e1850b0095017e0c4820925da4c9405f405780f6062410492ed1a3a114c536868b13b90146001802502fa001c1c38865147223c451a8c3d0302065c00b87a30f4e1ea4025841b0412015c028819280af3f7402440518d5607bc4f8404b8006001c0cb830f034e005c1d994791f9604ca012c04b004a09540038003070e219451c88f1146a30f47618a2d145e06040cb81a7002e06642c1805100ae064cbd580c100bb200c33385d12f5222d202bcd470d56386c63789c3121e0084240832911c6236449f825f00de036a028c025000606642c1804b04aa001c1c38865145a2ff46558a2f1a8e34ac0c0819702160624104831925da4c9468e8c4d1a82227405f80870c92064c3ed830d127e251c2188a4f0e15012e3d1838710ca00940218003002e06642df85c3031602140c24043945a32ac6958003070e001c0cb810b031208249769325113a205c05f4025800e000c1c38865032e28b4655807b031208246a08193113a1f6c7ba82628037066402080568027001c00980148007010c0038017019a006c02886b700061c9c0b181c90409000e021801b00a2)))) (q (q (ReplayFast.packedGroup 6 0x245518a3f132a32ac52286e5000a08bc0a481f5085a001c7fb8bf5060a344c32485e90fb62fbca12819109c65072004c0010dca1b3c00880030016000405080790f4a02dc25881431c5a28fc65580af1fed0016005800d000a200c004875701de17247cd80910c66012423383a7014e124a004c0010016001400d80a1001202942de805d0285006e00180010016003403c8005100601ec00d86bf0142160c30c8879148a23a44be8009014a07940e885bd21ee16a40a1817903f2034c2e880530cce03540e08071035100260059491000b002c0028009019a05640bc400980060004005800500ce1d5c367801b0d7e1b940049329266e050c3ed826501c20162004c00b0002000c00880050dca0f9c0fa81b10eae1b3c00d82550d7e21ec99b946d2662291451f87db0fca1f8c0cd8e43195625fc4808087076e24ac4a3828f00d2039c0cf8088800b00340008011002e000c367801b04aa01e400280a10b0618645518a45148e28fc474897d1d8632ac4ca92ed0632007c05281e503a243dc00e80c50b521abc49d89ab0012036c03083ae803f000c000800b0d9e001400d801f265205ac0a1401f8002004400b8003000a01e4367801b0dca02842c18aa3148a28fc655897f03ea10b400392ed17ea3fdc79083191a2617e42f489571e4a0efc1f78290800f0044001932b186900160068001000601e4367801b04aa007c05281e5004202840e881b1000e343c002889c800f002c00085bd0286001c1e886bf0fb611140f480430175008600680110002000c00f81e5014a1b3c00d86e5014207442de80210fca1f8c998946d03362772010c001000610b403c801b04aa343c5fa80058c5618b45298a5111d2337c002887a803f013c005401b8022000c00580010f461e940bd8078802b1bec005c00d0006000400586b900420004001800b00ce008c050801500f6160c30c8879148a25f400d80cd003e014c09c81fd0289007e00f8124803700440008003002e023c00f80a50e66008c050861910f2291c7618e2506ce28fc4bf85830dca07d401281fb28da006c0f386b10279005600a8023801a000c000800b0d720084001800100161ae43d1801f0142019c37b9533004601ec30c879f051e00945708050804b000400186e503ea0f9c20e8cf31bae0eda011c0010022005c001800b0f461ae403386f708f61eac3d6808f003e029439980a10d9e06c43ee889d14a629444be8bdd19be26cc7aa930511f623fc6e38ac7122e008c30c85c5015a16a2011c00d003e002c3d186b900ce1bdca9987992cc657642ab8125003e54cc005806700a6008c259826d10be016ca74813880470044000808f0d9e1f743068527020207b200fc00d0002000c00586b9003e008601b817e803f000c000800b0d720284033815b0ede032c020837903863f243d1809b08f612340cf801500f60e2c30c8879148a25f472185a901a6043c09b8dfd0dc9005600880030002002c050808f0d9e06c43ee8d0f266e188c30c86e500be050a005c00d002e00040018011011e01e40d580150f4a1aac03d80a10c3218e46ff887906560ca42408487148a291c51f800b17ba3b0c0418995135e386c0f884eb000618642c18235284900760008003002201e405081d104250046006800101a1003600680230d6e1d44008801d0ff2230404c401d801a05e4000801f001a008c3a8801d032a1b3c00886b70c02180c3fe8020804700ac001800103621b3c00681790142007c30c8023268a21e468786550cae29144748e430002004400680c703a2029403c86fb102603d417b814907063e1c3a388550db1008e00086cf001a05e4008801f0f461afc3f880f50706008432486550cae008c303802f0991008e00080030142007c30c800d0df6204c37281f503da33cc17b8a451c863e1a010c0010006028468e850f14a1007e0068179002200341e5814701d212e425b8105007e220c2ed8719001a1fec03d80232b8a501421e883a803b0b7c006c02b0019006e00183e7083e04ec1dc400d8002005c008801b001a1b3c04786b90f7203f491f814904a206c41c1815304760074052873b003e1e643ed906d1c8e22740c688550656294c5ee8608803f1a3ca9981251dc609842dc81050cbe220a00ec00d00361ee407e86b900221d9c2bc973d004a069403680388037000c00086cf0dca10841f3800d011e1ae43dc80fd02920e0c0fa81b90476391c4bb87db0d8500360008003002e023c03c86ab0d9e006c04d801d001a052439796d908520e6c05085830c3204c400f84270476008447e88fb1566035c07d8d28803f423c3f38a5314a22f744d9827d0e110036000801d0036003404788130002000c12a809b076601e435586cf0142160c30c80bd0362007c32b8655005210cc3f482411a1e22743688a5312fa390c0f940298006005c30c80210b06242c0438ab312ce05cc31c8aa3006a2914525848112fa23c42d4811705f500862828002803f000c00b86190b0634749a28a5314a229643d887af12fa24b466f89b3004223c41948033260a32544b3833711ca16a44958117027e020417d401b8002005c001800d011e01e435586cf002219fc00d81490e5e5b6421480a1026200742c18619070606c411d86850fb61f9c00f81d10052195c55988fd260a0fec52281690f0900a600080030d9e) (ReplayFast.packedGroup 4 0x195c0bc897d1d8632ac4ca86030b524bb406281f1124e26ac06c9265075e138c4288202803f00340058007000a011400080ab00130034008800100061b3c03c87a5000a08bc0a480090036050c05086191546291c5258ec311e2053c1878a010ab606c41c1934508a619246c6401b8002004400180170d9e01e400281490c9a0db40504009800200440018007019a01e400281490012006c20d838313a60f7c010802d2f66007cb42829b054605440ce85510175008600588070041007e06697b3004e007a010c00b001a033435f8fdd0542168407387a101e60f4c0328182803f00340a7802d2d6a110200dc00d0002002c0088003000a0524187822f00f2015420c801b0fb65e3474283df0a9d006e00580550832033435f8f2d202e0a8401d4009801a000c0058001002e00440028149061e028436780790f4a08bc0a18e2d148a291c52589511d8623c47938a010fb61f940c8823103620e0c0ba8be8800f003400080170006004436780790f4a001411781490dca028400380a503a200242c18619154600745228a3f10aa1ab4357836d060a23a44be897f0caa195c85e90f70b52241c04381f10166036447d895d040644fc44c83be8013001c006800b000a01cc35f83cb03422182003c00d0022000400b800300161b3c05080790f4a)) (q (ReplayFast.packedGroup 3 0x4001800502920c3c00486e507064ef2004c00b000e04540088003002e0004372800502921b3c0fa842d070631044c7898d1316390c66f8cab1a2649b410880a0800f002c00680050d7e001c004801b2f5200744b88e05095e01ca00ec0030022002c000800d00f2001c00281490036106c004838313a60f7c21c8437100601ec35f86d7049a1e6c0c7821f0995006e006800b000e002406688030d7e012a004c003000200443728079000a59040a44007801a005c00580010006004403c87a5000a08bc0a486cf000e0ecc00480a500e6007c00d81430142074400e85830c322a8c1b686ad0d5e29145238a3f0caa) (q (ReplayFast.packedGroup 2 0x1ec40180a10c32003c3d191f510f2057c5228a47147e292c4a88ec3132a23c40098383061e106c21b97a90872114c73d852f27f602943a688391bf238542b0806311fa284449887ef0032033a006c01100160004001800502920c3c00480cd000e1404bec81530546028412597b303620e0c96540098022) (ReplayFast.packedGroup 0 0xc00580010022005c00a80050292001c004800d112e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471394 : (runProg 6 (evenMask 217) (s2471394,get4 s2471394 0) p2471394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h58 h59 h61 h64 h91 h106 h107 h117 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471394 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2841,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3789,Z854,Z854⟩,Z1506,(R Z2323 u125 125)⟩,⟨⟨(R u7 Z295 7),(R (R Z3183 u58 58) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z3922,Z995,Z995⟩,Z1701,(R u44 Z2436 44)⟩,⟨⟨Z501,Z3376,Z501,Z501⟩,⟨Z1167,Z4002,Z1167,Z1167⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨(R u70 Z673 70),Z3591,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1379 27),Z4111,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2064,Z2698⟩⟩,⟨⟨⟨Z35,(R Z2880 u64 64),Z35,Z35⟩,⟨Z884,Z3835,Z884,Z884⟩,(R u32 Z1538 32),Z2340⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3235 u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1045 117),Z3940,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1752,(R Z2484 u108 108)⟩,⟨⟨Z561,Z3425,Z561,Z561⟩,⟨(R u57 Z1223 57),Z4023,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1944 70),Z2643⟩,⟨⟨(R u71 Z714 71),Z3644,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4139,Z1395,Z1395⟩,Z2126,(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),Z3874,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1585 u91 91) u96 96),(R Z2377 u106 106)⟩,⟨⟨(R u65 Z399 65),Z3298,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3962,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,(R u121 Z2528 121)⟩,⟨⟨(R Z602 u5 5),Z3498,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4044,Z1277,Z1277⟩,(R u7 Z1977 7),Z2660⟩,⟨⟨(R u32 Z755 32),Z3708,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1455,Z4162,Z1455,Z1455⟩,(R u44 Z2236 44),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z972,Z3900,Z972,Z972⟩,(R u1 Z1655 1),Z2411⟩,⟨⟨Z437,Z3324,Z437,Z437⟩,⟨(R u7 Z1126 7),Z3980,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1851 u108 108),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3546,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1319 u122 122),(R Z4079 u106 106),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2023,Z2682⟩,⟨⟨(R u1 Z806 1),Z3759,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1482 32),Z2289,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2846 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3818,Z863,Z863⟩,Z1516,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3200,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3926,Z1001,Z1001⟩,Z1715,(R u44 Z2442 44)⟩,⟨⟨(R Z521 u91 91),Z3384,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u32 Z1174 32),Z4008,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1915 6),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3613,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1383 27),(R Z4116 u106 106),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u57 Z2081 57),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2885 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3841,Z894,Z894⟩,(R u32 Z1543 32),Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3246,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3944,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u107 Z1774 107),Z2488⟩,⟨⟨(R Z576 u108 108),Z3445,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4028,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1950 70),Z2648⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,Z4144,Z1421,Z1421⟩,(R Z2142 u58 58),Z2766⟩⟩,⟨⟨⟨Z162,Z2907,Z162,Z162⟩,⟨Z931,Z3878,Z931,Z931⟩,(R u32 Z1601 32),Z2382⟩,⟨⟨(R u65 Z408 65),Z3307,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z3966,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1817 44),Z2541⟩,⟨⟨Z612,Z3506,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4049,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2664⟩,⟨⟨Z772,Z3726,Z772,Z772⟩,⟨Z1460,Z4166,Z1460,Z1460⟩,(R u44 Z2240 44),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3904,Z976,Z976⟩,(R u65 Z1673 65),(R u107 Z2415 107)⟩,⟨⟨Z448,Z3331,Z448,Z448⟩,⟨(R u71 Z1139 71),Z3984,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1857,Z2579⟩,⟨⟨(R u6 Z644 6),Z3563,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1336 27),Z4084,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2034,Z2686⟩,⟨⟨(R u65 Z821 65),Z3763,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R Z2300 u61 61),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2857,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z871,Z3825,Z871,Z871⟩,(R Z1528 u96 96),Z2331⟩,⟨⟨(R u71 Z309 71),(R Z3208 u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3932,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1731,(R u44 Z2453 44)⟩,⟨⟨(R u44 Z534 44),Z3390,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1186,Z4012,Z1186,Z1186⟩,(R u6 Z1923 6),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3617,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1387 32),(R Z4121 u106 106),(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u121 (R u107 Z2104 107) 121),(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2891,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3860,Z898,Z898⟩,Z1550,Z2357⟩,⟨⟨(R u1 Z370 1),(R (R Z3259 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3948,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1780 107),(R u57 Z2502 57)⟩,⟨⟨Z580,Z3470,Z580,Z580⟩,⟨(R u121 Z1249 121),Z4032,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1962 7),Z2652⟩,⟨⟨(R u71 Z730 71),Z3672,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4149,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R u107 Z2214 107),Z2771⟩⟩,⟨⟨⟨Z189,Z2911,Z189,Z189⟩,⟨(R Z949 u91 91),Z3882,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R u32 Z1611 32) u64 64),Z2390⟩,⟨⟨Z417,(R Z3315 u96 96),Z417,Z417⟩,⟨Z1105,Z3972,Z1105,Z1105⟩,Z1829,Z2553⟩,⟨⟨Z619,Z3512,Z619,Z619⟩,⟨Z1301,Z4055,Z1301,Z1301⟩,(R u71 Z2000 71),Z2674⟩,⟨⟨(R Z790 u96 96),Z3737,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1468,(R u44 (R Z2247 u43 43) 44),Z2793⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3103 u108 108) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3908,Z986,Z986⟩,(R u65 Z1681 65),(R u107 Z2420 107)⟩,⟨⟨(R Z469 u106 106),Z3339,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1148 71),Z3992,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u117 Z1881 117),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3569,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4089,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2045,Z2690⟩,⟨⟨(R u65 Z830 65),Z3776,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2304,(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2869,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3829,Z876,Z876⟩,(R Z1533 u96 96),Z2335⟩,⟨⟨(R u71 Z313 71),Z3231,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1037 117),Z3936,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1744 u106 106),Z2469⟩,⟨⟨(R u44 Z543 44),Z3417,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1213 u96 96),Z4016,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1391,Z4134,Z1391,Z1391⟩,(R u44 Z2118 44),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3864,Z905,Z905⟩,Z1576,Z2365⟩,⟨⟨(R u1 Z383 1),Z3292,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z3956,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1789 107),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z590,Z3488,Z590,Z590⟩,⟨(R u121 Z1261 121),Z4039,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1971 7),Z2656⟩,⟨⟨(R u32 Z742 32),Z3691,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨(R Z1451 u61 61),Z4154,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z3886,Z954,Z954⟩,(R u1 Z1644 1),(R Z2404 u43 43)⟩,⟨⟨Z428,Z3319,Z428,Z428⟩,⟨(R u7 Z1118 7),Z3976,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1846 u108 108),(R Z2562 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3521,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,Z4060,Z1309,Z1309⟩,Z2005,Z2678⟩,⟨⟨(R u1 Z798 1),Z3754,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),Z2278,Z2805⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z3916,Z991,Z991⟩,Z1687,(R u107 Z2425 107)⟩,⟨⟨(R u27 Z477 27),Z3353,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),Z3998,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3575,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4106,Z1375,Z1375⟩,Z2054,Z2694⟩,⟨⟨Z845,Z3783,Z845,Z845⟩,(R u32 Z1496 32),Z2311,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u117 Z2843 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3792,Z856,Z856⟩,Z1512,Z2324⟩,⟨⟨(R u7 Z296 7),(R (R Z3184 u58 58) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3923,Z998,Z998⟩,Z1705,Z2437⟩,⟨⟨(R u107 Z504 107),Z3378,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u32 Z1168 32),Z4003,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1905,Z2607⟩,⟨⟨(R u70 Z674 70),Z3593,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 (R u27 Z1380 27) 32),Z4112,(R u32 (R u27 Z1380 27) 32),(R u32 (R u27 Z1380 27) 32)⟩,(R u57 Z2070 57),Z2699⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2881 u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3837,Z886,Z886⟩,(R u32 (R u27 Z1539 27) 32),Z2341⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1048 117),Z3941,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1758,Z2485⟩,⟨⟨Z565,Z3427,Z565,Z565⟩,⟨(R u57 Z1225 57),Z4024,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1946 70),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3645,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1415,Z4140,Z1415,Z1415⟩,(R u44 Z2128 44),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3875,Z921,Z921⟩,(R u32 Z1589 32),(R Z2378 u106 106)⟩,⟨⟨(R u65 Z402 65),Z3301,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z3963,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1804 44),(R u121 Z2529 121)⟩,⟨⟨Z607,Z3500,Z607,Z607⟩,⟨(R Z1291 u58 58),Z4045,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1978 7),Z2661⟩,⟨⟨(R u32 Z758 32),Z3710,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1456,Z4163,Z1456,Z1456⟩,(R u44 Z2237 44),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3901,Z973,Z973⟩,(R u1 Z1659 1),Z2412⟩,⟨⟨Z440,Z3325,Z440,Z440⟩,⟨(R u7 Z1127 7),Z3981,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2568⟩,⟨⟨(R u6 Z638 6),Z3547,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),Z4081,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2025,Z2683⟩,⟨⟨(R u1 Z808 1),Z3760,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1483 32),(R Z2297 u61 61),Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2847 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3820,Z866,Z866⟩,Z1517,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z302 71),(R (R Z3205 u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3927,Z1002,Z1002⟩,Z1716,Z2444⟩,⟨⟨Z527,Z3385,Z527,Z527⟩,⟨Z1176,Z4009,Z1176,Z1176⟩,(R u6 Z1918 6),(R Z2616 u59 59)⟩,⟨⟨Z682,Z3614,Z682,Z682⟩,⟨(R u27 Z1384 27),(R Z4117 u106 106),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u57 Z2083 57),(R u117 Z2732 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2887,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3854,Z895,Z895⟩,(R u32 Z1544 32),Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3247,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3945,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,(R u57 Z2490 57)⟩,⟨⟨(R Z577 u108 108),Z3446,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4029,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1951 70),Z2649⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4145,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R u107 Z2207 107),Z2767⟩⟩,⟨⟨⟨Z163,Z2908,Z163,Z163⟩,⟨Z937,Z3879,Z937,Z937⟩,(R u32 Z1608 32),Z2384⟩,⟨⟨(R u65 Z409 65),(R Z3312 u96 96),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z3967,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1822,Z2542⟩,⟨⟨Z613,Z3508,Z613,Z613⟩,⟨(R Z1295 u58 58),Z4051,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1994 71),Z2665⟩,⟨⟨Z778,Z3727,Z778,Z778⟩,⟨Z1462,Z4167,Z1462,Z1462⟩,(R u44 Z2241 44),Z2790⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3100 u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3905,Z977,Z977⟩,(R u65 Z1675 65),Z2416⟩,⟨⟨Z450,Z3333,Z450,Z450⟩,⟨(R u71 Z1142 71),Z3987,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1875 u5 5) u53 53),Z2580⟩,⟨⟨(R u6 Z647 6),Z3564,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1339 27),Z4086,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2035,Z2687⟩,⟨⟨(R u65 Z824 65),Z3764,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R Z2301 u61 61),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3826,Z872,Z872⟩,(R Z1529 u96 96),Z2332⟩,⟨⟨(R u71 Z310 71),(R (R Z3209 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3933,Z1032,Z1032⟩,(R Z1741 u106 106),(R Z2459 u64 64)⟩,⟨⟨(R u44 Z536 44),Z3412,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1196,Z4013,Z1196,Z1196⟩,(R u6 Z1924 6),Z2623⟩,⟨⟨(R u7 Z694 7),Z3619,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 Z1388 32),(R Z4122 u106 106),(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u121 (R u107 Z2106 107) 121),(R u117 Z2739 117)⟩⟩,⟨⟨⟨Z88,Z2892,Z88,Z88⟩,⟨(R u27 Z900 27),Z3861,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1552 27),Z2358⟩,⟨⟨(R u1 Z373 1),(R (R Z3260 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3951,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 Z1783 107),(R u57 Z2503 57)⟩,⟨⟨Z581,Z3471,Z581,Z581⟩,⟨(R u121 Z1251 121),Z4034,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1965 7),Z2653⟩,⟨⟨(R u71 Z732 71),Z3674,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,(R (R (R u107 Z2217 107) u108 108) u123 123),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z190,(R u57 Z2926 57),Z190,Z190⟩,⟨(R Z950 u91 91),Z3883,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R u32 Z1612 32) u64 64),Z2392⟩,⟨⟨Z421,(R Z3316 u96 96),Z421,Z421⟩,⟨Z1110,Z3973,Z1110,Z1110⟩,Z1831,Z2554⟩,⟨⟨Z622,Z3515,Z622,Z622⟩,⟨Z1303,Z4056,Z1303,Z1303⟩,(R u71 Z2002 71),Z2675⟩,⟨⟨(R Z791 u96 96),Z3739,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1471,(R u44 (R Z2248 u43 43) 44),Z2794⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3104 u108 108) u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3911,Z988,Z988⟩,(R u65 Z1682 65),(R u107 Z2421 107)⟩,⟨⟨(R Z472 u106 106),Z3341,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1150 71),(R Z3993 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3570,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4102 u106 106),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2048,Z2691⟩,⟨⟨(R u65 Z832 65),Z3778,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1492 32),Z2306,(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2872,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3830,Z878,Z878⟩,Z1534,Z2336⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1039 117),Z3937,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1745 u106 106),Z2471⟩,⟨⟨(R u44 Z545 44),Z3418,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R Z1215 u96 96),Z4018,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨(R u7 Z701 7),Z3633,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1392 32),Z4136,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u44 Z2121 44),(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z907 27),Z3866,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1581 u91 91) u96 96),Z2369⟩,⟨⟨(R u1 Z385 1),Z3293,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),(R Z3957 u106 106),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1795,(R u121 Z2522 121)⟩,⟨⟨Z596,Z3489,Z596,Z596⟩,⟨(R Z1263 u91 91),Z4040,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1973 7),Z2657⟩,⟨⟨(R u32 Z745 32),Z3696,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R Z1452 u61 61),Z4155,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R u107 Z2222 107) u123 123),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z2942 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z955,Z3896,Z955,Z955⟩,(R u1 Z1647 1),(R Z2407 u43 43)⟩,⟨⟨Z431,Z3320,Z431,Z431⟩,⟨(R u7 Z1120 7),Z3977,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1847 u108 108),(R Z2563 u58 58)⟩,⟨⟨(R Z631 u69 69),Z3522,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4061,Z1312,Z1312⟩,Z2011,Z2679⟩,⟨⟨(R u1 Z800 1),Z3756,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1479 u125 125),Z2280,Z2806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,(R Z3917 u106 106),Z992,Z992⟩,Z1693,(R u107 Z2427 107)⟩,⟨⟨(R u27 Z480 27),Z3372,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1156 71),Z3999,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u117 Z1890 117),Z2594⟩,⟨⟨(R u70 Z667 70),Z3577,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u32 (R u27 Z1376 27) 32),Z4107,(R u32 (R u27 Z1376 27) 32),(R u32 (R u27 Z1376 27) 32)⟩,Z2059,Z2695⟩,⟨⟨Z847,Z3784,Z847,Z847⟩,(R u32 Z1497 32),Z2313,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u117 Z2844 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z858,Z3816,Z858,Z858⟩,Z1513,(R Z2325 u125 125)⟩,⟨⟨(R u7 Z297 7),Z3198,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3924,Z999,Z999⟩,Z1707,Z2439⟩,⟨⟨(R u107 Z507 107),Z3380,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1170,Z4004,Z1170,Z1170⟩,(R u6 Z1909 6),Z2610⟩,⟨⟨(R u70 Z676 70),Z3596,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 (R u27 Z1381 27) 32),(R Z4114 u106 106),(R u32 (R u27 Z1381 27) 32),(R u32 (R u27 Z1381 27) 32)⟩,(R u57 Z2072 57),(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3839,Z889,Z889⟩,(R u32 (R u27 Z1540 27) 32),Z2342⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3942,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1768 u43 43),(R Z2486 u108 108)⟩,⟨⟨Z574,Z3441,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4025,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1947 70),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3651,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1416,Z4141,Z1416,Z1416⟩,(R u44 Z2130 44),Z2764⟩⟩,⟨⟨⟨Z141,Z2904,Z141,Z141⟩,⟨Z925,Z3876,Z925,Z925⟩,(R u32 Z1592 32),(R Z2380 u106 106)⟩,⟨⟨(R u65 Z403 65),Z3302,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z3964,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u44 Z1810 44),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z609,Z3501,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4046,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),Z2662⟩,⟨⟨Z761,Z3713,Z761,Z761⟩,⟨Z1457,Z4164,Z1457,Z1457⟩,(R u44 Z2238 44),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z974,Z3902,Z974,Z974⟩,Z1661,(R u107 Z2413 107)⟩,⟨⟨Z442,Z3327,Z442,Z442⟩,⟨(R u7 Z1129 7),Z3982,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1853,Z2570⟩,⟨⟨(R u6 Z641 6),Z3548,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4082,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2028,Z2684⟩,⟨⟨(R u1 Z809 1),Z3761,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1484 32),Z2298,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3823,Z868,Z868⟩,Z1525,Z2329⟩,⟨⟨(R u71 Z303 71),(R (R Z3206 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3928,Z1003,Z1003⟩,Z1722,(R u44 Z2448 44)⟩,⟨⟨Z528,Z3386,Z528,Z528⟩,⟨(R u32 Z1178 32),Z4010,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1920 6),(R Z2618 u59 59)⟩,⟨⟨Z686,Z3615,Z686,Z686⟩,⟨(R u27 Z1385 27),(R Z4119 u106 106),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R Z2086 u43 43),(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2888,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3858,Z896,Z896⟩,(R u27 Z1547 27),Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3257,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3946,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u107 Z1777 107),(R u57 Z2496 57)⟩,⟨⟨(R Z578 u108 108),Z3458,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1234 57),Z4030,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1952,Z2650⟩,⟨⟨(R u71 Z727 71),Z3665,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4146,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R u107 Z2209 107),Z2768⟩⟩,⟨⟨⟨Z187,Z2909,Z187,Z187⟩,⟨(R Z945 u91 91),Z3880,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R u32 Z1609 32) u64 64),Z2385⟩,⟨⟨(R u65 Z411 65),(R Z3313 u96 96),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z3968,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,Z2545⟩,⟨⟨Z616,Z3509,Z616,Z616⟩,⟨Z1296,(R Z4052 u106 106),Z1296,Z1296⟩,(R u71 Z1997 71),Z2666⟩,⟨⟨(R Z786 u96 96),Z3733,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1465,(R u44 Z2242 44),Z2791⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z3906,Z979,Z979⟩,(R u65 Z1676 65),Z2418⟩,⟨⟨Z453,Z3335,Z453,Z453⟩,⟨(R u71 Z1144 71),Z3988,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1876 u5 5) u53 53),Z2583⟩,⟨⟨(R u6 Z648 6),Z3566,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1343 27),Z4087,(R u27 Z1343 27),(R u27 Z1343 27)⟩,Z2039,Z2688⟩,⟨⟨(R u65 Z826 65),Z3767,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1488,(R Z2302 u61 61),(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3827,Z873,Z873⟩,(R Z1530 u96 96),Z2333⟩,⟨⟨(R u71 Z311 71),(R Z3210 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1034 117),Z3934,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1742,Z2464⟩,⟨⟨(R u44 Z537 44),Z3413,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1202,Z4014,Z1202,Z1202⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨(R u7 Z695 7),Z3620,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z4132,Z1389,Z1389⟩,(R u121 Z2107 121),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2893,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3862,Z902,Z902⟩,(R u27 Z1553 27),Z2359⟩,⟨⟨(R u1 Z376 1),(R (R Z3263 u123 123) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z3952,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,(R Z2511 u53 53)⟩,⟨⟨Z583,Z3472,Z583,Z583⟩,⟨(R u121 Z1252 121),Z4036,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1967 7),Z2654⟩,⟨⟨Z735,Z3689,Z735,Z735⟩,⟨Z1434,Z4151,Z1434,Z1434⟩,(R (R (R u107 Z2219 107) u108 108) u123 123),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2927 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3884,Z951,Z951⟩,(R (R u32 Z1613 32) u64 64),Z2396⟩,⟨⟨Z424,Z3317,Z424,Z424⟩,⟨(R u7 Z1113 7),Z3974,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1835,Z2557⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,⟨Z1306,Z4057,Z1306,Z1306⟩,(R u71 Z2003 71),Z2676⟩,⟨⟨Z792,Z3746,Z792,Z792⟩,(R Z1476 u125 125),Z2276,Z2796⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3158,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z3912,Z989,Z989⟩,(R u65 Z1684 65),Z2422⟩,⟨⟨(R Z473 u106 106),Z3351,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1152 71),(R Z3994 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u117 Z1884 117),(R Z2591 u122 122)⟩,⟨⟨Z656,Z3572,Z656,Z656⟩,⟨(R (R u27 Z1347 27) u59 59),Z4104,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2049,Z2692⟩,⟨⟨(R u65 Z835 65),Z3780,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1493 32),Z2307,(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3832,Z880,Z880⟩,(R u32 (R u27 Z1535 27) 32),Z2337⟩,⟨⟨Z315,(R (R (R Z3233 u59 59) u61 61) u64 64),Z315,Z315⟩,⟨Z1041,Z3938,Z1041,Z1041⟩,Z1746,(R Z2482 u108 108)⟩,⟨⟨Z556,Z3422,Z556,Z556⟩,⟨Z1216,Z4020,Z1216,Z1216⟩,(R u70 Z1940 70),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3635,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u32 Z1393 32),Z4137,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2122,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3868,Z911,Z911⟩,(R (R Z1582 u91 91) u96 96),Z2371⟩,⟨⟨(R u1 Z386 1),Z3295,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),(R Z3958 u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,(R u121 Z2523 121)⟩,⟨⟨Z599,Z3491,Z599,Z599⟩,⟨Z1269,Z4041,Z1269,Z1269⟩,(R u7 Z1974 7),Z2658⟩,⟨⟨(R u32 Z749 32),Z3706,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R Z1453 u61 61),Z4156,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2234 44),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2943 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,Z3897,Z958,Z958⟩,(R u1 Z1649 1),(R u107 Z2409 107)⟩,⟨⟨Z433,Z3321,Z433,Z433⟩,⟨(R u7 Z1122 7),Z3978,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1849 u108 108),(R Z2565 u58 58)⟩,⟨⟨(R Z632 u69 69),Z3524,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1317 u122 122),Z4062,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2017,Z2680⟩,⟨⟨(R u1 Z802 1),Z3757,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1480 u125 125),Z2281,Z2811⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,(R Z3918 u106 106),Z993,Z993⟩,Z1696,Z2432⟩,⟨⟨(R u27 Z486 27),Z3373,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1158,Z4000,Z1158,Z1158⟩,(R u117 Z1892 117),Z2595⟩,⟨⟨(R u70 Z668 70),Z3579,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1377 27),Z4109,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2060,Z2696⟩,⟨⟨Z849,Z3786,Z849,Z849⟩,Z1499,Z2317,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2845 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3817,Z860,Z860⟩,Z1514,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3199,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3925,Z1000,Z1000⟩,Z1710,(R u44 Z2440 44)⟩,⟨⟨(R u107 Z513 107),Z3382,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u32 Z1172 32),Z4007,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1912 6),Z2613⟩,⟨⟨(R u70 Z677 70),Z3602,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 (R u27 Z1382 27) 32),(R Z4115 u106 106),(R u32 (R u27 Z1382 27) 32),(R u32 (R u27 Z1382 27) 32)⟩,(R u57 Z2074 57),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2884 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3840,Z892,Z892⟩,(R u32 (R u27 Z1541 27) 32),Z2343⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3245,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3943,Z1057,Z1057⟩,(R Z1771 u43 43),(R Z2487 u108 108)⟩,⟨⟨(R Z575 u108 108),Z3443,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4026,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨(R u71 Z721 71),Z3654,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1417,Z4143,Z1417,Z1417⟩,(R u44 Z2132 44),Z2765⟩⟩,⟨⟨⟨Z161,Z2906,Z161,Z161⟩,⟨Z928,Z3877,Z928,Z928⟩,(R u32 Z1595 32),(R Z2381 u106 106)⟩,⟨⟨(R u65 Z405 65),Z3304,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3965,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1812,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z610,Z3505,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4047,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),Z2663⟩,⟨⟨Z769,Z3725,Z769,Z769⟩,⟨Z1459,Z4165,Z1459,Z1459⟩,(R u44 Z2239 44),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3096,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3903,Z975,Z975⟩,(R u65 Z1670 65),(R u107 Z2414 107)⟩,⟨⟨Z443,Z3328,Z443,Z443⟩,⟨(R u7 Z1130 7),Z3983,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1854,Z2571⟩,⟨⟨(R u6 Z642 6),Z3550,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1333 27),Z4083,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2033,Z2685⟩,⟨⟨(R u1 Z811 1),Z3762,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1485 32),(R Z2299 u61 61),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2850,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z870,Z3824,Z870,Z870⟩,Z1526,Z2330⟩,⟨⟨(R u71 Z308 71),(R (R Z3207 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3931,Z1004,Z1004⟩,Z1725,Z2450⟩,⟨⟨(R u44 Z531 44),Z3388,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u32 Z1181 32),Z4011,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1921 6),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3616,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1386 32),(R Z4120 u106 106),(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u121 (R u107 Z2102 107) 121),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2890,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3859,Z897,Z897⟩,Z1549,Z2351⟩,⟨⟨Z368,(R (R Z3258 u123 123) u125 125),Z368,Z368⟩,⟨(R u6 Z1067 6),Z3947,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨(R Z579 u108 108),Z3469,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1235 57),Z4031,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,Z2651⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4147,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R u107 Z2211 107),Z2770⟩⟩,⟨⟨⟨Z188,Z2910,Z188,Z188⟩,⟨(R Z948 u91 91),Z3881,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R u32 Z1610 32) u64 64),Z2386⟩,⟨⟨(R u65 Z412 65),(R Z3314 u96 96),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z3971,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,Z2548⟩,⟨⟨Z618,Z3510,Z618,Z618⟩,⟨Z1300,Z4054,Z1300,Z1300⟩,(R u71 Z1999 71),Z2667⟩,⟨⟨(R Z789 u96 96),Z3735,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1466,(R u44 Z2243 44),Z2792⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z3907,Z985,Z985⟩,(R u65 Z1679 65),(R u107 Z2419 107)⟩,⟨⟨Z459,Z3337,Z459,Z459⟩,⟨(R u71 Z1146 71),Z3991,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1879,Z2586⟩,⟨⟨(R u6 Z650 6),Z3568,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4088,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z2042,Z2689⟩,⟨⟨(R u65 Z828 65),Z3775,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1490,Z2303,(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3828,Z875,Z875⟩,(R Z1531 u96 96),Z2334⟩,⟨⟨(R u71 Z312 71),Z3211,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3935,Z1035,Z1035⟩,(R Z1743 u106 106),Z2465⟩,⟨⟨(R u44 Z540 44),Z3415,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1210 u96 96),Z4015,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1926,Z2627⟩,⟨⟨(R u7 Z697 7),Z3623,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,Z4133,Z1390,Z1390⟩,(R u121 Z2109 121),(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z3863,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1575,Z2363⟩,⟨⟨(R u1 Z379 1),Z3291,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3955,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u107 Z1786 107),(R u121 Z2516 121)⟩,⟨⟨Z584,Z3473,Z584,Z584⟩,⟨(R u121 Z1260 121),(R Z4037 u106 106),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1968 7),Z2655⟩,⟨⟨Z739,Z3690,Z739,Z739⟩,⟨(R Z1450 u61 61),Z4152,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R (R u107 Z2220 107) u108 108) u123 123),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2928 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3885,Z952,Z952⟩,Z1640,Z2398⟩,⟨⟨Z425,Z3318,Z425,Z425⟩,⟨(R u7 Z1116 7),Z3975,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,Z2560⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4059,Z1307,Z1307⟩,(R u71 Z2004 71),Z2677⟩,⟨⟨(R u1 Z795 1),Z3752,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),Z2277,Z2797⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3178,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3915,Z990,Z990⟩,(R u65 Z1685 65),Z2424⟩,⟨⟨Z474,Z3352,Z474,Z474⟩,⟨(R u71 Z1153 71),Z3997,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u117 Z1886 117),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3574,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4105,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2051,Z2693⟩,⟨⟨Z840,Z3782,Z840,Z840⟩,(R u32 Z1494 32),Z2309,(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3833,Z882,Z882⟩,(R u32 Z1537 32),Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1043 117),Z3939,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1749,(R Z2483 u108 108)⟩,⟨⟨Z559,Z3424,Z559,Z559⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4021 u106 106),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1941 70),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3641,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u32 Z1394 32),Z4138,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2124,(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z3873,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1583 u91 91) u96 96),(R Z2376 u106 106)⟩,⟨⟨(R u65 Z396 65),Z3296,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3961,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R Z601 u5 5),Z3495,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4042,Z1274,Z1274⟩,(R u7 Z1976 7),Z2659⟩,⟨⟨(R u32 Z751 32),Z3707,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R Z1454 u61 61),Z4157,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u44 Z2235 44),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2944 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,Z3898,Z964,Z964⟩,(R u1 Z1653 1),Z2410⟩,⟨⟨Z434,Z3323,Z434,Z434⟩,⟨(R u7 Z1124 7),Z3979,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1850 u108 108),(R Z2566 u58 58)⟩,⟨⟨Z633,Z3545,Z633,Z633⟩,⟨(R Z1318 u122 122),Z4078,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2019,Z2681⟩,⟨⟨(R u1 Z804 1),Z3758,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2283,Z2812⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3182 u61 61) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z994,Z3921,Z994,Z994⟩,Z1699,Z2435⟩,⟨⟨(R Z496 u43 43),Z3375,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1163,Z4001,Z1163,Z1163⟩,(R u117 Z1895 117),Z2598⟩,⟨⟨(R u70 Z670 70),Z3589,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1378 27),Z4110,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2061,Z2697⟩,⟨⟨Z852,Z3787,Z852,Z852⟩,Z1500,Z2320,Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471394 ok2471394)
