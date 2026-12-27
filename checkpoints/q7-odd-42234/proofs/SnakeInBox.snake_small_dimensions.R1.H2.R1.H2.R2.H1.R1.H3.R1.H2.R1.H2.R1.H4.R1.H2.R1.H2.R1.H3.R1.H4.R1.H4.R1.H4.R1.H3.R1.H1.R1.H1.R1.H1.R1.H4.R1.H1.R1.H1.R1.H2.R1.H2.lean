import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140753461969072) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (lf 105015911276715) (lf 6510157849)) (node (node (lf 385055) (lf 17249067233) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 12080021511) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705567) (lf 53332690034767)) (node (node (lf 1677910035) (lf 3457315) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 125354526933016) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 15772442819)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (node (lf 4228325415) (lf 126458065109076) (lf 4228325415) (lf 4228325415)) (lf 990906280989769924) (lf 7181459531))) (node (node (node (lf 1597587) (lf 140754200363192) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 122610379350219)) (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 15435874311) (lf 58827831877675) (lf 58827831877675)) (lf 1144019321196232862) (lf 140202833862815)) (node (node (lf 18143619751945) (lf 3260715) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215841098488869093392) (lf 136350717116456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 56630151012419) (lf 127558718603428)) (node (node (lf 6375596059) (lf 3178841) (lf 6375596059) (lf 6375596059)) (node (lf 8120705081) (lf 138553498501216) (lf 8120705081) (lf 8120705081)) (lf 14966972619) (lf 7181475885))) (node (node (node (lf 581639) (lf 8389369917) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 12482723845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472891) (lf 68725718605901)) (node (node (lf 82814444134824463330082835) (lf 3195149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 12482723857) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 141302345490653)) (node (node (lf 32437673631771) (lf 3473719) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 12482838586) (lf 483379) (lf 483379)) (lf 58829174300739) (lf 1071984270166999238)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (node (lf 106115288703129) (lf 139654889193596) (lf 106115288703129) (lf 106115288703129)) (lf 5704933395) (lf 13503516619794991923246))) (node (node (node (lf 1286289) (lf 141304358887647) (lf 1286289) (lf 1286289)) (node (lf 783718705347707014) (lf 15704342533) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298023808194401632412) (lf 139103053766861)) (node (node (lf 83418980732527781374738436) (lf 3293461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 15704342545) (lf 11879686315) (lf 11879686315)) (lf 5570617411) (lf 7181475939)) (node (node (lf 120409073868947) (lf 3440961) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782372) (lf 128655746220096) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 13282196222757233557544)) (node (node (lf 123708011454621) (lf 3342701) (lf 123708011454621) (lf 123708011454621)) (lf 33539064487979) (lf 14295793812) (lf 140203773452495)))) (node (node (node (node (lf 548871) (lf 1007699) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 3539321) (lf 12013854883) (lf 12013854883)) (lf 7010609527555859234970) (lf 1794139)) (node (node (lf 1302673) (lf 141304224751841) (lf 1302673) (lf 1302673)) (node (lf 101716168319113) (lf 12885426183) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405487) (lf 69825498701855)) (node (node (lf 87421443301523) (lf 3309861) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 138548666662936) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 57731139264549)) (node (node (lf 14832378013) (lf 3211601) (lf 14832378013) (lf 14832378013)) (node (lf 1396149973103820838) (lf 139652204838996) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 7449747535) (lf 109412288176132714901618730))) (node (node (node (lf 73733) (lf 8523849851) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 1105925) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977645) (lf 122060556427466)) (node (node (lf 1319057) (lf 3293443) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 16643981319) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738221944865) (lf 140202699612367)) (node (node (lf 101715094462613) (lf 3244337) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702697) (lf 105565196386356) (lf 11879702697) (lf 11879702697)) (lf 15503777987) (lf 1892455)) (node (node (lf 86441664369572614550798358) (lf 3490139) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953542185) (lf 136354743648356) (lf 35737953542185) (lf 35737953542185)) (lf 16040845519) (lf 8389435437))) (node (node (node (lf 1630343) (lf 17181941948) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 589829) (lf 2751782947) (lf 2751782947)) (lf 139100906021037) (lf 68725987057693)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 589841) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557171377) (lf 141302345490593)) (node (node (lf 50031738707987) (lf 3391803) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 125356808634426) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 1071983720075411622)) (node (node (lf 35736342732825) (lf 3539301) (lf 35736342732825) (lf 35736342732825)) (lf 136901614280857) (lf 1744981) (lf 16040943823))) (node (node (node (lf 1417349) (lf 140754603065566) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 123709890928797)) (node (node (lf 117108257235091) (lf 3162395) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 6913024067)) (node (node (lf 1286173) (lf 3424579) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 14227767368) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448843) (lf 16712016103)) (node (node (lf 8265006124671624773776) (lf 3309935) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 94902964506261946789871642) (lf 1818822) (lf 16040927441)))) (node (node (node (node (lf 9518817198302440767492) (lf 679987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 3391869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 51133398212635)) (node (node (lf 1433735) (lf 141304224555201) (lf 1433735) (lf 1433735)) (node (lf 128105521160329) (lf 14227767303) (lf 128105521160329) (lf 128105521160329)) (lf 140200686117023) (lf 15101321435)) (node (node (lf 711652314142883974) (lf 3375401) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040452267) (lf 105564391079976) (lf 16040452267) (lf 16040452267)) (lf 1026932878448541828) (lf 7047258149)) (node (node (lf 8117414157133615939732) (lf 3227987) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149972701069334) (lf 128657491050586) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449731143) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 8523833451) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 1089553) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311901) (lf 120960977551514)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 17046683655) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238511067168) (lf 9371954918371161129118)) (node (node (lf 101715631349909) (lf 3391797) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953460909) (lf 123157382692916) (lf 12953460909) (lf 12953460909)) (lf 40136939708425) (lf 56631493189671)) (node (node (lf 14966595743) (lf 3211615) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 136354877866086) (lf 66524279119913) (lf 66524279119913)) (lf 12396576851988690042896) (lf 1957999))) (node (node (node (lf 756683911430455428) (lf 140754468700348) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6912548903) (lf 14630469637) (lf 6912548903) (lf 6912548903)) (lf 139101174472885) (lf 105181121531399715324264476)) (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 14630469649) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545776) (lf 1153045214564942032)) (node (node (lf 102815008792731) (lf 3178813) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 87045020344130017658339344) (lf 3457383) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614182553) (lf 46734814781461) (lf 16040911023))) (node (node (node (lf 1679533) (lf 140203706269886) (lf 1679533) (lf 1679533)) (node (lf 57727649128485) (lf 139271) (lf 57727649128485) (lf 57727649128485)) (lf 4362592287) (lf 139103053717661)) (node (node (lf 99516339658901) (lf 3522847) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 92369177608216) (lf 3288719403) (lf 3288719403)) (lf 15235342531) (lf 106993846205060452603936802)) (node (node (lf 6241361947) (lf 3342661) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447573) (lf 15435874376) (lf 103916265447573) (lf 103916265447573)) (lf 630853) (lf 15638241449)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 94905178115550791936065562) (lf 14899789974) (lf 16040730801)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3539325) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026797) (lf 104576584825608357357961242)) (node (node (lf 1695919) (lf 17248821441) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 15033171975) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1144019871287689390) (lf 15101321423)) (node (node (lf 1677910037) (lf 3522857) (lf 1677910037) (lf 1677910037)) (node (lf 8781505959783715651750) (lf 123156577386536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 128108474425509)) (node (node (lf 4228128799) (lf 3391829) (lf 4228128799) (lf 4228128799)) (node (lf 3825639449) (lf 125359358771296) (lf 3825639449) (lf 3825639449)) (lf 14027448519) (lf 129207784521898))) (node (node (node (lf 1105927) (lf 8255266875) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 11274616837) (lf 125906229469349) (lf 125906229469349)) (lf 95509714830349899919622172) (lf 53332555817037)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 11274616849) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421857) (lf 6510338081)) (node (node (lf 828746454143238280) (lf 3522869) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 434227) (lf 136351522422836) (lf 434227) (lf 434227)) (lf 99135754491495030974873608) (lf 13208337187768711561254)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023577) (lf 138554169589866) (lf 66524816023577) (lf 66524816023577)) (lf 15101206733) (lf 69826438324303))) (node (node (node (lf 368669) (lf 1720444884832075838) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 15301640197) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 123709890977949)) (node (node (lf 29139004497941) (lf 3178773) (lf 29139004497941) (lf 29139004497941)) (node (lf 401453) (lf 15301640209) (lf 401453) (lf 401453)) (lf 9445602263833815416992) (lf 1153045214564843680)) (node (node (lf 120409073885339) (lf 3309887) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834789) (lf 119859653066816) (lf 33538661834789) (lf 33538661834789)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 123705863954585) (lf 3457387) (lf 123705863954585) (lf 123705863954585)) (lf 1116994424494424216) (lf 121510330671253) (lf 131407411994831))) (node (node (node (lf 647185) (lf 141304359002305) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582280) (lf 10200743943) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4228341807) (lf 9298167940976811278492)) (node (node (lf 6641530511650192507012) (lf 3277089) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 10201137176) (lf 3154468903) (lf 3154468903)) (lf 55530236715075) (lf 15369789603)) (node (node (lf 4093878293) (lf 3457353) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571348) (lf 17046683720) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738507) (lf 1925227)) (node (node (lf 6644097059) (lf 3539315) (lf 6644097059) (lf 6644097059)) (lf 105016045559963) (lf 8120868937) (lf 17248690353))))) (node (node (node (node (node (lf 548869) (lf 1153052362061512880) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 3449251) (lf 12013838499) (lf 12013838499)) (lf 105015911276699) (lf 8120967193)) (node (node (lf 647199) (lf 17249067201) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 12080701492) (lf 128105521160359) (lf 128105521160359)) (lf 8523341871) (lf 69825498701915)) (node (node (lf 2080579607) (lf 3178789) (lf 2080579607) (lf 2080579607)) (node (lf 7449600047) (lf 126454038577176) (lf 7449600047) (lf 7449600047)) (lf 97926090784102505085681668) (lf 15772442787)) (node (node (lf 12684861595) (lf 3359055) (lf 12684861595) (lf 12684861595)) (node (lf 4228276263) (lf 128657088397396) (lf 4228276263) (lf 4228276263)) (lf 1695823) (lf 7181459499))) (node (node (node (lf 1597603) (lf 17181909176) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 122610379350171)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 58827026554915) (lf 15436144742) (lf 58827026554915) (lf 58827026554915)) (lf 1581121) (lf 14967070927)) (node (node (lf 2214797333) (lf 3309867) (lf 2214797333) (lf 2214797333)) (node (lf 11215908654132681342992) (lf 138549740404776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12027628456416746422278) (lf 1044961022799544484)) (node (node (lf 4228112407) (lf 3359067) (lf 4228112407) (lf 4228112407)) (node (lf 3825541145) (lf 139653010145376) (lf 3825541145) (lf 3825541145)) (lf 16040714443) (lf 8389484621))) (node (node (node (lf 1122439) (lf 1711436586065559612) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 12483338298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 68725718605853)) (node (node (lf 10134659219) (lf 3244301) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691323553) (lf 123710025212065)) (node (node (lf 50029859676187) (lf 3522871) (lf 50029859676187) (lf 50029859676187)) (node (lf 417827) (lf 116560715481146) (lf 417827) (lf 417827)) (lf 58829979639883) (lf 1071984270166999206)) (node (node (lf 35736342749213) (lf 3391845) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184565) (lf 6107586627) (lf 13503584176538449985582))) (node (node (node (lf 1417361) (lf 141304358887615) (lf 1417361) (lf 1417361)) (node (lf 1035920284480454790) (lf 15704563818) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9298010295745849426076) (lf 139103053766813)) (node (node (lf 83418980840616371656237060) (lf 3211543) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11611234469) (lf 15704662122) (lf 11611234469) (lf 11611234469)) (lf 5570650179) (lf 6778806339)) (node (node (lf 837756402579759250) (lf 3522881) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 136352327729216) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173398221003) (lf 15638257893)) (node (node (lf 123708011454617) (lf 3162479) (lf 123708011454617) (lf 123708011454617)) (lf 33539064487963) (lf 120960574849172) (lf 140203773452463)))) (node (node (node (node (lf 286739) (lf 1007667) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 3187075) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 52233044189267)) (node (node (lf 1433745) (lf 141304224751809) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 12886007872) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405471) (lf 69825364451407)) (node (node (lf 10268893331) (lf 3162407) (lf 10268893331) (lf 10268893331)) (node (lf 16040468655) (lf 139648178307096) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 6778806341)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103820822) (lf 123159932829786) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 5302214727) (lf 131407411962059))) (node (node (node (lf 172037) (lf 8389615723) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 1089543) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977629) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3326211) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 16644104312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568176) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3260721) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953460911) (lf 12080185396) (lf 12953460911) (lf 12953460911)) (lf 15503843527) (lf 57731273482279)) (node (node (lf 10805829787) (lf 3178845) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542169) (lf 138553766936676) (lf 35737953542169) (lf 35737953542169)) (lf 8781650092566125297862) (lf 1639368545190641708))) (node (node (node (lf 40134926082057) (lf 140754468700348) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 1089608) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 68725718556749)) (node (node (lf 12013723795) (lf 3162383) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 1187912) (lf 1417261) (lf 1417261)) (lf 141300197728441) (lf 141302345474257)) (node (node (lf 10404224882845128286226) (lf 3440955) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550840499) (lf 126456320278586) (lf 12550840499) (lf 12550840499)) (lf 12175328519692063703115) (lf 1908841)) (node (node (lf 53328528777241) (lf 3359079) (lf 53328528777241) (lf 53328528777241)) (lf 106115288604825) (lf 6241820755) (lf 16040943791))) (node (node (node (lf 1679493) (lf 140754603065534) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 16912523388) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 139103322218701)) (node (node (lf 99516339626131) (lf 3195163) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 16912621692) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 6913024035)) (node (node (lf 2214830107) (lf 3490115) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447603) (lf 14630469704) (lf 103916265447603) (lf 103916265447603)) (lf 5167996997) (lf 15638257833)) (node (node (lf 8265006124671624741008) (lf 3342703) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 94905178124558541550665770) (lf 1818774) (lf 16040927409)))) (node (node (node (node (lf 1204357) (lf 1666398938913718322) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 52232909905947)) (node (node (lf 1695879) (lf 17249018081) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 14228185172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 123710025195727)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 11274879016) (lf 12819226791) (lf 12819226791)) (lf 1026937276495052932) (lf 6778560549)) (node (node (lf 1302559) (lf 3277139) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 130857656139978))) (node (node (node (lf 1220741) (lf 8523833435) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 1187973) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 122060489179290)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 17046757502) (lf 129204361732267) (lf 129204361732267)) (lf 11806208974138999439392) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953460905) (lf 125356405981236) (lf 12953460905) (lf 12953460905)) (lf 5436416071) (lf 61029808136231)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119897) (lf 138553901154406) (lf 66524279119897) (lf 66524279119897)) (lf 12396644407632502292496) (lf 69826438324327))) (node (node (node (lf 237585) (lf 2089087) (lf 237585) (lf 237585)) (node (lf 6912532515) (lf 14630821978) (lf 6912532515) (lf 6912532515)) (lf 139101174472877) (lf 123709890978005)) (node (node (lf 29138736029715) (lf 3293455) (lf 29138736029715) (lf 29138736029715)) (node (lf 368683) (lf 14630920282) (lf 368683) (lf 368683)) (lf 9445602264933595545760) (lf 1013431976714698912)) (node (node (lf 120407194837147) (lf 3195197) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 87046200935750735069642768) (lf 3539303) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 864792845361676440) (lf 6241820693) (lf 17114718415))) (node (node (node (lf 918828892453732484) (lf 141304359002361) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 1187847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8523358271) (lf 9298167940976811344076)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 98966247473176) (lf 3288719399) (lf 3288719399)) (lf 15235375299) (lf 15504023779)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (node (lf 101716973625493) (lf 15704342600) (lf 101716973625493) (lf 101716973625493)) (lf 761933) (lf 136904835899561)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 94905178124557991190806554) (lf 6510256201) (lf 17248886993)))) (node (node (node (node (lf 1335431) (lf 206716307046456) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 104576584825608357357895706)) (node (node (lf 927837191354318982) (lf 9482770506747171569856) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 15033491552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1144019871287689374) (lf 17114603743)) (node (node (lf 2214797335) (lf 3162411) (lf 2214797335) (lf 2214797335)) (node (lf 1450033) (lf 125355600674856) (lf 1450033) (lf 1450033)) (lf 43435608825923) (lf 125909316706469)) (node (node (lf 6375612447) (lf 3424597) (lf 6375612447) (lf 6375612447)) (node (lf 8120639541) (lf 126458870415456) (lf 8120639541) (lf 8120639541)) (lf 14966989007) (lf 1071985919098699946))) (node (node (node (lf 73735) (lf 8255135803) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 11275378728) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187765) (lf 68725987057755)) (node (node (lf 5570224147) (lf 3211529) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 11275477032) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744829) (lf 6510321697)) (node (node (lf 828750302635278472) (lf 3359031) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959857203) (lf 138550545711156) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 14966579351) (lf 3490145) (lf 14966579351) (lf 14966579351)) (node (lf 66524279021593) (lf 139653681234026) (lf 66524279021593) (lf 66524279021593)) (lf 1008921229322190992) (lf 69826438324271))) (node (node (node (lf 630813) (lf 1720444884831944766) (lf 630813) (lf 630813)) (node (lf 127004935774371) (lf 15301910628) (lf 127004935774371) (lf 127004935774371)) (lf 7084401006900703232156) (lf 121510733455565)) (node (node (lf 46732801155093) (lf 3195157) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 15302008932) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 1153045214430625952)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834773) (lf 123158187999296) (lf 33538661834773) (lf 33538661834773)) (lf 129207314800843) (lf 66527500738601)) (node (node (lf 123708011454623) (lf 3178861) (lf 123708011454623) (lf 123708011454623)) (lf 1116998273120665752) (lf 14765695172) (lf 131407411994799))) (node (node (node (lf 253959) (lf 17249067257) (lf 253959) (lf 253959)) (node (lf 89464347826477860678565896) (lf 10201653272) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228341791) (lf 9298154428528259072156)) (node (node (lf 7822122132367603810436) (lf 3359011) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 116558433779736) (lf 4228243499) (lf 4228243499)) (lf 55531042021443) (lf 15772475619)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (node (lf 828761849185206420) (lf 119860995244116) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432133) (lf 7449960547)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 103916399648939) (lf 5704851481) (lf 140753462165712))))) (node (node (node (node (node (lf 155655) (lf 140753059315888) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 3473785) (lf 15235063971) (lf 15235063971)) (lf 105015911211163) (lf 8120770585)) (node (node (lf 647215) (lf 141304358772929) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 12482723847) (lf 101716705222821) (lf 101716705222821)) (lf 8523341855) (lf 53332690034719)) (node (node (lf 2080563219) (lf 3195173) (lf 2080563219) (lf 2080563219)) (node (lf 11879702699) (lf 128653061865496) (lf 11879702699) (lf 11879702699)) (lf 97926681079912863791333380) (lf 8634112179769926238370)) (node (node (lf 14832345243) (lf 3490127) (lf 14832345243) (lf 14832345243)) (node (lf 3422871575) (lf 136353669906516) (lf 3422871575) (lf 3422871575)) (lf 5436465227) (lf 7181262891))) (node (node (node (lf 873787397950718084) (lf 16712007864) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860077) (lf 121510733373595)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 58827831894059) (lf 15704342535) (lf 58827831894059) (lf 58827831894059)) (lf 35738356260913) (lf 17114587355)) (node (node (lf 3825410069) (lf 3178801) (lf 3825410069) (lf 3825410069)) (node (lf 106114751783085) (lf 139649252048936) (lf 106114751783085) (lf 106114751783085)) (lf 13893165251) (lf 125909249589412)) (node (node (lf 6375596055) (lf 3391835) (lf 6375596055) (lf 6375596055)) (node (lf 8120639529) (lf 126459138850916) (lf 8120639529) (lf 8120639529)) (lf 14966972615) (lf 8389484589))) (node (node (node (lf 1237127) (lf 141304224522429) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 12885426181) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 68725987057749)) (node (node (lf 10403094675) (lf 3260685) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 12885426193) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744817) (lf 141302345490641)) (node (node (lf 50031738724379) (lf 3211577) (lf 50031738724379) (lf 50031738724379)) (node (lf 417811) (lf 119859250413626) (lf 417811) (lf 417811)) (lf 58829979607107) (lf 1044962122311188646)) (node (node (lf 35736342749209) (lf 3424613) (lf 35736342749209) (lf 35736342749209)) (lf 101716973658265) (lf 6107586579) (lf 16040943847))) (node (node (node (lf 1679505) (lf 141304358756543) (lf 1679505) (lf 1679505)) (node (lf 1035923583082487942) (lf 16643981317) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9298023808193998979228) (lf 123709890928845)) (node (node (lf 86321931657363) (lf 3227927) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 16643981329) (lf 12684992683) (lf 12684992683)) (lf 6644392003) (lf 6778806307)) (node (node (lf 981871590655615122) (lf 3547567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 138551351017536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173263995074) (lf 136904835916005)) (node (node (lf 7084274890716363292816) (lf 3211631) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064422427) (lf 120960574849172) (lf 9372022478413690945710)))) (node (node (node (node (lf 548883) (lf 811091) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 3219847) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 52233044189211)) (node (node (lf 1695889) (lf 17249050849) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 589831) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117051) (lf 69825364451359)) (node (node (lf 10671562903) (lf 3211559) (lf 10671562903) (lf 10671562903)) (node (lf 11745452199) (lf 98967321215016) (lf 11745452199) (lf 11745452199)) (lf 125908377247941) (lf 6778806309)) (node (node (lf 14832345237) (lf 3162451) (lf 14832345237) (lf 14832345237)) (node (lf 1396146674166186006) (lf 125358956118106) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7449731147) (lf 131407411962027))) (node (node (node (lf 303109) (lf 8389615707) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 1106053) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311925) (lf 122060556427418)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 10994736881380318609451) (lf 16912449543) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238779568160) (lf 17114587343)) (node (node (lf 101715094462601) (lf 3309873) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 116560312827956) (lf 106114751766697) (lf 106114751766697)) (lf 1035941177349128326) (lf 61029942616103)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023605) (lf 139653278580836) (lf 66524816023605) (lf 66524816023605)) (lf 1712209) (lf 1639378441197944876))) (node (node (node (lf 79790579942186610048679940) (lf 140754468700348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 14227767301) (lf 3154452519) (lf 3154452519)) (lf 106115557138605) (lf 68725718556701)) (node (node (lf 12013756563) (lf 3211535) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 14227767313) (lf 3288703019) (lf 3288703019)) (lf 106115557105825) (lf 123709890896033)) (node (node (lf 10404368998033204142098) (lf 3506491) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170915) (lf 128655343566906) (lf 12148170915) (lf 12148170915)) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 53330676293661) (lf 3408231) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184553) (lf 5704933397) (lf 17114718439))) (node (node (node (lf 1417373) (lf 140754602934462) (lf 1417373) (lf 1417373)) (node (lf 31338833174565) (lf 17046683653) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956091) (lf 139103322218653)) (node (node (lf 117108525670547) (lf 3244315) (lf 117108525670547) (lf 117108525670547)) (node (lf 846773498580123812) (lf 17046683665) (lf 846773498580123812) (lf 846773498580123812)) (lf 15235326147) (lf 7181459523)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (node (lf 101716973740197) (lf 15033172040) (lf 101716973740197) (lf 101716973740197)) (lf 630859) (lf 136904835915945)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (lf 94905178124558541550665754) (lf 1622166) (lf 17248936145)))) (node (node (node (node (lf 1335429) (lf 1859763) (lf 1335429) (lf 1335429)) (node (lf 24741763391523) (lf 3441021) (lf 24741763391523) (lf 24741763391523)) (lf 1548349) (lf 50033349713947)) (node (node (lf 1433759) (lf 17249018049) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 14630469639) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 140202833862875)) (node (node (lf 18143619768341) (lf 3424553) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 116559507521576) (lf 16040452263) (lf 16040452263)) (lf 8412670172895966150788) (lf 13134550210374361710628)) (node (node (lf 2214846491) (lf 3342675) (lf 2214846491) (lf 2214846491)) (node (lf 4362543157) (lf 138553095848026) (lf 4362543157) (lf 4362543157)) (lf 100949364644900102929465414) (lf 130857656139946))) (node (node (node (lf 1351813) (lf 8523833403) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 10200743941) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 1810525)) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 10200743953) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421881) (lf 6510338141)) (node (node (lf 720660063086346376) (lf 3473717) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7084346957107568115856) (lf 126455917625396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436416069) (lf 13208364209916567371846)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 139653412798566) (lf 35737953443865) (lf 35737953443865)) (lf 14027448525) (lf 61030076833871))) (node (node (node (lf 368657) (lf 69826438225983) (lf 368657) (lf 368657)) (node (lf 6912598055) (lf 15033171973) (lf 6912598055) (lf 6912598055)) (lf 139101174472861) (lf 123709890977997)) (node (node (lf 29139004465171) (lf 3326223) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703013) (lf 15033171985) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 1153045214564941984)) (node (node (lf 102814874558611) (lf 3277117) (lf 102814874558611) (lf 102814874558611)) (node (lf 837768498751226002) (lf 12885491776) (lf 837768498751226002) (lf 837768498751226002)) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 123705863954589) (lf 3228009) (lf 123705863954589) (lf 123705863954589)) (lf 1116998273120764072) (lf 51132995510293) (lf 17114718383))) (node (node (node (lf 253969) (lf 17249067261) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582308) (lf 1105937) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956079) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 3211553) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 102264782405656) (lf 4228259887) (lf 4228259887)) (lf 1017924579749298371) (lf 15772459235)) (node (node (lf 4093911069) (lf 3375433) (lf 4093911069) (lf 4093911069)) (node (lf 103915996881045) (lf 16643981384) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 16712016041)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 105016045559987) (lf 8120967253) (lf 17248886961)))) (node (node (node (node (lf 1597575) (lf 141303956185273) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 104576584816600607743361050)) (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 15301640199) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 15101321375)) (node (node (lf 1677910025) (lf 3195179) (lf 1677910025) (lf 1677910025)) (node (lf 35737416622121) (lf 126455112319016) (lf 35737416622121) (lf 35737416622121)) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 2080595991) (lf 3473749) (lf 2080595991) (lf 2080595991)) (node (lf 4362543145) (lf 128657893703776) (lf 4362543145) (lf 4362543145)) (lf 16040730831) (lf 8389484645))) (node (node (node (lf 188423) (lf 2072701) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 12080021509) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187757) (lf 53332555816989)) (node (node (lf 3422773267) (lf 3227913) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 12080021521) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389105) (lf 12986944728738600452128)) (node (node (lf 828750302635262088) (lf 3408183) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187619) (lf 139650057355316) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (node (lf 94300641436780481642561560) (lf 138555109113976) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 6107603027) (lf 69826438291535))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 127005338443943) (lf 15435874309) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697964) (lf 139103053766869)) (node (node (lf 46732801187861) (lf 3227925) (lf 46732801187861) (lf 46732801187861)) (node (lf 368677) (lf 15435874321) (lf 368677) (lf 368677)) (lf 5033730115) (lf 1859683)) (node (node (lf 120407194820755) (lf 3375425) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 125357211287616) (lf 29140480991253) (lf 29140480991253)) (lf 129207314768067) (lf 57731139051561)) (node (node (lf 106113677893785) (lf 3195245) (lf 106113677893785) (lf 106113677893785)) (lf 1531963) (lf 120960574849172) (lf 140203773485263))) (node (node (node (lf 385031) (lf 141304358969569) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 11274616839) (lf 97318121824421) (lf 97318121824421)) (lf 8523341883) (lf 9298167940976408625308)) (node (node (lf 7822230220957683957892) (lf 3391779) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 119856968712216) (lf 7449468971) (lf 7449468971)) (lf 55530505183301) (lf 15504007363)) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (node (lf 846776247694688404) (lf 123159530176596) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832771277) (lf 7449960523)) (node (node (lf 87650737709102135901454371) (lf 3375481) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399648923) (lf 8120868889) (lf 140753462165680))))) (node (node (node (node (node (lf 286727) (lf 1007715) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 3506553) (lf 11476983971) (lf 11476983971)) (lf 102816351084699) (lf 1549304248150851608)) (node (node (lf 9961593105864873607174) (lf 17249050873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 12483354682) (lf 128104984289445) (lf 128104984289445)) (lf 96114251527134608856825886) (lf 69825498701903)) (node (node (lf 10256524826167014998022) (lf 3227941) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702695) (lf 136349643374616) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 1876069)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666500304918) (lf 138552693194836) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 6376005711) (lf 61030076801067))) (node (node (node (lf 1089541) (lf 140754200363192) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3539327) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860061) (lf 122610245001371)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 58827831861283) (lf 15704580202) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260897) (lf 14967070879)) (node (node (lf 88520954929301) (lf 3211569) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702701) (lf 102266661453876) (lf 11879702701) (lf 11879702701)) (lf 127007486173379) (lf 127558718357668)) (node (node (lf 6375858207) (lf 3440987) (lf 6375858207) (lf 6375858207)) (node (lf 8120639513) (lf 128658162139236) (lf 8120639513) (lf 8120639513)) (lf 16040714439) (lf 8389435469))) (node (node (node (lf 1368199) (lf 17181941980) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 12885991488) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 68725987057741)) (node (node (lf 12013707411) (lf 3293453) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 12886089792) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744801) (lf 123710025113761)) (node (node (lf 50031738740763) (lf 3359035) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 123157785346106) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 53330676293663) (lf 3457381) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280873) (lf 12470404363979179180050) (lf 17114718443))) (node (node (node (lf 1286277) (lf 140203773386943) (lf 1286277) (lf 1286277)) (node (lf 1035923583015338118) (lf 16644087928) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1564735) (lf 139103322218709)) (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 97322144410151951708749891) (lf 7181492323)) (node (node (lf 981886983818403986) (lf 3391811) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464594523139899412) (lf 139650862661696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 128108608659625)) (node (node (lf 8264866511433774596240) (lf 3285391) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 32439015923739) (lf 14966907031) (lf 17248936169)))) (node (node (node (node (lf 548899) (lf 811059) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 3375485) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 51133398278171)) (node (node (lf 1302663) (lf 17249050817) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 1105992) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117039) (lf 12913153249393756454942)) (node (node (lf 10671546515) (lf 3309863) (lf 10671546515) (lf 10671546515)) (node (lf 12819226795) (lf 102265856147496) (lf 12819226795) (lf 12819226795)) (lf 954875284410613892) (lf 7047258181)) (node (node (lf 14832607389) (lf 3195219) (lf 14832607389) (lf 14832607389)) (node (lf 1396149973103722518) (lf 126458467762266) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6375989319) (lf 131407411765419))) (node (node (node (lf 565253) (lf 8389615675) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 1187845) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311917) (lf 999920078253801626)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 16912539772) (lf 96218878664867) (lf 96218878664867)) (lf 11806208975238779502624) (lf 17114587295)) (node (node (lf 88520954912905) (lf 3375413) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879686313) (lf 119858847760436) (lf 11879686313) (lf 11879686313)) (lf 4899528773) (lf 61029808365607)) (node (node (lf 12819112095) (lf 3342685) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 128658296356966) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412361) (lf 1639378440795291692))) (node (node (node (lf 684626317392527492) (lf 16980345020) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628003282983) (lf 14228168788) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138589) (lf 105180088500219139439820828)) (node (node (lf 801725406134829203) (lf 3244303) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 141302345474209)) (node (node (lf 87421711769747) (lf 3522875) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (lf 129206509478091) (lf 57731273498697)) (node (node (lf 53330676293657) (lf 3424615) (lf 53330676293657) (lf 53330676293657)) (lf 136902151184537) (lf 51132995624981) (lf 16040911055))) (node (node (node (lf 1679517) (lf 1153061708313116862) (lf 1679517) (lf 1679517)) (node (lf 57727649128487) (lf 17046741118) (lf 57727649128487) (lf 57727649128487)) (lf 4362592303) (lf 139103053717709)) (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 17046839422) (lf 1433647) (lf 1433647)) (lf 13624729795) (lf 7181459491)) (node (node (lf 4093878299) (lf 3227973) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 15301640264) (lf 103916265447589) (lf 103916265447589)) (lf 663629) (lf 16712016101)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 94905178124558541550600218) (lf 14899789974) (lf 17248936113)))) (node (node (node (node (lf 1597573) (lf 1851570) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3506557) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 104576584825608357357961290)) (node (node (lf 1695903) (lf 141303956119745) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 14630838362) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 864796144299262110) (lf 123710025195679)) (node (node (lf 13745439023113) (lf 3457321) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 119858042454056) (lf 16040583343) (lf 16040583343)) (lf 1026937276964839556) (lf 128108474425541)) (node (node (lf 2214846487) (lf 3375445) (lf 2214846487) (lf 2214846487)) (node (lf 3825639465) (lf 139652607492186) (lf 3825639465) (lf 3825639465)) (lf 14027448523) (lf 130857655943338))) (node (node (node (lf 1613957) (lf 8255266907) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 10201636888) (lf 125905692598437) (lf 125905692598437)) (lf 95507501207548606221221916) (lf 53332555817045)) (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 10201735192) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421873) (lf 53332690051105)) (node (node (lf 828750302635278484) (lf 3506485) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466419) (lf 128654940913716) (lf 1466419) (lf 1466419)) (lf 7047094345) (lf 13208364209916567371814)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023593) (lf 136355146301546) (lf 66524816023593) (lf 66524816023593)) (lf 15101206735) (lf 61030076833839))) (node (node (node (lf 630801) (lf 1720444884832075870) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 15033475168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971885) (lf 139103322218715)) (node (node (lf 46732801122323) (lf 3522835) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 15033573472) (lf 4094042157) (lf 4094042157)) (lf 9445602264933327044768) (lf 9445746397716005126304)) (node (node (lf 120407060603027) (lf 3162431) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 57731273269289)) (node (node (lf 106113677910169) (lf 3391851) (lf 106113677910169) (lf 106113677910169)) (lf 1116998273120764056) (lf 12544200348022960848916) (lf 140203773485287))) (node (node (node (lf 385041) (lf 141304359002337) (lf 385041) (lf 385041)) (node (lf 89464347826474012186542088) (lf 1187975) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956063) (lf 9298167940976811344028)) (node (node (lf 117110136348821) (lf 3244321) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 105563317338136) (lf 7449485359) (lf 7449485359)) (lf 1613893) (lf 15369789635)) (node (node (lf 6241394717) (lf 3424585) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571364) (lf 16912449608) (lf 846777897163571364) (lf 846777897163571364)) (lf 13758980293) (lf 1117020816129425576)) (node (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 105016045559979) (lf 6510256153) (lf 15638077617)))) (node (node (node (node (lf 1335443) (lf 17181909224) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 104576584825607806998102042)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 15301927012) (lf 1400875) (lf 1400875)) (lf 1144019871287591070) (lf 140202833862863)) (node (node (lf 3825410071) (lf 3244331) (lf 3825410071) (lf 3825410071)) (node (lf 35737416605737) (lf 128654135607336) (lf 35737416605737) (lf 35737416605737)) (lf 56630151028807) (lf 127558718603460)) (node (node (lf 4228112411) (lf 3490133) (lf 4228112411) (lf 4228112411)) (node (lf 4362543129) (lf 136354475212896) (lf 4362543129) (lf 4362543129)) (lf 13893198023) (lf 7181475917))) (node (node (node (lf 319495) (lf 8389615677) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 12080685108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187741) (lf 68725718605909)) (node (node (lf 5570256915) (lf 3178765) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 12080783412) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389089) (lf 123710025212113)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 105565599039546) (lf 3557187603) (lf 3557187603)) (lf 50033081278531) (lf 128108608643271)) (node (node (lf 8191210140627843104918) (lf 3260771) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703145) (lf 139654620758136) (lf 106115288703145) (lf 106115288703145)) (lf 5704933443) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 14093884496544365527102) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 15436128358) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697948) (lf 121510733455517)) (node (node (lf 83417800140907063963435012) (lf 3277077) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 499757) (lf 15436226662) (lf 499757) (lf 499757)) (lf 5570601027) (lf 6913040483)) (node (node (lf 120409073901723) (lf 3408193) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661720085) (lf 126456722931776) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 66527500509225)) (node (node (lf 123705863938201) (lf 3309933) (lf 123705863938201) (lf 123705863938201)) (lf 34638710399003) (lf 14765695124) (lf 140203773485231))) (node (node (node (lf 647175) (lf 141304358969537) (lf 647175) (lf 647175)) (node (lf 128104447402149) (lf 11275395112) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705583) (lf 1826911)) (node (node (lf 1237015) (lf 3424547) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 123155503644696) (lf 4228243495) (lf 4228243495)) (lf 55531042054213) (lf 15504007331)) (node (node (lf 10805813403) (lf 3260747) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 125358553464916) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 7449960491)) (node (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (lf 103916399583387) (lf 8120967241) (lf 130857454665904))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x332e20a84ac999328045018960998f06f424f4cc590b6164c42c48cd810e053446688eb941a23aa660ccc1125d330e635885a998322e450d885a997f0ccc26b4cbd888e103265dcc170e7132e63e985b7100132de4468846996b14340394cb3883a210a48bc93504ee22ce45989169963199c657c877108d32b6409892f143a27ba655c7cd0ff932a6351855b0c65329e2208848994b141c2ed4ca38cde211a650c843193f27fc64eca131421326e44b881e99331a742f54c978cfe216a64ac87b103d324e5f2892e915f22bc4e64c918d06216a647c69b0bd5317662e8916991b1a9c2f84c8b888e2122644c6f3190f08e43904c8586661362641c41707d532062ae863298ff222c4244c7d8ca618b263dc8b7127131e63b8872098ef114c039499f93fe284c4988364916b22d44cf4c759116208a639c88910452666509899898e30f1c4124c6f938e24d2636c6670bb531ae4fe8c69943a286a633cc3f13f9319635285f098c718ec4214c618a3e1cd262fc6df0e2931764f68a0498b70fac4a3c8b9128d3166016802b06c9315e28c85ec98ab1d9440f4c5387862254410497393f625ca628c6e71025307660e8930989f16f45264c4d8ed2312e449881e90f321e4624c4511091311e477892193ce2482622c33b08460d82621c339072e09441b28739188324bc61fca1d139530f627f8714987721f44114c398af2211a61bc3391436288445c88b1125e257449f8363095a04541c54c218b4e308261ac7e30b4e026a619c2c10f3530c63e7809a985f1f143cd4c21862e026a5f6c87b10d1218e37f802490c32fb45ce882b17423084427886310c230845f68b9d10622e8c4158ba1106e2e2c56b8a9b14ae112c2248073185e18bc2a68c2710e130be5f68b9d10c621844188ba307f221c2431cbed173a20c45d188370d4a2e2a430cc2117da2e744188ba310562e844318861108d30ae50e891090c730845f68b9d10622e8c4158ba1106e2e2c56b8a9b1856218c61385a30c5e0fe44254c2d87fa18b2615cbed173a20c45d1882b174230a643a886c984f1254249809a98432fb45ce882b174220dc5c5866115ae295c331807308923082612c6f9102d308e3e98bf0984320c46068ba2983f270c60eca1313fd306e1c487371833250460bc9ed13a12fe6202863297e321d44344bed97f22e8c5f88bed0f1e1e4415f82c115ae2a6c52b8c110136167c2ac85a10be20094065881698231254357887097f330445d08bed17e20afc16082b915ae2a6c52b883317f22e2c2ae855b0aaa009404d807302c20d4c3318c12982b03441b24c1197da2fc415f82c105722b5c54d8a57105220b45d18b8b0aba156c2aa8025013601cc608816106a612540c7840c982710340de862c98232fb45f882bf05822b5c54d8a57105220b45d18b8b0aba30440128c0982c218b25fac48b0819271e45989c697e709441c44bed97e20afc15c8ad71536295c5f98bf5174620a44198ba11716057c0b0815901362fb403987930cc216a43144bf597e22fcc2038bf50f1a205a5facbf115ae295c20282bf15361e4c5f6887102b630225f9cbf517e618cc5c58833174620b45d08c0d90ea21225f9cbf517e20afc15c8bf3171620cc4168ba3174230343c988611091303640a884910ca10325f9cad71536295c3188c11174620a45d08bf30cc601ca5facbf1057e2b5c54d83ff17ea2e8c6068ba1105a2e2c3198c118d561aa404d4c0d97ea2e8c5f883f71819303e37d8816981b21d4605c7c710d53026356809a98031c9438f877304792fd65f883ff05722b5c52b882910662e845c5844b18112fce330863097e32b5c52b8bf517e220542088c0117e62e8c414883317422e2c2258449181318c4603c66100e52fce6008bf517e220542098ad7153612545f94c0197ea2fc440a841108262b5c54d8a5717f22e8c24a84930136153c2ad8c0697e32a6c56b8c01174630245f88794981330045d18bf51536295c24a840f08260d441a980250f322b5c52b855d0aa6301e5c5882d1742112c224807298032fd454d8a5710662e2c3cc855d17f210445fec35106a600925fcc8291742112c5fc4bf595ae2a6c52b8c0103062ff40af816117da1e545f88ba317f22fd25fecbfd18032b5c54d8c0102c203241a9815b1716102c4198ba30926026c5fa859f0b4217c2602c4f70bc1300654d8a5717da30145f7802506a23002602cc0502ca06145c5882d109e2e82602cb8b10662e8c52b8a9b092a06dc0d9840b17ea0d4401284ef0be1300e06885e09803102c3ca81b515ae2a6c18b809b0b462fd25fecb8b105a2e845fa8ad714ae060c22480730af22ff25ffc7c70f292ff65c5882d174220cc5d18bfb90ea211a5fccad714ae20a44198ba1171611245fbc55500e52fd656b8a9b14ae1e643cb87010e0600940b0815b171620cc5f88ba297e71e5c5f8c7df0fba026a460c8cd1147017c45188c0913b22740084bef8e0215743cc4bed8e021c0c0124beb8022017c44e8a0b117d2fa61c48be793fa2f9650e893a97c725ec505898697c3156c5efc6a90c512f761a5843b08192f6e23e885897b3155c27a4bd784a609545eac011010e228450688cc97a723340434bd1916228525e7cb9f16fa2f362fc8b6c979713b427587929793084c3924bc78a161c925e2c0f50bc12f0e1cd83a11651) (ReplayFast.packedGroup 6 0xf2470a4e1b902a1e4a704c7651c071bcc3904dd9956e03d41e0813c9b7320bc2118842996720bc6594c2b9b722b8a50dc7cd0f8e2b7c3738ae29173204c13b8c2b13dd0dae70d8a1b06d6208c573436b9c360dac7048aeb15de376433f8e171171286e70d836b1c122bac5778dd90cfe18d41c98e0315ce22e641480ad015635ec3a5881b13fa22e450d88571c431ec44004e03903e380c2f685191c421dbc56d4e219052389c6908e21158e0f0c55f4e278e96288445889cf0eea1da455d8adf1c4b1b7c6cb4e03903e20a43b78e03079e34c45638abf1a4210b47094e23811229dc09480c30221388619c8393105202ac054885b1a42119c56384d5079a105455d8e1f9086088450c8c7b06c1386e1b58e090cfe18d404680890d821ac43118e1b15ce2bac44a8aef1052022c0448ac7093e348450d88b9141e210c20a842d083a2afc5618e1d8696103270dc6c11bed38662338415099d385e05480a707260e6c1d38abf156e385607a813c9c2734a44214e1195ce37de6fb8ad69c1f2b5c3008aca9c1b303c56f4e0b993a26e2704cdd9011a022432e86670d61381e37387349c0b180c55b4c338e0630ca701c08914ee019451981110042030c28885e09c0303fc62b4dff86720d826fec46710d530160688c049397349c1b0493b9276272c1c4873708ce1ec44354dbb81de0df21b5c06100ca1a6c35286791bb22b5c05680ab10ea36ec606880510021ec43e68adf15c61b9c3a58df715ce1dbc3ba882315b60dac55d4da387aa03d41ed436b86d62afc1108da31172272c6ed4da3925e270438a8da318090dae0328a3306d60dc440b85e109da14426fdc0ad015620026fcc4f10a5937de2ff8aca9bb301940308dd90d361a9433a4deb9bd62b5a6fac2210e2937ce3c684129be3221c3b48804900702b405588870ed2200a6f7c76f100937666ec8ad71bdb2b3c6f5c5f31595379606d83649bb7094439b4dd995de2b3c33f86c10d222b4c2de88331b9a2b9c411881f19c22b7c6ed8abf1bca37ac55d83d11bb137ae56f8adb0dbe1d2c1108acb187a37a64e08de7917227bc19c8812915f09444098737115e27c26f2c77315962aec1c98833067209446f18ac7079e17ec55b4de388e634846f0c3891bbf28846eeca03127d376e6988dd9956e17ec5654dd79442375650189ce9ba70cdc40b4dd184420d846378c3c9b9f1bec3c94dcd959e372e2fc8aca9b93007c01087049b8f094455d486394ee28cc37e88629b8b1bcc40b4dc3882a210a6e0c22106d136fe1e4813c9b7b208c25a808b0112111c24b4dbb815a02ac6dcc7c7100136de3d887349b6b324c1c54db38cba18a26d8ca1d125d36be20a884e9b5b0f1c4104dab8ac218ca6d4c0ab014e1d2c3ad829d1575369e5138963895a22de45b89629b4b1ecc39a4da3882a03441c9837106d22afa6d0c3410715367e3d987369b3b0e246cdc26b09553666234838a9b2f094439c4d958cba211a450ca0d1141364e0e688c19182021a6c8c2db05aa12ca6c7c339071536363c4856d0a8d362e41887b31a6936260e384710961361e06c83629b0b105c2564d83848e1cda6c0c3ad1aff0cec20b83609afb22fc02f4d7b815a02ac402489f8cfe217a44ec89f113935e621688429aef036c1b14d75810e1f0446989b313d10a8615082a70c32185c0a281490a8a14f45f5497b941625ea22fc4eb0aee145222ec45f00da11726b9c88f1ae321246518c769adf1b7c3708bb10f8a2eda6b6c8291086283c45c8a1b17b535ae2dc88049ad3032c0884c7788aa31da6b3c57b0e3d35963e8825f0e85358e6b1866b108d358e42388490cda31da6b0cc390abd34f62958d3c9abf15fc2874d5d804614a43a087450fa209826adc7570ea22dba6acc57f0a29355e3a58035006e292c3ab875d14be296c6aac6f30e45354e423884908a6301a6a8cd4f16e21d7458e4d4f8e9e1d445894d4d8d062e4a6a5c1ad03721352603c663180d35262d185971005351e34c86d098631f446184d0b940a206a642c1e3190924e649c8d0b1035351619984d09a8720cc6904d41845a34fe37c872092f327b44bc4d3d8f9e1d0269dc76b0ffd34e6285871e99db33b45304d3785d601ca69ac47310b134ce36e82470e8534c61e488229a5f0f244104d2d8726208a695c393104934a66348a0e9a4f10544244d258f8e2fb2691c42d18c53486239885a9a3f00b401482510eae09da68eca5d18be296263cc23918f1254e50689529a37115c4244d198dea205a68bc6571099345611c87710b131bd439045878b0e1622689c3bf197d34461df8c849a1f199c4284d0d8cce211a685c8b7141134261a5843b06ed23561df8333099d22b604388ad11a9341e21183ec9a0b20543ca4d0382c218ca680c4e90a5933fe3de885699fb0ce41b24cfb888e213a67cc1610825246645b8918922b280c48a4cf797a2210a67aca1b1172270438a4cf380e614343924c5f805e00b462f4bd197a224ca678c6df0e6933be36f873899db1e7452c4ceb9386244a674c7e110d1339e42b8c69136d3396189809a99c71dbc40f4ce18ed2207a66fccdb12bd16262c4885692a3254421c4cdd8786208a66dca131261336634885ea9387284c4e14cd797ca244266ac3cd1049334e664881a99a31ecc39e4ccf927628744ae4ccd91622802474ca0b11d1)) (q (ReplayFast.packedGroup 6 0x1b7c5bf48a191420042771c5190bdd3416682840a92df27ec4b74ee185ea0bcc1c44edf857e102a76ec4151db703441b14ec789a23b1c14e496d941a25b276cc0c5030203f276bc20104853b56104820708153b4e171840a9da31e745c14ecf84a61bac39b4ecd8f66215a765c2c108153b261a5840a9d8f105410983609d8b08e46844ec38cfe17a2760c6a510e13afe0d5817f03cd3af644c87fc9d77076c0af81be9d731dd44104eb78ee6208275ac3330ff93ace2ac84f49d630d0423e83ec9d5f06e424dc1bd0bd5126624d809509313ab660e83609d5719c433780729d5319ac33680729d4f01bc038845a9d4b1d3440d8c670e713a8e5a6841d16c13a8601b87229d3f0e7474ec34108d20e226d6c7751b593a664f888129d2b094460dc6e718353a2e116872099cb21ec6704c27808e339222ace9910f63a2c60684551d363a546134e9b8faa124c4354e998d5a308a74bc033006e178222ac87b1d1611543e987d51d2a026c357886d1d2706e42f54e8f8ede1c9a22ac87b1d1621ac43486ad0d5e115434d8e8f1d253a5602280490bd93a4e24b8e9186122002747c5bb0afa211a22ac48f08a6115425b809b145a01cc4238e8d8afa2002745c86317f5309e04d8c271d131abc4364e879556026a742c6df0dc22eba675cceb04ed232e50588ca9d0313ac2b04e71806600dc2f149e39416278a737c33b06c1394e60c83889c4721cc4344def95b602b40558dee9c230b043cc4dcd8f8a1ffa4cdca0313352ff62ae8792938b280c4e2493f9ce2288a431c40910c6197456786571bd5218e5758dcd15ce0dac03180610c6a17ac07f8e531c222afc4318bfd1586118c4178db9142a280c49f8e2315de39bc233846910da21fc5634e6f867239d41c58ac7072639a643f88229c472b0c6dc8a15140624fc4178339015602a4045808910a611f42508e7507162b1c1c984ce97fb18d4204836b0bd603fc2f480ab015228cc53b8bfd09de13a431985e107fa100c7118e69099e2bbc56388291bf311cc73a486388120dac2f58e530bd229dc0468e6f0216205c4318df89cff22546704e6f8bd602245198a77011a019408880c30bc217ac01088171cde1bd42884e118812394c3298ad71b9a2b9c1b585eb011229dc04680651c4e2adc0888d69019239fc57788171cde18cc3c58e1110d139fe2f580c9011a0194740846708fa39fc5614e818bd6032407f8aeb1d023a0e44a8cdc9d03214c0458089011a0194563849f039e0e7c73f8ac3083a0d042568ccf071539fe7168413102e39f63c886329ca70dac6e68ae7015a02a403080651ca619f273ac3391af20e5473a4e7b8ede20926fac6df0ea237d24bbca0312ed36de28c8db69cf31f9c3c94dcd9b9a10243298df69cef1b9c3d98dda9ceb28546ee838a928725944a14e738dea1c7a738cc170e6939be01080c91b5539b641888589cd71e442094e6986d638444364e678112018472ec0cd02c536de6db87929ca30f2c2674e4390162162204c36b015a02a40308065081219d471e867a917f0e8440d440988122b9c72188be9b7b08841b24db190ea35ee3e68868943731ac42b49cf9ca2216a49dc355102d102645f840915b60dac72e89cf15de21b4411881f10d20e4c3a587cd14361dd456f8abb109210546de8abf04420ce412883611b6224ea4e7c8bf0cce2b5c5698683106639742048adb1cca338456f86df10ae288450189cf1af6371e3a587751b8d399605680ab1c41398e1c58e6181fe17aa72ec887117d396e6eb8856917f0dac05680a900c2019433c86d9117e22644498ac707422b9a45fc36b015a02a403080650cf21b644498ae7117e1d2c575840915b61d3456f8e3f815a02ac3ce87ff0f8a2b8a45fc36b015a02a403080650cf21b6445f8e0d91262b9a508c25b0e8522fe1b5806100ca19e42048adb15d618d405680a90db22b4c4168a73013a28bc40d89ff1402284c5018899110228445108ac715de35e44218cb3157e1ea43d3879d08622b0c02f8ae3069622fc50584731196216442d85930d1a021c3df8e0c88130dac05680a900c2019471f86790db210244408aee9caf32cc72acc9f1035102671f806100ca19e433d8ad315d620b41b580ad01521b6431a8e5515ce102456f8e5d1cae2afc70b881b13fe284c5088e5a9caf18d41b58e569cbf094402582769cbb1d4c5654e5788122b9c53b808d0bd214b427485e1159603d472b440995ce02b405486d915d617a42f585291596397455f8763081139762f580ff015a02a436c8e5b142a280c49f8e1711322b1c2398d8e9cb735e472cc899158d10263798aeb15ce02b4055808b00c628cc53b8899158e0e846438abb0ebe206c4ff8a011426280c5088a211966210c5618415069634643ff87210f6208cc42c8025058a119c06484089caf181455b4e55815a02a4729c8930db13946635881a9c9f14a42f44e4d819217aa725c5ff15cd39262ff8ad69c8f14ec3c94e4591121b626e3cdc70e6d390e3338df69c830d3c40b4e3f86d602b40548e3b15ce37dc71ec88d0db138ee05680ab110e37ba71cc46d10b1233e46780869c6f1bcc71ac7630e3d38ce44788009c63377c1c549bb937a26ea717c6f518070d2c40b48b1916224cc60183629c5b00840b08daa9c571f1c4384e298abe1e4a708c88110f63842713c0a9014e) (ReplayFast.packedGroup 6 0xde41bf834d047d01460538050955f0e741cf8af095572e6431d8b8c954f2a8c33c85da954717840c685da953f20b44178b4495370b843ca4a9780de058a549c03500660dfa547c049008e1d22545c795150f1c9450ec20114392a0e37a87950e42083450e4a7f8442311253dc37b06f20bac11f4a778aba155431085110bb529d619d83a914d708841b04a2d88d20e742554a298aba13d250ec2e30479284e5e586f50a1a38a2506c8911ac5282e37e8d5c804b293c01249fb948e27ea4fcca6b13f127de52b89f693eb299c4fa49f394de27ca4f7ca6313dd27b652589ec93cf28fc4f349dd946e27724eaca5f13a926fe52d89be937b28ec4de49b3948626ca4d4ca531351026e519809a934b28cc4d249a39462268a021c031008500e6515803892b7009c4ad4a03806a3b5a028c03100a1013e018804e8053027c01d8028813728b404d401d803a026a00dc01b0135006600c809a804b2a4c01249fb951600924fccaaf004927de54d802493eb2aac01249f3956600924f7caa7004927b6547802493cf2a0c01249dd94f600924eacaa3004926fe54f8024937b29fc01249b3950e00924d4ca970049269653b8024934729d4012409181220092047c08f004901260248024808f011c01240438086009201cc0390049256e51480248127024c0124045808a009202fc95b00bd00464ad8010810f26cc04348a9936622a2470c9b311c11bc64f386f0918b279c46248ab93ce22aa453c9e7114d25fe4f3897e9257279c49548fd93f623f2452c9fb114926564fd89d4920f27ec48348e593f6239246ec9fb11b922f64fd88bc92cf28344b34993941a27724beca0d12f92476506891c920b283448248db941a236a480ca0b1201255e50589569237282c48d490b9416242a4c1ca03130523c650188f091a3280c468499194263a62273ca1309cd234e50988d2931f284c4d24949942625224b5ca1d12d523ee50e88fa919328744644965943a268a0d4c965035103064b280c0929f25944a74595937a165246bc9bd11ad26364de89a883fb27b40fe481393f2204a4c2c9f71025260e4f9881292d727bc409496993ea204a378c9bf0de1171e4c985c692cf263c2e34901931a171a47fc9950b8d23f64c885c68b2b26142ca48fb93061652273c96709cd23c64b484e691af25ac27341fd920207f2469c8fd03f9234647f81fc919323ec0fe41a991e206a2060c8d70181021e4698086918b2344043405f9192017a461c8c300bd22ae462805e802322ac00848a991520042453c8a7002122964528010854320e41504c37873230da6e8c75d1ba1357600e8d5c97af00fc5eb4f0f911e354a752c6df1d49359637a8f0e99a31b9c6684cbd869632f261ac6ff1ac930be0248c34820f00f4083432381460c8a5edc6fb185d0c86051832083a302840e841d38142074a070c02b01c1148e41a8bda844b00b41124227805a089a12bc03f04ad141602085228a0700bc282404d805e140a014c0290099038e01580e28b6702942d945b1814a16c206fc02b01bd3ca641488589daf0b8c76b4ca79116329a793c3c31a113b161df8ec49a0301246804d5f806e357a6acc0371ab135a60228d688a5b01242964513806e144a028c04300a116ee05685ba81f300cc07c40fb806603ea07ec03301f90cd6055833483cb02a40f241eb815207aa027c043009d079e05481e6984301246104111808a0442132c04704c9098602382608a1f00dc2874245806a09120f4c0a903d1098e023826284cf011c1334515806e1452288c0370a21145e01b8516848700d4121423f806a08fa120c035048108f601a823c9d7f02a475f4ed980663b62740c5771d01117e01b845e9e4b073c1d584ac9e43063c33e8f1d80e2119268bc55b0c5131462ad879898631a8c3144a018a561d224f8ca1313e23142498cc3112622a4c56784890916026c7908b7d1e3a2e147928a93159e24c4244848b013616dc199848d1712119c7108f27103628045018a2110b220a45c384411a2d3c9e3a58f189e4b0e6c1d38b2d15f610ec0f18d109e3b0ccc78e4f238ab61e4a790cf0d12620ccc6188a93159e1224245809b1e3b1dd478cc7fd0b3a201268bc8591066345c5bd4f078de634f277cc55b0df61f643c94cd58eda2092618c8951e0d24c61998b6919aa2e1477c8f1d16d224c45c08acf152630c478c84d703623c7e0d685ea926324c43a9874f170a2dfc75bc3cd112a3ada4ecc9ed13b13c76498874b1e323ad278dc74b1d693c6666a8f069e2f0d84499ca0312653c5611b872093af284c4eb4f0f8f2615dc38f4cd592621d2c66a4f09836e1032763c5b90dad274615c840a92633ae45c28b691df23c2475c8b8515262b3c5278f0f16fa0ccc26884d7082a10ec21f843d03c62cb4039804f06720e6c40d85b913fe281450989ed126227441b08ec704261dc43b5880105262dfc5c087b1048e1c3439b48cb9196021a789c54f0f253c4634d886c9e1f3ae4786cf0517093c2e39983889e133ae4783cb8511323bca782c5ff16d13c0e3248f01886a210a77fc30306020e2277ec4851df71a2442d4ef98796181457d4ef781b210d41b14ef582f60d8a463c05f1366231a779cb690bfe2df2778c63b16f53bbe27787929d730f3444a8eb89ddb03fc1c64eeb8ee62092774c4e10e693b9e0f084d49dcb))) (q (q (ReplayFast.packedGroup 6 0x27346d28ce1171d3fbe6fd8f871fde1d2c40f8ba9198240427f7cfef143e4032809cadd15422302806cf871e6d3fbe7c38dfb1fde33048068393104640465338ae71ae62d8a806c2210dc20cec6024fef97523f1c6708ba49bf70cec2e48f87076237ec3418b8d14a22b4437082210eb6206c4ff89c319b6264438a836106ca02dc3cf87a109be10844808d7c9bf73e1c6fd4f93844230126fdcdfb0eb6397e3af8b6e9bf70ec419d85c9103627fc4fe89c319b631a442d8857090211fc3dc8dfb171a2a545688b6b0dc20884462896b0e2a0d9405b84f90b8d37ee1d8881b13fe336c4c78dfb0bfe2dba6fdc3b1067608841b0877d082a0f7c42886350c35276e0fe8f87175a2c945e08b97167a0cec4ed867f1f2629d41d4892f18f62f945048e5f177e17ac07f8dfa9cbf3d4c40d4dfb90460e4c1c5846916ce3e2479a49db967a0cec5e08b25156229b45d683dd1bf62efc72f8f93094629d449a892f138e305c6708bb516f2207c3a582210dbe25ac38a8571109217142e18847031e116c165852f0f5a1ce44ed824b1139397e5bc881f1cbe3f663b48bb49cbf088419d881f0e96208c1c986e1180a244c5768ab114da3f644e48c7b14ea2d9c7c48e5f16153f66110833b0dc230144e6871509ee17842ed80d10c6a0d94497896512d614bc39a87390f6e1df4125861b0f6a3f62602c9c319b61c5460283649bf72eb45928f530762206c4ff8cdb14ea3e4a0fecf8719c637ec8068ba31742295c56b8b1917162cc47eb868b0d1a2e745cf83b115ae2b5452a8a9916da1d7c40d89ff140a336c0fe8b9b0de61d8c7f7900f8e423fd45ad500d9bf6338c803868320172e4c804c5ff16d5401e6718ffca00b1bb4801c5c3132107f660b833b0dce26442e285c320021cdc3db88cf114a0a9c10b81fca003093c1258bd49bf7338c6fd8fff97463ff67f18bbe9ff71d7c40d4ff99fc62e8a7fac2131b013f8e2ff8b789bf7338c7c38dfb1742295c56b8b19173e2cc47eb83b1173a3f8c5cd87550f66286e50d881a9fc71d8c7f18a211fd733347f4c81b0ebe2db27f1cad710b611b47f78b5a9bf7338c6fd8fcb977a3ece2ff8b769bf737ec59c8f9f8bfe2caa6fdcf871f963ecc6fd8a21144e24cc6ea8ccd116e3f8c5908f9f16c611b420b8ffb075212ac1388e6e9fc73d743aa8fe89bf7216c42b846d0f621ecc6fd87fb0ffa3fac1988ff51d423f8a7d9cfcb0e963ecc5108a271266375466688b71ff23fec1d6881a9ff7105c2368a6715ce2c847eb83a9176e12ac737826b1b3d3fe67d98a21199a3ea43a58ff79eee206a7d9cf8710b611b47d94ff58dea298c6b94feb948e3f5c5b04fcb9f0e3fac7d9846d082e216c5108a271266333445b8fe50de63f2c1d68d81103612ac1388f5c9f97105c59083a91f953f9620b8bb1163a3f941d68d811fe709c42554ff18bfe2dc27f7c6f31d4234f438f8fed0a1a201463b83311d5621427f6cd670b753f8e7558d671fc53fae7c3874b1f6611b442d8a21199a1d8c7f24fb39f6617fc7d44fb39f662d527f4c81b1fcf0ec47ae4fe597622c741d8881a9fc731dc4284fe1883e3f7e10e83609fbb305c51185229faf3f5c7edceab108d3f662e285c3028e2f527ebc6f510920bac17287250f2a1e6428585a31ac13f562a4897b1af93f3e37a8793108e212461c8fce9fa7252c4d382a107d536766ce8e6e9fa31bd442388490e3e15fc7e7c18f0ce93f3645b8a269f8f3cdc23e839704a23f1a7e5ce6f1f93084c3904fc79bbe3dc27e2c76f0e413f0e23e8bf29f830f3c4134fbf9442287c5138933129222dc7dec36307da3c94256816b016606547ddc14d01c23ee646e88ec9f6f11f41c54fb58dce1ecc4c88a1f10ad3ece5258acb1ae13ec652f8adf1ae22d7a7d7c6f30eca1d027d6c50b09e93eae2dd88049f533e7c5b14fa78b3216ea7d2ca5b15b6216c2368d7116b93e8e42d88570f721e7c3d084211f43120423f88c09f3f299c5738d709f3b038445388de9f371da44104f99882a21427cbc14917d53e5646e88c29f2729bc5778d7116cd3e4663b88489f1f2b4c00e8019003626a27c6c94307113e2e19d89909f130f3c4114f87906a20ec5cb4f8591ca233a7c1cf371f03264450f4f7f83a222ac47c4f7d8dbe2642660c46d198229d27bdc8eb17a53de67bc83b7075a2c327bccb1107622ca27bbc3a507362c327bacf731e7129d620b8a749ee720d44198b449ee30d041c44f6f85661e5a7b6c5e109d217b27b5cb9f0c762e4a7b4c6ad0d5e00727b3cf4309e217b27b2c469083a12aa7b1c9bf0f3a27ba7b0c0f7089e0de27afc3a7074a2bc27aecb190bfe2c4a7adc1b702c93d661dd804b04f53d5e79b8b409eab2e8c31d8b969ea72eb43ad8b249ea30c4418a82109e9f097c3a44f4d969e3cdc5df4f4b8f3a2eda7a4c2c10f293d1e2d087929e8b20bc4158b4c9e87012402285ec9e833cdc57a4f3f905a20ac5c84d9f8dce367a79ccf371e713cf60db81629e772eec3ce8bac9e73348459f4ea1806a3a8279bc47d10b53cd65858ba31e6718045bc4f3196960d0423e83ea9c4b2eb45928e2517693cbe01a803306f53cb6381834d102d3cae417882916a53b5e38088169c5338a474cce990bfe181457f4e9996da180c57c4e29973e2c1c3008b749ac71bf43a04d5d869a205c10283769567) (ReplayFast.packedGroup 6 0x41462b68788a09f23ac48e82ab07e202cc0a6504d943a1e52825c6f50e49412637987630e413efe8218d951f7e2e1280ec2210dbe1efc80e4fbf962a0ec45488acd149e2b3c7df86890d0e161442389ff1412301c66d8949116e41045ab84531091410619d846d082e410249cc2210eb624e4737503f92660d8c808c0d10bbd3fbe0fe903f170e2c8c5e08fef0cfe207c2f580ff20221dbc5d550118e960e5c19d822108fa0e2c49e8c050dbe1da45d94fef964640447f78baa9f7b289c45b8a1f12922884499833b08da105c7de4fef903e1d947f750119646330480850478c022dda81fd03f208736545c4503f9b2a2b3c5278b15159a2a447df867f0d121a1c4238661180e34b46a98b5708da410c81f504585fa2332821c4170676288450f8a271266252445b904186c60fb42558f25095a02cc0b5831d01c22374467503f949e2b3c4248c7705d22d5c23688590f6220047d385e89f7f293c567833b0c12354c5ab846d082e0ea47df885a9f7702cc7dd503d8b423a021efd03507d907f60fe83df16622cb4819c5f316550f7e0fe83df20662f3a81dcc7b14123fa281cc7c50e8140ce0fe83df16fa2e2c2de8f87206640de6718b98a06b253c513503396320cec819892f12d61b7c6708b9aa0670884696833b06ca29d406d856996b63e2457f43df83fa3e1c1ef8b89172e15a4818c5f5177d15a65c485bd164a15a4817cce3175940362fb8b0a8ad30cec2fb8b0b103e208c1e78b6714ea24bc4b586df1fb10f7e0fe8f8707be15a480686830bea2dea816c3b11fc30cec7f0500d8bea4032815c3650ba320342e88714a01b0f7c1d8858513fa3f466348f368b0b206c3af8b688ad33e1c2c28b87172a2ef43418f370d0618dc2de8a69155a0cec5108a1f144a260c4c789bb0bee185c30c81450292051c2b48db599c62eaa2c2cf870b0a40343418b7b172636d48144fcf8bee2bf26dac6830cfe0cec2fb8afd104617ac1c983cf1b69367663783648b0b28944dd8a1f131e288419d83dd1b3a2e145328aa9172616f431b8683130617dc30c86170dba05140a481470a7615a45d48781176e3f3c42488470f32063c17283110cea0b0c2bf82010e4915a62728cc10dc21b94450801111ea26040e886bd0ad216142a44d9d9b3a1a0c5bd8fd12053338c5c64fd1944224cc53a8fd09b3b36748108b7aa04f16fc2e0889ca04317cc5b54fd196b217dc7c48afc9f6b1d7461e4d9da04236747da8fd10bee409640f882320460f3c58087651f8e2c0a811cfc720493f465bf8b8320463f427daca27116e287c4c78949144224cc19d846d082e0ea479283ed1cde0d8c25683eb095631640a28149042e0874050831d0556248c48f88e1118e038431c85bd0c2e260c27288a5153a2a943b78fd09b3b367419d881f1046408c2de8fb50bee40941e78b010eca2c0a812cb5d0eca2d7a811cb7f0eca3f1c5c04d9d944e22dc5108ddd12660cec236841707523672810cd2d0442407e51089331a4e39ba80dc5f316a90f7e58a83df203317d459043df962e2c5431b85bd07be2c4441183cf1fe717dc5784fa581b62bc21efc68314fa28e419d846d082e216c5108a1f144e37744c18949131e22dc1f683eb0c2e3c940a4814703f6139445088e31046041c1c9838a83fb3e1c0fe83df1742295c56b8b1917162e645988fa5173e0ec43ad881b13fe336c53a8d7116b53e9619d8b1915ae295c5d18823103e3e945ce8d7116b611b453a8417198224bc4a38c6907da0fac42c8613053e1ec44b586dd0f293e963a5839306762c641108ba30dc2301449e8a1f1e6e11f4529c38b13b719fc73043df83fa3e1c4ed83df161a2ccc51f8abf16762cbc3418d71165211b442d8a211bba3e9459c875b14a53e9641183931bf73dc41288ce116692b4e2e288a494a711b41db89ce87bf276c0fe8f87067637ec7d283b107be2eac56d8a5b171a1a0c6b88b5d08da105c42d8a21144e24cc66688b706c23fcc40d43df87621d6c40d89ff19b629d41ef868314a62b4c5ca8d7116b10f7e11083b106761d6c40d89ff19b60d844fe8c6910b60f7c80c901b1729407638a8bd30ae2228a80dccdb06ca03444c785df180a18d44068618a03308841d889cb99b6272a7d4c7ad00be27827d2cf871f522eac56d8a5b171a2ea43418fa5104635c45108a2707262d744998ddd116e405e2368417095639bc80ac26b1ee13ea67d4833b0cfe1a0c5298ad3172a2e4c41185eb1ae20e4c6dac0ff16b211b46da8a749f533e1c6608fc71f522ef4808cb651f122ddc7d8c60116113ea67c38cc11f523e1c6608ce11f6137ee6fd833b13b607f42e48f8716462c6c55d8a3b162e1a0c6b88b1108da105c42d8a21143e289c4998ddd199a252445b83ed07d63c940a2814920222c847bc90151035404620b833b10460e4c2558e6f06c60b54770821b01c20aac49088de9bf7276c0fe8f871bf62c6c58b90110e96207c59090158eb22c4a808c6831eba2c84411901119c22c72808c3930dc20cec3d98857144237746ea87350a3217b407f8fb69f470a9c4694dfb93b607f47c38dfb172a2eac3418fa30e961d6c40f8bbc9f4729a45748aad1f462ef46708fef9f8e2eca7d1c2210762206c4ff89fd19b631a47d18e6e9bf70cec6fd8fef0cfe1a0c5c68b930dc2088440f85e910461d2c28c8393180a)) (q (ReplayFast.packedGroup 6 0x4216005800f0b8d40be042908517462c94817908b87620ea41d78bbf16ce3e24585502f8c8a36e450a89330bea29fc8178bbea10b02141ee8f2b08fa422c58c908d210a424c19d84232122216c5108a1f126632741b185d31b71424619d842303420fb44a58933206f29fc81b5085a11a2c64304909121262b5452a833b084642548428858a12b0cec21187bb0f7e0bf45ce8b9b07d61bec3b4894b126639bc53f82130e422e62848d08d16322b5452a8a990c124244849c3a9075e15a2848c33b0846423c66290859442287c4998c9d1292410c7f08db907da192c84288e91af9423e19d8423118a232c477908f1b72192c3268d7d18b73f841698c5b125d423e19d8a15141e24cc4a3908507d9423658c833b08462e7c1d8893917323fa44ff89fd129231a41f588590efe0a7c3d8907b0f2a2e727f4cb9f1fd22c62845c33b084619146dc8a0f128e31a41f683eb10b2216c34485f3162628543048423072e0bf4499833b1cde3f841b19085042e17344778983124242263c382aaa10f03741b350198d0e1a2480c86451b7228544998609084617d45548ae517a623ac1cb90858676410c1b180d70299420e36f8dd0a1031e9c5f5507f87620cec21189ff13fa327466d89491b7240b4737904306c615cc10b80d70b9e35f446188a512d623a448d86ed029a0aac1f841fd8bea407a042c1fd010a2cec83f8d95165941fe8198b309c6303fc7184fbf92fa2f4a6dac6e50dc62282042c1fd010a2e846da8d9516f936d65d18b1915aa2a643048db516b63efc83c8a75206d41f6390907b8de61bd45cd87b3173941e620b846d106a0cec497894718d20fb41f5885910b6068417e8593136b22b44da868e9f7f2f345cf4db595ae295c6a940859f7e02145e08db520ef17dc58450758b7e17044505065840e0b0a6dacb23072e20d4591833b0bea2ef48328b6508da41cc53a8db4a0e7336c7e550658bea3e245de4fcb927a287c1c589db10b502167df81fd010a20d47e54fd98a1e1c92042c0851f972c947ec83a91f962d9a80bc41720c93f6680b8b250bea2efc7e58b670676338c40f8bad14ea24bc5f2838904a23f6280bcfcb1fa311a45b34fcb95de29bc6a94085810a3f4480b8b211f963de280bcfd1010a0ec41d4901716c5407e2f98b749fa3021480f8fd0a0e3027c051827aa0db04fc316506185ee0c0413a501f8bea405e5338ae71aa53f460428fd1202d1ae635c84ac9fa318240429019203e1a24343846d1fa2216419d841720ca17d419d8aa915ca41844978be5128e0e2c7c280b907d9418619d904306c6035c5548ae51f0a418449e4f8587163bfc7c28106a0c325241f6904507d5407e3048fd110b611b480b4fd19fa2405e2fa8b629fa328844998fe120860cec62c8a27116e287c4a4846d082e3dec25583ed07d639bc1b1831d03e2035c2fa814d155223b447788a51242107c1554085810a0e5c042901f202e41847e886890d0e215419d8849108e41c420a845310c624bc6038be5128e28ac51883ed07d60bf446288e7071602e42fb81069fa3212420a8e6f1fa224ba830c085203e405c830867f10aa0f743d8833b1092211c20a8ea70cc639bc22d892f05d2251c1f6813f100216ec2cb8632a0c3021480b83dd10921054737892f209f31a479c50178426088480b8849108e114c4318c07006e3a3c52d5017a02e3cdc11087b107ba21244238ea70cc6116c174904f20c22d72827c84905d2211c331841510aa19fc11087b107ba41b466d895f1e4a413a836c84905d2211c331841504421ec419d83dd06c6036c827d061209d311e0a68c47055541863b787fca09f01a48308b00a04b17dc57b50238ede2d7280bc33b204641b480b5023944224cc8385017a02e1a1c8275017944e22dc510901704422d7410990231f8e1c843798b5ea03f409480f8522a04b148c04290250d0e1a2419d8a211266413c838c849108e1054229886306c6301c06d906f9f1228da827ca211266410c50f8949043a085c016833b0c1241bc23f846d158a2a244678bd3109210541b180d7209e107c452506f944224cc8218a1f1292377419d8609109210541b183ed01ae036c0a688ed11ca041c1c5506d8902287c4a48a211bba0cec424841507da41ae0ce838aa04b021442b8a21144e22dc80b89330676212420a8e6f06c6088406d9024a0d3218c42350179266377480b50678ede208220fc5bf0dda260a042cd2d157628ec20f867f108e301c331866106760f7404287b110aa3f2c588841720c22bc4832c0db1e4a418e66f8362a0c317ac2f4810d0216058c319859f09de15847a18f918e060adc3ca4085957628ec20f8847180e0b2c330868914fa2ae430480851f222c42042c46d010a216220fcfcb162211b442d8d2d144e22dc50f8949144224cc20b846d14fa2ae43048e6f1ef6107c042505f88da021442d4f7b882e071c256441f883e28ec55d833b059e0fac6a9846d1621021651089332086289c45b8a1f12920cec23684171ef612ac1f68363010a4176059905b829a23bc4958320a0870cec2108fef81ba0d8a7e5ca3b1576354a7bdca27116e287c4a48a2112660cec236841707da0fac1b184ab016605341788f7a9f7f07f47df883520862f027dfc1fd1fde3efc7e550598362135282bc01d0032011a82ac36302da0fb2829c04b04f1) (ReplayFast.packedGroup 6 0x2db407f875f07162f9c40d50f78e06205a87ac62d21ca177a876c8351e6d436e0a286189e9b436c87683dd106a3d32879c1b7019d43c60db8630a1df06ec2f650eda1b643ae2ff8f57906a0f747ab50e983a2439e46288f8a1cb060406280f8a1b72a0c41a833b179f2f3c5908bbd08fa436a871c94912bd436e3418b93072e41cc86d50e1911e2d525e7ca830bfe2f3c5bb50df88fa43763aa825110362f9c7b84bcf8bfe1a0c7ae867f106a0ec423e8b6b0676197486d862d125e04fc4a38bcea1b719742ef80d11b5e0d8a86bc33b21ad2f3e6d783ec95072a0c5e7504586760d8c1f683eb01ae068482250d98f62021286bc4211de943562b988a2a1a7085c1b24d87867610846c350178676405a865c08507d537ee2fa8b14950707f47864085853e1e52004c3dd010a3cac0048b3d161a2a0c8538dfb16622cbc3418f369507002459e8b0d21962a0c6fdca211bba37ea212c42505a60faa868c48108fe2f4a6fdc823072611f46fd4a83801202141ee8f2b167a432c5988a830d6a3cda7dbc3411f6d433e2369036950711f479b8523150632746969028a197002485350b187d60fbc1a4814ca14f2ce484dcf9f16612fa63aa825117d2206a541c843084a109c541508b8aea16ea81bc41d039e12b2814c3411f95401e55f8019003a006c4f34a8396621a1c3448abd150228f43d8900717a6228c3d387a316662cdc3b786f51506205a803c7b10f7e1eec59a8b370df61da43c987fb1a7a429a004c085001240a4592908b164a3d546dc8a1512662e8c53f9007175940a600483dd010a3cac81b839720513bc63228ef0a053002404283dd1e5640a481bcb19162e40be23e8feaa053002419d808508460f747959029171611f4817892f18f6251c6348a1907da216c3068db8a05f11f481b86f197160cec21183dd1e562e7c5e786f11b7243244978947205d40ee4ff89fd129240be63483ed0c1a216a2b4cb9f20762e7c37884231cde085c109833b06c63f845cf893917322e2c23f848115aa295454c8db90ae6190c45188c717a6248c4ef868b205e15a484d90050f5540be4ff8a1f1036215c3a5907c8ad325242b4502980120f740428f2b08fa41547f58a51152a2b448048b93205224bc63d8c69143242c442d50299fd629fc8144feb8c761a0c6dc8d2910b535363228db9141e31a42fa8d4d10b529c62a4898100be29c4008400980122c94845902f00122bb45368ba30c120cec042842307ba3cac7f59055219624bc63d8be5128e28641f683eb1b720b4c32388ab11de0e2c866c19d01720532865cb8907ba3cac82a833b08460d8c8648a15141e37744a383ed1e6602cc07088d911d20e2c0ce814ca193108c19d90c786c60344862cdb9218718d42ef4feb80122e8c7f18bbf1fd642fe7998b0a9fd711a47c48b6698b71b7c3a887148ad302cc05b83f113220bec8544009a05e18241ee80851e56002458c847d119a0ec41d483af0ad22e7a466cad514aa2a6419d84231fd62e7c62d8a15141e24cc4a38c6906c60fb442c885b198a05b405990950342233262dc33b084636e42b98c5b135605c40bd83ed21770d8c81fc93312953fae5be8ad514aa0cec211800d1fd6283c4a38c6907da068442d4feb8676108c6dc86350ae6316c81f89ab129605c41f649ab8c9e22ac4d6400d801a1bc67f58a14801b2df4211893915aa295419d8db90c6a40fc4a5800d02f640ec1b1400d8ae60cec211864f135626bc4d688e900be3f8416987a5125e31ec1f88a09029a206c005800d017e1d54378896a801340bc304808507ba3cac23e8009217e42ea860c01b137942fe1c98f7710462c8285dca3915720cec21190552176216c5108a1f126632744a48e6f06c636e41f683eb059e07c405986471186231c4558907124623bc113814d0f3a020415550bba0aa29f455c833b08461a2434390bb142a283c499894718d20d8c1f683eb10b202cc822400987ba3cac1cb800891fb006c4fa4009a172182419d842320aa41ac85e8a15141e24cc4a38c6918b239bc7f0836314fe0fb41f5885910b6085c05982fd0d12053447688ef11ba248407082ab0f661e1c4c188fd001242cc56c8c5515b942f619d84231b7218d485d885b207e288284fc93d12920fb282ac33b08464152835c6090676108c85e86090676108c6dc8647213e42ec42d8a21143e24cc6ee894918b20fb48359090a17b28545078933128e31a462c8e6f1fc20d8c1f683eb10b2216c10b80b305fa1a240a688ed11de237449080e105561e1c4c188fd001242cc3018ae4a1771ad46dc50b9872e0cec21190b920ab3c0c50a8a0f1266251c82a50b9959a2934304833b084642e442d8a21143e24cc6ee8c9d12920e2c6dc83ed033a191c84850b995222b345268609067642c485bcc9d1f9542d67818bd11ded42ce34386890676108c8588a15141e24cc4a38c6906c60fb41f5885901a64112858c6870d120cec2118db90c8e316c45188c717a6277c85888591442287c499894921220fb2858c33b08461eec17e83eb0f56252c4998a7e98b70cec62d4f959f2a0382857d01106cd42b600580e0a1571ecc5d850a98f060aaa853c5550b75429606885df1521428e2c386bca143177c5c2509f95ca42762ff8ac8a13739bc7f09099842e2faa84bc50b0bb5424619d8fe106c622ac05988ef0299)))) (q (q (q (ReplayFast.packedGroup 6 0x316c39b826b04da12aa85fc649084e210a85ec27904ee0b5419150bb9f7a002459d8887202942e631a8daea16b09447b850b38dd6092c39b50a78bb64256275908f8aee144280ad0a71f7b00240068fbd164a0e5c80a507f8be62e8a705ce0b0d7940565928ba3202a2eb41108a7f126a31ec4e38a191b723cec85f8ba30c8a2e2431a8a6f2186176c07484f718b62ed43e286fb102e2f2c3ca820d151d40567fc8bbf15de2e8c537901518f628646dc86350c8a2e245bc85df0c02176c585850b0a1a03a407989f300e61be41188fc4a02b2e8c8478b25188a108c19d836301a242545b390c31b72285450c8ddd116e41fc2349014a1531bb43d550959ff222545df4fbd801a00245e088871f79424632e85daa11f2e24846c5f316f141fe5168b24a0fb073c0705079827e0fc27dec00d1f7a2efa835ce61071930561098c149fd3088480883649f7b00347fc48cd8cba177a150c6031745003619d8009106a00341508a9914aa2b5458c88871742108c44a8b5b08da0ea44668b7d1f7a216c6628859212a41ac7f48a15141e28644998947116e410c1f684ad034241ce87381d29fd320d42368a5515aa3ef442c83a9153236e431f907914ea31145cc82130ede41f27dec3a908460cec5108a1f144e24cc64e8949116e410c6dc83ed095a18fc3258195212123361d4846d084620d42e48fe90cfe23342f58fbd01fe39d27f4c3a908da108c41a833b1fd2216a835c42306760ebc82a892f18f6251c50c83ed1b72068431f908e83f707ec8544fbd867618d430685df07da034485d4fbb92660d8a35bc57313550a867dd82a1162a17cc58942a19f760a84211883d001a20d419d800907ba11f47f5889508ba2c447de885b0cfe17ac07f8395071639d45f286b712ba12b27dec89516222c5c2e48a3b1576108c41a833b1442287c7de8933193a25241c983ab1b720fb41f58af10c6a04fc14f85df0bb6209406880f30fea0d9c10982ed00e615dc318505f993a24f27ddc2a11f7611f441a833b20be19146dc8c9d072e3f2a82fc8351fd642e45bd4bd197a236e282ac3af1aed40be5e88362a04717cc5464fbb8542108c00688350676172481790230d061a2423e905f072e415485e8a15141e24cc4a383631f760fb282fc835075e42f441a833b075e42d43418423142a286449988b720be40dc5628a892165408e2e48423106a0cec23e8feb10b6288450f90f9126632746dc8635217a177c1c980d106ce08848118824927f1ef428f893f19fd417e015802d06cd41163008a8ca08318ec6dc5017901a1c527f4ca21143e24cc64e90c69bc703448614dbd8eca2092150c00d106a0cec0048dbd16462ae453e888b162211b420b8de3162a0a8433f86830d0e17ac07f83951f960e2c66d89491286410c8228a2710b13f861d590168543222c588841708da29f451c8ab9106a0cec42d8a21143e25244c783eb053e3f8458b85bd0c6e260c30b82a10dba14ec3cc8b1e9fc32c4453e8ab90c120e5419d8417106a11b442d8a1f12920fac51388b7144224cc7378f7b059e417a6f1cdbd16460f746f1867f0d062c5c32e85eb0c5a177c0d980c921ca03cc0b14de38b9236f4004800d1646222c588846d14fa28e441a885b1442287c5138933116e43ec7f08b17067620d420b846d12920fb40a4814507d60e546f18e6f06c60be40fa82cf1fd13f8641a85c90c120e547de4dbd801a00246de8887170e17cc5bb4fc7842638226dec835067617246de8fc7155a29a45ca8683205e2d9423684170752216c5108a1f144e24cc4a488b71cde0d8c7f083eb07da43ec2558217028a052418e8fe8a05f003444a8008a03f1a0c87650198dbe260a7f4c0e111b2246c44e900505553f9e07f838a9fcb11b442d4dbd801a172419d80090c1211f47e38fe5144243e44998ddd16ca411c58483cf072e0e2c07f882500a21dbc09c8dbd17553f965748aad0b9220d419d885b198a19fc34485eb01fe0e5c1c58fcb20e62f944a4895d208222545b24fc7801a221c0044f4d8c022d52786c59f0ac1161687886288ad32e140fec1fd173d00360068b210b0a0e5c2b44d4d91ba0382378d049176115a65cf8423106a0cec2b4847d170a35343228db9141e251c63483ed07d621647e3885a8ad32e7c59088351e9a40bc5c9400d8b0a20d47868a9914aa2b5458c83b10ad218240068b7d1fd24234240847f20fd15a641a85690de100362e483b1106a1824466848100193f1e17e90189e1b3f9c7ae85f51e1a16147f28a1f193a36e431d8fc69fcb3d742fa8fe51e19403e64f8db89fcb161487586831f8f40247a6c83508fa41542e4883508fa41aa2c2c0091e9a28844998ccd0b0a2e8458c8b9f0762206c3a5875b0eaa2e645cd86f3111e403a5e7c725143a1e622c2cf4d179e16146fdd01f170916165108ccd1bf60ec42fa8584979f20d419d8bcf1e9a20d47f28b21177a43fc7e38bb0a1ff2c845108933106a00244478b63082e0ea46608e6f1752084c82450db8c7a436a87ecbb70dc22ea262bcc570e6936f60688dbca1f711b4870c4171e493f967d98fe51eb92386470892c9fcb3d345108ccd144e22dc49980090762206c2ff875521c211f44478fe516bd43863ad874b12662dbc37987210426360487050f9906a0ea47de4f4d86763d3458c8b9f076243b433f847d0bd6) (ReplayFast.packedGroup 6 0x20d423e8341146228ac00b80150026295c8f389e71fd6108c8e38db91ada285450789331bba31a44a38efd198a0fb41f582fd17a623ac8f68a6723de0e6444a906ea3df0d8c1c5816d2199479e0358033002e0054009803523c60dec4fa83c10c062772750d1ef1d42479a25ac37b096a0df22a3c4dd0a8d479e44191e710d547ce4a1838ca3df479c8f751f18bfa293a8f7c88310d147b600b80150026470a8f5c8ab12aa10da6aacd5514bd478e0358033006a478a8f4cdc306f9479e54986af0922220c43651d5802e005400985bd23a947962fc85ff21fe295a8f1c3c306f5478621d840a9ef711ac7bd51df906a120477d51dd912221228e0d1c10959476e25881750955476643b8868a3af0fec16151d58d4a26a28e9c48517a5474634a886ca39f088c2148360a39b120c77f8858a39728c400b8015004e004c3d887c510b2215c4ea848322e61d3467851c9857e1e528e3c017002a004c31a8645238b39c401251c38bea469a8e0c1c101fe00cc018811b026a28da8dfc473071138e641a8e38a37b17e4525406b802e0054009806b234d46ee4148d78a37317d452b519f806200d48cf51b7837a06dc20751b5806600c40ec91b3837204ca8d8c5fd13b901ae00b8015002601ac8d7c9f5235b17e44f651a79d2e0092549c7d50fa6026a035c06b147e0d2c8d38a93235a01a40338887112a11828d6d1a7104546ae3a091a98e8a1f4413051a780d628fc00b8015002646961e489dd233b3a5c52791918bf6292a035c06b1495349e03380330062465a51dc10d03d101ae74b8a4f0026005400b806b13f2349c4448a3aa2931b8c372889c9a5b08848a44d27903e3a5c5278013002a005c03589f9066e34b4693919c94d70f44411406b802e005400989ed1d2e293c0358893147717cc52b406b9d2e293c00b8015002601ac21689fb0bf641ba035ce97149e01ac52d8a6b14760cdc8c8406b9d2e01aa8d1c0970a593a8635786ad091e026a535c393002e00540098823072a22544fd4a3b9a56292c5358935138e3a8451d88251d2e293c00b801500260f442fd89dc9d4320547508a5b1d2e293c52584ff002e005400982690442316c3ce8a5f13de1f143ca8743061a09828d0c7a90dc61b945f54a6b902a3a8452d8e97149e0cdc00b80150026468406d8a37104a0f3c1e88a47137a10b453551a1902a3a8452d83370062005c00a8013006a0d8c1b2842d044227ec51d83cd233f0ccc14e519d8ede464452d519b912e33728ccc3c9146d465e09e8139035a07a28cac48d10fe21b28c9c1b50c65464600b801500261da43ba89d5137a420c52544fb8a0213ec5f5406b902a005c03580351fb1463e4b58a0ea31b1684318518b836207a28c4c0f506f1116622b845900e534de42488470e42063c69b4fdb88923f6a8c3c38b230b250c4095183881a0b94209518185f207d4154517f901e0d828bec1b103c945ee2b5804c90c3218441d8b46a2f320bc8bbc861168d3f5656b801b003227da272c98f1322186430e84e50f021a2c2b68fd4a0731bec81c51758dca0cf44c851738082228c8b35171878234228b7c87f1f1145b64428f10a2d706cc08851698dfa1bfc4f751678b1e069c5e9516587160bfc1c6516381a60cfc1b15161885a0eac49989c506d20d8406c80d3101e0cf438a87a70f5213e45f54cb58bbe17840c78cb4a2bf1d6c40d515d80360074022515b83c604f28acc68b19fd455e2fd8b7492730ec449c51558f8a1d0a864cc9d19b643226a3c5b71a8d454e2f585ed0b4a34028a8c7551035453e3028b68a29b1bd43f2514b85ce1c828a4c36518de316a71ac50d1c69451e3458856a28b16e436d5143899a1b6a8a0c33109a944fe2de8618a27b030c07c5139a2722c2289dc9ff103534364468d0ca27318145bb513786622002687c88d1a1d44d644690f0a26744c41f54c1d983a0d8a898c1f1059e0aaa897c1f3044d44b644b8f88a25320d44a58a21225144ae3748982a2530fac3bf8858a24f174c1b15125929e2862891c149028a0382890cccd1035447e0f186d49aef0eac6bb511d8bbe1784332911b89d2144288cc6530bbd445e1728794a22b19942885113912e3152888c69d0d32415a887c9c712d144365b7910b8bf22dfa884c22104ed441e2fc8b7aa20b2dcc2fc8b82a20741c41108ad8a20317e45b750eb941a1bd487550c78c0a2c121b5c36b218d43fe0198037149e199c2f2436b815202b41b586daa1f3199c2ef50f18cae211a875c035006e1c92863c0a9015a1b6285dc27b04ee0bcc19150878676108484350158bf22d5a7dec60516a92fde1d883a916c509b653a8b8c80130f740048fbd167a2c3459888352176405444a8b2908da09b433f8683165e431c6598c9d17ed431e31a8645165a177c2f585db0bd2030c87a810d01e604a40b190e70c56167c6804bf7873a40a2136c895165211b420e883516622c3442d8a21143e289c4e28dd5193a22dc65986350c8a18ec5968b2f1656430c57985db0bbe13dc07480f317ee43ac86390e7166a20943b7826d166543ae55f8a3f0e961d743ab8b33166a1bcc390850b0a1a279c118807297ef2bcc31a85df01e603a42ed846d157e28fc59887b1218e439c59a87b3166e2f2c4f387030f2a1e4c15b8bf6a1cf1da441250c787261aee35d84aca1870ed4867426d8dbe)) (q (ReplayFast.packedGroup 6 0x1a45198e3114ce21cc711886d184217a2718ce97149e1b0c8dc4d9b920e089a6cbc58f0e690e1e3618a57002e005400984551b2d01a606086c300ce07a41ab8069002e005400989f908ca3e6406086c314ae467451b80330062005c00a80131a4e04d407f83871b2f470c4fa43878182291c21686c314ae467451b8017002a004c74b83d1149e26f432283871af220ac69289ee870f0ce41ca8a15143224cc6ee88b706c2366c1c346c380d2019c1ab80c10d8611946cb8a6f0d36467451b8e751c623e660608a4700d601a400b80150026119c23489b3081647944384e75806600c40ec810d026938c60098017002a365c537869b0d8627e48ce8a37146638c441689a919b217a4086888110d230847884e318672030452383950026005400b86c313f210b46cb8a6f191e03fc1c58e75127a18d466d8e71224e293a6cbc0c1148e004c00a80170d8627e4549c42d233a28dc19c8395146228ac019803108e620a4549838b01fe04d40e084ad12c225744998c6906c621646628d4501623e12549c829085a28c45158027127a377464e8cdb12c228848dd836123ce12b442d8859198a0b742b9817705ee066c46046c3a33a28dc0098017002a0ce40608a47072a00cc0188a9314de11cc6cb867f0d2226a441986c30d92348471881349f1b204c1288f8c8d872a4c5378013002e00546cb8691135220cc33f80c1148e11cc8ce8a3706720e5401980311a4228845138ddd116e0e2c07f813503821b0c7cc84ac9b2f22340608a47152629bc239919d146e43fc0098017002a0ce41ca85eb01fe0e2c4a08c170bd214648fa89d5235e01ac00b80150026208c1e8881f102e26f43a586dd1b2d47d60358a4b0bf2299c40f873f102d46f615f879aa36b0c5c24f4a93a33a28dc34d887710d221b418b8a93236a04ac08691bd0db146d65198033006204d42f781d918412a4e8ce8a37236a2a4a750c0c1148e01ac0338017002a004c233846910da21ac4d9869f0d421a5475051f1857e124c20951ef885a11cc19c83951442289c8f6c9331bba22dc1b0838904d6479e21684aaa133087484c4fef88563fba6c2c39508d236128f2c31101361f7416251e390b633144da51d39d2e47c28e5c0ff191d46f62ce809a9d433d6c04d8311082535560e086d494871dd41e940c1802a004c00b91a70182299c00b8013002a27b42f985fb14ae290c51b41198b3e17c2060c11900d600cc01a80c1147e10ec1be435f84c21d22060cea114de046400b801500260d7c4de80c11aaa296a7acc7b91195355601b80351aaa297c37987249aab0e6c272881b140a305c01b8017002a004c01a82511b3e22f2272c037006a1d2c3aa8d548183005c00a8013018227e42208013002a005c8cf89f8818308843ad839b06720f742518a31004e20a440d89ff140a27f450489c319b622cc6348be50f520d941b084350f4e228c6be88c3124e23a44b78d4509ca036c069814b0182203438a84df009a3d6477083229a8b12141c581a510b513961cd822106721d6c40d89ff19b60d8421a836507ba23a46a284e5236302cc0a544e590520e6c40d89ff0f52009c19c8cdb06c210d451887a7118623744fe8c69140a305c00b801500261e744f791cb082a0d945f2806b006e00cc8d88a570bea009407080b701622644272838b0dba26a42338793081a18942ee51b1a37a28c401b8033002e00540138013004a038405b84e51352194c2f14d458736088419c875b103627fc66d884106c10d7e6a2835f2362471e8e38a5681830ce45158027132245d4371889d0202034c06051b186be005c00a80132362277431a8e7123e147162428103071546c61e591f486bf351408c83dd1d4229bc00b801500260ccc8f68a5711320d7c4f64f378bfe27b245ed04b13dd0d7e1af8f3714b50d7e414826907360ce45188017002a009c0098759103627fc50289fd1386327466d8979182e31a45f288430f5210d43d3879d1afa230c45189ef117a472c40087fd0b5a1dac4ea86df13220d7c1b2821b0e2646c429c8605005146c65188a2b004e147c28e889d01760e2c8b291d286bf1b7c48d8be5067228ac01380b706be1c5427c889d04a623241c482fb05593cde01b80350ee21c9a6a2c119002e005400989f91a8a3cdc4ee519f911e212279bc013002a005c4fc84411e6e180c52b51918d0620cc42d861908ce04fc2064f378026005400b89f911223cda837c4391156255279bc84b0cce47c26a2c3cb023211040188015006a0ccc8cf8d4505261dac24482669a8b223c6a2411982323cdc00b8015002627d44fc8017002a004c8f289ec9e6f004c00a8017023227e479b8a5720de17dc8d3506f8026005400b811913f2222c8374f37a1fe00540098017148646444ee4a43879e47d208cca431d42479c08c8a3f1e6e478c5334f379d42046451f806b0066005c00a8013006a0dec74b83c12362293a529c83508fa0d046348be514a63cda08cca6f106a11f41a08a311456009c21191ef02320d8c497893318d22f944a38a151e523cdc662838b1dfe0fb42128db9034a232c2b981711af90466211883508fa0d045188a2b238a36e46b68a15141e37746348947071633141f680b1023206747c251c5802e005400986350ba647128fac0330062456a8f7c03300620e4c1cc915b146d479e7508a6f1486) (ReplayFast.packedGroup 6 0xbdc5e9512780be27843d551118e1a45fa87fd18d0c593f6e19c83950711004e0098fda88b3004c22c50758026444282bc01322b935c60098d709a6f004c69b4cb5802632d27efc01320ad33ce0098cf29faf004c7eb409180260242047c013011d011600980448127004c04940478026011a024c01300912a3e0098a8e9ecf004c7b34eab80263aaa754c0131d5135ce0098d729aa7004c6a94c77802631da787c0131e1d301e0098c069803004c6004073802601ca7ccc18f030a103a7adc5770abd3d0e17291d69e5f060c0b14ead80263d0a750c013008a01242f84e9785c60b0a73ac18709a939c60c481e69ab70e6c19c8beb9d5a206a5e8c37906fa0f1c11f4a6f8df61d22506c0131419299e12790610e6d087e10f821917d5297e10d833d06c9296e3ba8c4a94af2f446224a4f8df61f6c8e44a4b90ea21aa523c889103d28fe214822306d128de35385ea946314b42f84a2b8d1a216a4d4c43501b20da245ec7b31cd916ce27c86e30e2913962db87fa85e7161c2d940c188ee230204dc6290b521e4a035c7dd0d5221c2033c1990336216a01bc8710fce21b201acc9d12bd00ce3bf83ea804f0bfc013403183ee07bc1b0402785e612aa00bc3450b82264200ac0b117d5004e0098015002e00c451f8037068226cc45e89f9101628dc0608a4700d600cc01a809b14de11cc0138a5706f60df48e384151086285450c8ccd116e13942568a67039e4662013c031147e01ac019803506fa10541bd80c1148e026c53784730026005400b8037068226cc45e89f906860d14407880b146e28c4515802700ce210c50a8a0f143237546668c69116e1394662885910b612b42558a6705ee066c1e3889319c2338c52f8bd3137a27544508d5b0e7214745254067806228fc0358033006a0df420a837b0026005400b8037068226cc45e89f90c6a39c4527863f1352296c53383c911261a4400b8013002a0d044d980c100ce1b540f28d2782be18b252dc013002a005c0188a3f006e0d044d988bd13f218d47388a4f0c9619340608a47013629bc239880b146e28c4515802709ca27f45048c69116e2164662885b095a12ac17b819b05b2230204dc013002a005c0188a3f006e0d044d988bd13f228dc0608067013618d47388a4f0c8a18fc52b89a90d2a349c20a8e7513ea139450488b714b622047504e7590fa34c443686d5092a079252dc69514b5349e0188a3f00d600cc01a837c94b728dc0608a47095a070444086d4917b01ac01980350a03111c1be409b802e005400991a7006e202c0188a3f00d600cc01a809b23d2295c51b8031147e0304523806b006600d450a8a191bba333445b84e514ce349c1be8a5f082a47041c7409b8026005c00a8a37006228fc0358033006a026c50a8ccd09ca299c797837a813700dc4058031147e01ac019803523d100de0188a3f0182291c03580370066005c00a8013006a1404233846908e626cc5378e7506fa105422389f9238e3a5c421809b105622f452d4e979cea00c451f8013002e00540358033006a3a5c5278a5706f628dc50a8ccd09ca299c797c3c913bb17dc4ee409b882a01ac00b80150026210c3ce882d13de26a43e388710d561aa404d91f1057e189c3cb4e758182291c280847314de220428080c1148e11cc53784671e21355e41589f09a4f0304523847314de21f475045018a0228de0188a3f00d60e4c7974501806228fc0608a4700d600cc00b8015002600d451b893d128237744a189c31332305c4b08a0909ca299c1bd837d078e0f2420a89bd13ba12b4255831d063e07140e781c914ae297c4498d5719c227546718a5b0dbe469c5188a2b004e1ce439b859117a6228c2808c5b043215cc83a81230bad28de00b80150026349c4b08ccd1cea27d4272c031147e01ac0198017002a004c01a837b23a628dc1e289bd10361d6c2728a5a9ceb00c451f806b0066005c00a8013006a46941bd4e318c7e20b44214e23910e3382693c38b006228fc0608a4700d600cc01a837d082a470252fc031147e01ac0198017002a004c01a837b078e26f41288c4d14bd332e2148fde952710a41b086c385aa12aa034c6451b7100c6060919d146e1b0c034810d00ce00cc0188a63826a462c2f54387916e332a034c017002a004c8d380c1148e01a453784730d86019c0f4919d146e0ce41ca806b006600c400b801500260e1c403883113de298c40b8d191a4e04d437d8a5b07a203fc4ea89bd07161d44110893d138630f44f64a638d86295c00b80150026298a519c76b0e850e1e0098015002e0e1c4fc80c1148e01a453784730d86295c03381e9233a28dc19c8395006600c409a80ff071624f46ee8a2110b6216433f8a6313860304361919d146e349c537833900d6005c00a801307a2205c2f489bd0dba14644c88a3313de346437d8a5b13aa08843a885d1188528ce3d98a5f110e47d21c3c0c1148e01a45498a6e80d301ac8ce8a3701821b0c03381e900d2205c01b8033006204d42f080ff0bce293c0098017002a01a435289a90d86295c31b91d50dba1ab404d80671eb60304523806b070e28cc4d9849323e2104c3828311061a1d1c3b48a638bea27d2519c339072a11a441d9186870f004c00b801500d21a944d483390182291c51986f5142a298c41b8d79070e27e2519c6dd0dea298c41b898280d3))) (q (q (ReplayFast.packedGroup 6 0x3fc2048e190715018e0308ae706d62b5c3018ab700c617d440d8e17159d018e571806115ce0274563870700c61d2c3ad8abb07962afc6d44ae380c22b9c04e8ac715c62b3c1b58ad70152029c3018dd895c701846e549a58f4e2302032c38d19ae09da030c9a5159e0274563870715c6218c03080650bbe176c7c48cdd0a2232f601080f895c7027444a8ac695bf3e2408849a595c62b7c4d28ae31c462b7a571c09d158e2b8c575888b20d12b8e571809d158e0dac56b808b011202343228895197a0e4c1e183cd079e401c55d8ab70672088490187511bca31045394cbd905202ac05484d709b2119c20a8c159c262162571c09d158e02b405587b1112a2002561c2d905be12ca55fcd3b048529ce36f8736934b2bac3b48e3e90070edc8af409d934a2aec1ce8803145e2b7c04e8ae722be27f46348d82945f0e7423986df0ea2094439b89d3182e250c5118e43237d027604e80ad015637c2401c09d134a2aec1ce8803144233348af8ae7110e3992401ca2f15be02743d8880315ce269455d875b013a218c0458089011a29cc80382211b5e356a539ca73106a33ec5614a738112022c046836b15ae350c7c78d210cfe399a517c089011602341b58ad71a863e3c04e87b1134a2aec1ce847310a6128c24f8deb0f6609445718e65110e1e4c3ca8ae70aba48a491e89fd17ca3f6c7b88abf197a2b0a04ec9a515760e74239836b15ae128c42980ad0156022c044808d15d620a43ce8ae3182a1ffc400874b1136218c3b4881d15be2b2c36f82511b8e1ef43df809d1442350c6908f8f0cfe18a491c85e8813b11cc53980a9014e02745178ddd1baa46fc1c7873906860d1407f851d0276229455b8103119d371e3b48dc715bd30563d887c510b22b7c51086df0ea2482a4d2c0ad015630543d889a515ce1dd43ff4d3b8156029c14e81ff053526961b58ad7182a1ec41d0922913fa31a45f289ff19b611cc539809d145e218c69d8adf0f7a1efc3d98ae3134a2bac41487a71dfa348446586b9085e10c46be49a58112022c046836b15ae350c7c7847310a6128c24f8deb0f261e542ae923d0c5a19fc690880b106a0e2c56180ff058232f44d2900706a6033c76e840ca47b0224030923d003e0b040b1523d8116018c4d281610585350e3418d42a47313bc2964d3b815a02ac69d4c15982a2b9c1d08d8314423334914c81b0eb22b2a6c1c3a108e6022c42980890946127c6f5808d10b23ca442e8e6d1c72201c4198aeb0cfe2b8c5618f8f10c618a4316855d02c248a44d282c11d921e5420590070f8a105456f874d1036356c5028213182e360c1084c1588e6218c60a885910522bac72cc887108d30563ba8473144230546388abe982b377449988630156029c1ca83391fb639641238acf052e30542ef52258eea31c2907c5f3159d39666ee89330156029c1ca83391fb6091c14b829b04260f446f28ab69bef2b9c6fb836b86d62b2a706c17709591026068836301ea2afa1b5d24306d638349128aeb1052483c72c840924722b3c05680a90116022404683a10da619fc42b8a211266181455b85df01a203d48039235885a487e19c8362a41f0dac706920f15c61ec472c8409015a02ac05486d30cfe48d41d08aef243e48f440d521fa44a2bac415921ca41f1ec490f8deb0f26423c2049239241d487e91c8acf0f621024046921f1426176a921d23515dd396672c836a881348e45678653081148e691c8ac706d6225c6e55241886248fe32688429b97372c5735239a46a2bbc2399238a47b1d2c3ff523981524894575923515de218c05686d30cfe20a442d8a1f131e327491c523ba3de348291cc0a910c602b4369867f246a2bbc9128aeb094620a40458089011a1a4424f8f8f0c7e38c46bc8cb3227e105455f8ac3027e387291bc3a1071d48d605680a910c61a6c3694e479c8e185a919c765104148c6119837ca45f1efc7944e679bd618b440b834b1ccd48b61098276a45720a442b5229819a399c1a889a4a44f03ec1be5225911a0daa911c55d0c51330e41a846d198548866358e6ca43f02b405486910da548764fe8c691a41486e278852ca4330b64255484b90ee212a90bc4671e4907160e284ac9bd7218c6f5521582c210426f5cacb1bd62b9c03285f90c0a2b3c55b85db0bbe03a427692050df22692907c5db159d37b64c485b09bd7218c6f58acf0bb637b405680ab0116023443d921515b61bcc37a8717241d485603288631bd62b3c2ed84ed0e0e1442909c035095937ae6f688931bd548462768514a41f1f943ff520d82c218c2905cdd51bb537b640f876f06d62b5c4318065240a176c6f64dc79b8e48266eb8858a40f211c5754c2b815a02ac3ce8c2aa40b13b428852038156029c123825115760f343ba829aa4033b5413050d3867a434a8ffc0f50bbd47f638a880f06c93b262238ec8a11f2f2c84751fb96a639dc5a650e3804203ea516c469068228b487183eaa3f30d2c1bb91f78886111403951f589261f7c43851e98eda31c28f2c98d1449475e37c8724a3ab1a9c0ae862c95a7170c56951d3869646228e3c7cf0d3216aa8e1c8471d5247062248848a3732714499917f0e2946be3b591a784ba1d0a8d2c49110d946763f19199891e21aa8c6c33310091ae635c86b510851ae650c88b70d71461e1a6834f1d59457642c8cc500ce) (ReplayFast.packedGroup 6 0xce442c8a21143e289c4998ddd193a22dc1c4838b1af22a4c1b1803102f615cc00a4c3b878630ea72dc7b31cb6367a96dc88b1ae14b6664e8cb2a5af327463152d584560dda969ca750dbe32b2968c7d300350af615e801aa59f213c25d8846a59b1b4c3f986d4a59710fc21e8072a593213c963c44b089201ca962c87517f64b0e42492c188923aaa6d1c3771b460df295fc88d2385486642c8cc51ae91b0e16f921885b70b6c36152bd873a0d0c12491bea577059403981b508924ae615a840aa56f1f243e58018a56b4ad4380870313794ad63c9879906221f248604c638c122a7c63152b381d2177a958d2b116361d545d252b18e9a1d6c58e51f997561d6c591406180c247e28e1c0612385004e030801288b3018422c507580c241d26b8c0611ae143ae03090ea9a6f018469b4cb580c232d2679c06119e53f5e0308fd68037018400d401980c2006200ec06100393da60308f689d5701847554ea980c23aa26b9c0611ae5354e0308d52941b01845064c7780c231da787c0611e1d301e0308c06985f0184617404f80c2013a610c061184101ce0308072a55f0b7c8f552ad8b7e17045eb52ab84460b7c1b040ab80c202ac00c801d003601243a352a980c2197c32d8072a54f03d4952c1890bbd4a8e4618141119d49fe030927ea543220478848fd80c2007447e4e8780c21aa43558e86a53f30fc5f29279253b203c1c6529b84a22e6a8fbc06123ed4a66175818f08c12ace07883c115654a5e46d88f4a52b205461286f713794306030801d21814a4e2d18f098c6631943148ceb830a4192533c5eb12a3030c08844a5837a3c2216bcceb18b5068e1cb82510ea21b7c11087151382272461f8be5123231ec539873907120e34533827506c20d942c881a305ae12940bc88cb12a14a4640a87451ac60c54130528f80c219943348072a51b375c539528b8cb618c2944d287178220b45cb5287905220cc5ca52858f321e4c18882c2a507018400d8019003a26ca93ec79324fa1e5a940c8db11c549fe0278292a4fb1c0c18782c2a4f701843308459109149e612887570e7149de40a81bb21e549d62cf84ef0abd49ce0118559058949c6030855500e619640a9862ca4df1db43a1526d86a60d444f3526b8fc621c2832c1b320c9471e29585b7238d49a6093818703c9499e3b18742a4cb0ae43ca52638e9a2cd2930c3090ffd497e3028b2aa4bb1ecc59b525b91323ad2485c90b120549660f186d8a4af246c6be51b18c3a185c0d091b0a4ab1f4c4345253848e29ca928c6990d3a401a927c061226e3aa2926c0610ffa1fec19885b91d5231dc428524b821e023a924c1b9019d491e3fd92458b2e422a921ca1f0a4548f623e834107210426084808ea473076c36a522980122c9a907c2e10669482e3638800817b02f40a552079322287c42f520385d6102a8f9cd291c9546be3d98a2ea2f731a44b2885b10ae185c181858d1ae945ae4148d20a2d31e7459951678f3a2cda8acc341164d43a62bc85609b330e546cc50db9692088458750bf8372125a834c06d0cf9419606481629e9f01844368f4f10d1415e5948af3164e40ee1cf8469206d404e030801920ad40167788b7d0c7e2e2a800c2bb08153fae08685ea9fd3062c2324fe5861e1e527efc6ad0fba21a27d6c7df10d53e3e030801b003a00644fc4f4f837230827a3c315015701840554f438bee2c0a006c357001919de030818100e519ce339806f0ced3b7641a903a998320d4660421f805a087a212c82f08493ac64178fea801b214c0064e97807e4002733c0a121d1399652e90129c9720d47f24ccb8752332a724c82f217d390e41d90da9c7720dc8024e278b523d1a6d2c6e71b4938463e891ae9c1f20cc8ac4dff8082459a6fbc6ff1e9d37be41a8eb09bd71c0c7084a6f8fae29ba69ac4dd22f507ee16981fa984f1bdc7d64aef861a4192575c59f24712b9e1068f4295b7080474b4ad7819245aa565c6fb22d12b1e030801b003200744ea4abb80c2006c00c801d13f521360308019003a006c547436b80c2309a055c01b1fbd01860308aca811b1104426408b86820e32044c47d1ee101866fb8ae71bd6018456d876f0e42084c71d8aeb1c1e2b1c0458089011a02ac510893306d6401c55bc42d01590dae1b58ad7241e37dc5738e2715762ada056c3951bfd02ae71d8aeb1bee2b9c6f7887b15de20a405580ad00c22b6c3b787ff0f62383c69a8ac69c77018456d836b15ae38ec7254e3f86a2205a6c9c1c71b25383e707806115b602b4055876f112a20126f7c0611bdd388e43f8cdc9c330d841b4833f01c1385e06983649c1f37dc5734e05803e03e248bc04b122e37926fbc36b1c9137c606d839906c537663b98d829b9711cc61b8d209b8f1a1c67f4daf81ea36a61e2837a9b430efc1bb4d8387a2209269dc4731fb50826104826099af47cc4e94abb86d6383a431c8951f81018643180611576481a030cdf700c221ec5774c2b840208fa571c0f506f92b3e00f80fc957f11a46d04abb80c230ac5774409895a12cc17a832081531f1c44180a7891a21aa031c339071901860308ae706d62b5c0318e04813b1efc79482ff14e5018e03189fd17ca27fc66d808d01160224571900700c22b9c04e8ac706d62b5c2fa8863159e385c19c80a707963fa455d40a7815602a4053813b027a)) (q (ReplayFast.packedGroup 6 0x1c5c3a48e4d264950b62bb84eb0a1d50ae971837ca853033424c54279ef2206aa12cb4f16720cec1f6542385da01ca066c6a50199508604b8e812761507e19d841707d9507627485e8a83700245a9541996c222f45af54138132125a066cc310e2e18ac40b862d0c520334a0853f18d464fc2618cc310c564d5c0b084032825505e3d9885ea82b226c40053f1803a4fc2a09c81709da3ab2a08ce8109d6024aa07d3e5119904be09785dea1b7436c593540da7fa18ba92ed25d1669502e1cd8b3ca8132dbca03c5ff173150162ef93e526ad4f4e9e98e4aa6174c2c5d7540397721ecc5d95401878a0de29ffc57b0b7530c66189357036a4ff69f285dea7f7090417653f98c624fde0b08eac986330c422f93b127ee1a8c00e8512a7ef117c3144c319862117c315863102c2100c9f98090a7eb2f0c1ca8b62a7e713b440b53cfa7764e2442d8a21199a206c9ca4c31a79e117c9d893f3186214529f9c45f0c614fc67b18f8e952f1e744df4515803a006454b8514a7df1a8c00e53ed8d464fae00e80191d594fa6797884ea7cf4f9c41a883116994f9e5a9883917754f3e22f93cf0c614f9606293a89a0f341c4a78812a7c33d145a8883917714f3e04a93cea7bb2e1c2fa8ba0a79f144c28b8021152d4ede184831725c612ec9d7c57b10014e9e037807108c118ae31593d900364e9c9e793af276d4f3e37c871d279d4ede9d3862b27b2006c249935707f2213c74086290cfe0d441ee8309062e119c27b93b726fa4f743a5877527c14f8e5ae842d16654f869dd93831e76216c9e38a21138a4e7a9eec02327ba4f7a117c22f05d94f7e400857b0a214f7640e8d5ca76f4e9c9ab83f9109e18ac740862927b2006c249848906120c5c01185110af64eda9edc35126f94e9e31593d9274e006a9e1d3bf10b631ac9e153d9837a4f5e0da862ca7ab078403953d39f9a430a9e8cb771f622e829e4c79d175d4e469c88bb6a74f4e9c9d7c7031fc94e9e04a93af003e4e9c9ab53af8c56008c9d793c90df21c749e7801b02be06f43178e810aaa143a9e7c35106264f3615d8210a797124c24a801aa793008c28953c796362e945d393c5917a375c73b53bba6fe4eea9e1c0091fee2d3a9e0cf2b106a2d427f2c3171fc94efe5928bbf167a0ec45928bb517d22efa9dec9491a0d4eee9cd8bc0a7732264400535fa6be2e229dbc801276b1a4444d53b39382271c6348a0510b6206c5df53af8046143c0378577275e4ec60de81b50c5d4ebe00f81630c614eb65a493ab8f3a2d329d4c18102c543fe0048b50984b2254411462b8c56309404b801f21fe4e9e0b181810bbd4e9619d8d068c5718ac2cf85a10bd14e8e09c813b030e03f29d0c6e70e6d4e5e5c186e717014a6e94d8b188c57309435180970046007c315816300de143a9bdd37b16fd30961a88c25272d4e7e742939d8e2a1e7459b8221163d4e5e3519396a73720a44188bb8a733130425e8800a3130f048c453978c5215340118510a72b2edc9c9cba927231e745de50aba1562eda9c7cba70f662e929c6cbbf27174d845c453899e762f029c3c2511cb54e162cf85e8a7072eac5568ae917662c8c59d81a38672068a9c0c8311cb53a167428ba70dce2e929bfc82910562eea9bec6ff102d4dee3228b98a6f31be471f5377875a4dd619c8be8a6e72d5c2fe8af6a6e315ec287536f80e615543c9536d976618fc5c7536b80de01c42315369827a3bac028536784420ea413b5365913249629b1c74d14e6319c40d53618bea2e8a9afc5f50d222e8a9aec47908f62f4a9adc6f30bda17ac2d2921aa6b31edc39b531780364c5a8a2c899228914061a58500a6af43fc7408630a6ab4bb41be53538f921f2c809535190021fec18282e10ee20cd2974c07325c64ba29a7c2b70f314d3668085e8a6971f5c4385349902e0d341a78048a68f20541bd5345821e17c2745c6f30ece3a2a9a1c2390ece1c829a0cbc501ea177c2bf8eab08b24cfe11a837ea67b17a42f5852b267704348095339821617c299bc6f30ece1d0a7cbc1451f2d4cd61898260a66721d496e53318216033a6d8c69b1b614cbe28586f70e3d4cb64968408a657073c2168408a653178455180f8a64f18d42ed4ed19da22dfa519c7cd14654c962948048a6474bfc98c8044a64317f42fc8af8a63f10b4256531d9e8e1d1298dc6ff0e921f3c3e8801aa63314a43a45317803200744f9531585b60c7c13d53138fb61f6480953118f9e1f44809530f86362002986c90711854c2e3ce8ba4a6131f34441886ea60f157494253058a5214ac00c8048a60702ac426873f0be14b5e20e903725ae257a980c0730a1a176a97fc6ff0dfa011297ecb6f16ee4bee3ce8b72a5f31e7458252f7a51e177a97ac23306f54bce11d8724a4e31a5c93852f18f960ca43ff490b83de0be4167890aa5df0f2c0f1813699cf339c35e52ed869e0d344f952eb8f2e1e4c10782c29eb31eec7ac52e981e20de2973c63f0c394b963fa82eca5c7113c2268072a1ab18b431481590aaa01ca135c42d004e12ac1b08a9304d6242e12b890b044d005641484730e5e1ba400a42d9885a20a44b08a151442479c2568d7905b245740bb90d499bf337c1b049d188922742425c66710954b861d383a115ed45f636d917d0da14b7e41c883716894b7642488470cde116200ac42d072a) (q (ReplayFast.packedGroup 6 0x51ec8d1862b019a4aa42ec84e909d6008c010828d0afe13dc3a59437287a4c443bb832f28fa4aa421e848908ce197432993951d0a4eeca3893f10c66101417682131ff2520c5108859271e497438a89c7140a5082a41c9c5199a1c5440d948187362ccaa3fc5ff174551f6066862b234613a4329865d286e50f4a395311819a18ac32e828d234613a43299437287a008c2bf876b28e612241309310a8e7226ca39849ea8f70ae43cc5479a5ca0bb474887eb0b560072a3bc493092a007435487d30b55468e066857f234651b63b88510a8cb1c5ca235437837a50daa23c817287f0d4c1a88eaca78b1c5c40b51a3819a511c32e865328ca4aa416585d9051a15fc31a84670e9650fc38e87632382468c21e833105da0ae49dd93bf28da2edc59093c5176151b67bb8ff713fe28144fe8c9d182e31a4726885910b63314421925d086a51d445e946d0d122e6aa3acbaf26ea2c7aa36c8bd0f461eec73253bf967a0ce49df51a3819a511c32e943f0ec6194ca32889b28e651b48d1849ea8e702649ff8e90a8e34aa421e834b2382462417184110c462b5c2f7546f86a2090286ec8150e064372a36c49f28d706e40de85eea8cf17a435193ed80364fb2a32d4650ee2519aa34c6a5287a30844345467851a0334a23849528ca0144329848d0cbe07a42ec857f0e3a47041ea813d1c515196066857f223650f635285e8a3830d2ca1e4c518372404a24ed1c1180d0fd620083f505d90a361468717093a3f946288eaf0941314624e828d0e2e0334628862110ce1e4aa31cb4f1b722ce2a30c3a517d1314624e828d0e2e3f9406688170a2a357c95485eb0372032c62880448a2b00842ae8514893b0a343b7849ca8bf180457d545b968e51662f98b40a89b2e8ca24d00d1711354e34986c10d7e3a4400e449da8b20a34a2481bd019a1c742bf8d530939131e2f98b9e893b51243489459098e0a34233849d0ee2513224ec0cd051a1274285857f28921a4433e818f031a06f4351801d062e4ffca2c871d06fe4e6424c44c7851a127427494490e2e131a9b4c65900e5131e0de86a306d6007418b8748893b5124066828d0e2e511c2ec9459093a1d940de86a3102e14b42f68d6909320f3c7c484c726d11276a2c945b019a511c329865d0bb20a34a24871d0afe1a8c9ff849ca8bb2ddc25ac5ff174112760de84670ee21274a2693c3096a0d3404884a0a8b71d8c14654598d4a51226a9cc07093212846a98c77098a0c3c17654578d46006aa24d41d2891514e5c194531711515692e8522a8a722f45c05451831a063c1be544f8a5a17a2a21c097288551369f08009169a2d2c5a78b0f16a62c9c5a087b307622164635cc6b1ff5512e18b8868a89303341468717288e50dc32f87630bd22bac40b8e5d0c65511e6af80cc897f12fc26086d8a4b3221492c54458b520072628c2b700361c0c62854418846107459450dd819e023a85acb5117662ef486e8b229ec72d246598b5c9c4f3774666881b169e2c8485a8bb0851b0a34066857f2236389c0de86210d4630c480985ec9c4f03342bf84bba23617a2146d4410d4606f4066857f223618ac14685ed20260c5c32993ff1ec64aa4a228498851b1d2c27b84671ec60334315865d288219fc329857f037a1a8c1b59311279e0e4c9ca8e8527fe127495485d90a221ddc00e8317061e44dc25d84c725ca084c11a828d027a389a988d11b0bda4c449028748893b127444d8e91862e3a42a22c895226d510e04c84a09ec70334315865d0ca6510435493ff0d52219c43281bd1d223e3c00e801b00323d8aa20c0cd287e00842758514a87f0334a1dc57f0a21145628a8632a86f025c0da8e810c6550a64458f889277116449d462b819a15fc28b4515830a06d40b140cd8c56033428a943b0e2e3f94a14850b27b250dc9598093287d50de31684031a3150a6a1b81bd0a2a0334a1d87171fca4acc315942d285216a400e943f93da1dbca18543da3ee0df2a1dc515286e50ec066862b27b24acc84a94290b520074756543b8a2a033418b9095285150e6414923aa86f1454066862b286b488c6048ea0a86701242f754298f2e101431845158a2a4f6406687171fca50a4250543180323f52a14d42927b21a949085429819a145438b8fe50c5650a40de93eca853033428a87170c56488c8474d179a2e0062847d42d2852143a28ac0cd0a2a4f64908908f0c564f649f653b3803a00649d8c04920263192908d3fd0c59423e0668317211e30c2713d2111442389c9e0885a9c4f2d4c5e0882f1c4d48464e28ccd0e2a206c1d38b009c4f2eb4a0593b30e29145622f93b1186214543148e270b524844038927c8a2b117c28a8630a85301c49424c31862e3dbc93e40cd9862033438b93570806205a7eac09313ea17fc3488fd4a823375c45e52cf9812504431452b380321684906426b806209aa066d429259e033274cd2b31d3150be5df940b10354f0e9718dbb869e36ea9dbc8bd16960cec2119128819b30c43b780cc9c9b2ee45d98e77164503360668c310c56119c72693b7278550861cd881aa78719fc9f0874b0ee21d8c34893c300120ce459353b78c5630c40668e4d019a508425080991d020c5ca148c310e3a4edca1793990d224ffaa17c37f27ca18c2726d421094202647408313062e18bc726934ca3f72d2c8fd8b0e9c9b) (ReplayFast.packedGroup 6 0x18d422f871d0e961dc46af85d90ca653045a78bb116422ef400494e516c6545e6598a1529f3377474f54e5a78650ac1a689f4a3e747cc65954c18ca65304a7294f8aa0b14646d254e5a30e50aaa60c63529ca0024a608b5113fe3274a0254e58c6a461c1be837b082a0e4c40d89ff193a42d4a6ccf2b1085531e310944195d617a2a06ccb31a5238e2a02cf2b108651045a98b2723762cfa635c0cd18d53a7e1288e9e9bef210ca208b271af22cfa635d43d1d82169c29648cda882536459343df88be1d8ca028c6b27ce117c6fb884f082a23345a78bb717622efc3d9940d173e37ec286935708b231dc09f8b3916c60cec1ef540f8be62e12a06d4d11d0250b404b940c919b5014635845f1bee213c3a588cd281e14349ab845918ee060c83287711ef2531a1efc46d07be38e2a63d41b27ce002440d8b4d169628143d98c171436369433f8ee2a81f1c5ca1686310b0a5392466cc6b1bee531c9ab88cd0c523a0404b940ea98f50b4a68508f8f62148a6fbd40508be1d2c635908f0ec61dc46fb940d1ffe531ca8a54879c9a375ca4354c7a81a5414a55c009298e3fda6fbc45f0ee21d8c63594050e9637dca559515969e2edc5908bb10f663f767ee8e76a95737dca1694d127c23c1433f86289e0b3c145a58b1d298611f41d294aa9e0b528c72d929b0bea3c12a51cb4d29462c7a6fbcbbf26be37daa39cb9b168e51cc5ad55138f6636946cf885700820bfc2c781a7136954465a0846d16a9543e9f887b32a1b2e042fa8b9aaa17216ca3887b321bd54262f695078bd61694296540d8d2250349c28e80aa0b47fc7145503874a3d72a80c523295e2162a4ac1e3292953f60648044a9d300245a354c798ce47ea7e8cfd116a552765a88b470c8a2d0a86fcb4b08da2d7a847cc6b012e3a042c24c6ba80a117c38e8717019a1d8c3b8908f0a1a026ca638c6b29d21e54a5094fd0c5a52749ff809b29d2437c3ca549d91325272a74c7cb256e006c5639283262e4304a5189f498d7531c22f8717211e50143b8871d18d5531e22f87170ec6026c29694e9036617b2a4ed4c7226e0b9419886c709a931ae04d8c6b0f2a5284a7e862d0bbe5274a7fc019286227b2a7ed4d519e60acca1b4c6b8f621f2c95b8abb00364a0c98b90c111fa27b471c83b718d553ee34b862d292e06ac3f387e90dad423e22f8717285a423c3c987990f92161415e54f980125232a7bc17f1cb953d603994f381e6177a04dc55b013553c61598325864a0bb2a51c341074a528aa77cb3d075a2d9aa76c2e908c553ae1cd8c1ca9d31a9c31654e78ab61a4c31454e58306538e72e8816a9c318b431886a91d01537e0cf814ca9bb013c1eb8292a9b70fc41f682fb055552a641794a8a80b5014355862d019a536c0d9934b012e14b463254db8d56025c7408628a97700640ab94bb00e553662168b3ea9af1f1c43754d398b228f2a02d4050f8e03347605405a80a534a099c3d5026539d60c58e74a9ab01b40ab809105853afe26884d507963afaa69c6a51bef50b43144a8fa61a0892426c84d1bee2a3a60ecc1d103553463488628a99f11a45ab54cd87b629eaa65c64517355276a64855529421e54159949ca9931e4c1888798a98f52742ef54c58a462d22a61d0ed169553065e1881aa97f0e6c1b154bd84520842a5dc7df05661e52a5cc15d011d52de11a8376a96b1a442f454b386f20a2c1be5211a4224d5c6ac85dea9630b941be54af88e62cfaa56c52308fa52ae7138a20a953108c1f854a78bda52960618eaca1bf177ca4d855b2942527415982e100324c5c5639283277226f44fa800923fe3d7c86f54a388fa2fa2a50c703293f0af43ca445fa876117a9a7c703269d117e22f946d0aee144ca4cd49b0bbd525e0a9815d292e01ca22fd49908bd307e60f8c5aa93b01cc16180ed0121526e3148d590c61526684a87770f8a373aa4bcf91011d456619c9158a92b0f0409d4e99a6be2efa466d357119a35660db93e488bf3a646ac845f212a1444289863100de3cf406288cc9d3351e43488e98a927375c42f54918fa20cac9dc4e99a8f24254288851300de15fc9458f3d1d324e52a47cb9f160e17dc5c2548d968217fc5a35489a79e5224a45c47d16a1522623e93aca90f2d445d98bb9290b1ecc291445f8c52484422f547d96922d3486d86e10e2951e684a85110afe18a2a3bcb5108da2d92a39c7b31c7151c65a6846d16c151be1108b3a9ab319746ac544586562002a1bc01902c5508675f84d4a16b2d445de8b2316ca0e9423490b4a42318a490880971d014fc65c185f517394c462348b5c8c573d8c421879d1d450fe65a88ba116ca2cec8708b0887eb415c59840cd87f21dbc066428d87860de2066c0cd0c564aa414683f9262213b49f8943709d2519c3ba8309102e468c1fa45ab8d2616aa988c3f9019a15fc6a951a3869651ba6a9c76f0a210fe68d1828d27e250dc988871d019a354c60384492842007427484eb0d460fe2a10c30f06120bb26a9d3110e3a0a348d193f1286e13a427580cd0afe508432c80731aa60fe6319840507f20bb43fb9478a8434c44066857f051a468c27584e927e250dc28594210cfa0564319947309124fbaa10c49328ee00742cd85b70c66061433e53f189da13ac3cc8fe51796101431981bd28894c468d184ed09d60a34066862b2552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c64e8ebf0a0e4f74882884320031e749bd4ebfa5964ad213fc74b1da64e243bb93bb02b219fc066827f00e615ec351801d065220043d88ebf200109fe33f832f25720074158827f05d94ae62cd85a910014ad69c4939527762f0c40d93cf143627f4a9c87b318d248ae6908b60a44f0ac418893af00e509fe3a5827f05160c6426887b120034e545e18a1a9da7056438e850900e61a8c00e82b1064e0bb41fe93c484bf161404d812fa9920072009c01304be004c72c812e83cf21ec74d412f825e0f7c769801303ce40f43188159241a1dbc6a9851300e2119444a8f890f1b03e42ef41e7825e004c1ef80cd109e079c967955d06a24ae20f3d03d241a16140f386a90f1a0d44800801a8f1b27bc4fc876f152d079e9dd903d0b0a19fc3c6835103cd3f568b38b328f1b1da43ba920d0e9627bc4f989d5270e26f2097c013025e097e31485771aa504be06683df0f1a097c00983df0ede4254289863107fe1e5c3e387e71b2a04ba735c4070f31302e3cc8407102d2b9e1a98eac84bf03341ef8ecb0026213c097824590f6302a097c0130ede0f7c84a920d137e1dd44de876913aa13dc76989e70442316c4e48919138231a44fc8093012251e433f85850e9627cc41488570f62097c1288397112a09d418d93de802703341ef8013025e1e3433f8ed30e960914573946d0aee483431889f513ce0ffc1cd87970f621f1c3f389f3108e286c41489f88f1b37ac3138c1e84b320543138e6a848b0964097867f002609141ef8ed3019a1d2c7658ae728da01bc03885670aee15ec9068585109e27d44f3809113aa27b44fc89bf01260e6c40d89ff140a27f464e8c1718d22f943d48fd5102a102c3c692270d4a27ca913c3390dbe268c4ad8039105224fc04e8d451a42232c4fd8d7d06663c0c9dc89f69fab54bc9b793170f6248aa765c3511d952b9e122877704b31dc438e8717025e004c1ef8ed3019a1d2c12c884f15ce0d441608ed504212b9e352867f15ce189c206840f06a60afc0478fd513d92b9e90685850f264ad44fa89e713e627e43d8943884b31c5c097801307be3b4c066874b04b22b9c2bb8627285a307c963867f244e4ace1a983fb13ea27cc4fc8f770f2a20a4a9e522795ce189c20982b900e6062c2ef4ae78c620ffc3cc42598e2e026c1ef87c70d5609643ca94a101222b9c68c4c1f86a254aa12cc6ab06a605848f892b2825f18a42bb946d025e3b4c00983df21aa0ae4316815f0c52156c12280cd09ee1d2c12c840b1a0a468c3f582ec84b33024616843d05d609643818f491ea2006a12cc9f513ce26fc4ea89bd284e088460f412f87be004c86a82b918120334097840b06a23a82097c01307be30b468c4013aaae55641ef80cd2ad240f43188585025e558c289884f00260ffc3f387f528ae096418c412f87be55a481e85852aae0d44066812f03cf102c15d9456825f489ca3680712ab2144cab293bb1da60f7cab4903d0c6205642c2867f048a555c74280cd09ee1d2c1ff846506664e249ca94d10d46006c12c83190f621f9c42b8a1b14420e4c26b81e72906084c0978292a44f5594aac8ed307be55a481e8585048a555c1a880cd0e96489c2058ed5143a083caaf5227a7124eec33f84f72ada489cab39390aadb40f431883ff27124eec2c283510cfe205c10586a300360cac18c87b1272a55ae42b8a21199a3fdaab4d55928f1559ea1389ff13863a14913939d28de1c52ab2d5572ab20f7c06694e102be558c84a8bdf00361f5415d825906520c62ab1d559048a1ddaa22c7d511065112a87d50f143555865c485fd1615557e35193ccaabb18a4316857702b201caaadc47316c155661ef87171c7e555e12283df1da61d2c967867f207a48344fa89e713aa27bc1cd86a513e61ecc4188a1a848b0f7c06682451df2293caab83510582006c0af8412aaaf091437d83df1d5a55561a98816a87320a4685c3b11435097e33f92b3200e4c5c7c790c128722aea122c76307be51e484a85850e963b4c3b5920d1a161444038824506a21a8c12f55538f3a51baaa8cbb7174e2cdc58f82211ab5342e27b89f513ce26fc4f789bd0dc208841d88715138e342aaa7c5a50b521d2212fc6ff279a097c00d554d856a0842aa5caed15622eb459281a31679552613f8318a8df51bc591554791321b42a9cc47316bd54b65b88d8b16a954ae16084129da70f7c066834b2a5a54ac2bf85d9255247dc76991c0aa5754e43b4952d23fe0f7ca9590950a2251e494586a30a5a2b5c2f653c796ba11cc9e35545869610ec8c4554388e655065ae953f8f3a2d82a9ec7b1143554ee28691c0aa7354b48ff8e2907be54ac84a94d0aa5b54b428955378c8a2e0a913cba916362d749c79226aa6b0274460553397022c545ab91af17054f369e6801aaa63305c73b5227876e286a8b8c34b087645c4913552f8f8e4dbaa96c3df2a571c5c6015529977a549e5c395258bf22ddaa8cca8515822d2458781a316950f7ea9283df2a31549628983df8ede0f7aa91cb41168e54863008af4aa3f376c586551d812e4f92a8dc1291045546684a85110afe5262a65cba5163a2d7c53a8b34a0bf417c65951d1a9962eca72ec37d06ee0f2407d4c6b8c62161472e445f90fa47421efc3df08be19746af445f88be1d8c6354f379e6e27daa60d187102d31ae63583df0afe) (ReplayFast.packedGroup 6 0x4ad2703c9e713aa27d44de84bb874a4dd21efd5290caa196403983df23ee0d2c11d881706fa1bdc37c94a50be22bac681804887bf1d2c00987710caa19640398635277617a428c8aeb07be28545108843272212ec23394888977543c9dd851907be28544218415272228843198161081620541a887250092098c9ff82e70a4a033418c87b10976381c5da44bb9b4a54e425d550f8c66058415a82b10092149406643df9baa3334a1383df177d542e175840ea9c31bdc37c8044a91312ec59e8d7916cd12eea878e6c87bf2ec46d28bb6819b00740af86328027004c2bf83df019a12eaa3ecb63085a2ce2a33c47d1fa150765a68b531696362c59f413380a204ca7eccbbf169e50345b143df8e3a1c5c1ef80cd002615fca0e8fd8a8cb0eb472a54398d9a13529ffc9cd182e32745029427285e2ce48dd8b62a73b094458a539197762cdc8dd8b60a56b226419892cb09aa13440f183d8a3730ae45f74325a3820d2c1718324a34711a45a8518ba5f62e62782c7c717953a66373873887bf004c066857f07be12ea6dfcb730bfe2e721efc50b28ca0f7a310c33125960bb2276c2e50f310d5660c8e9e84134b2c20740cd8412004c31186210afe18d406684f70e961dbc3ba87691aa6446c902851700a20084011865f0bb24aa432e865309da1a9ca338f6d102e532474c83551d0604448c58dbe9d334eec1ee82b10696468c9c1840f04fe3cec20a93c710861e74a1c8a15163e0e5c11091b889db21ec9ce42c796822c4c5b88e9f16a9082600982090cae4ad45414209802615fc95a85170d221a8c9ff84ed0d4a082491580130afe4ad433e818f031201b401186230cfe03343a587710ec651f416393911e0a3a62a3ec6a5277619fc20783050622200444d84cf072651f45db8bbf17624e1c590547da77619fc9af910514361ecc9d7cb710bf22e0295ad2b50026194c32e92a90bb2082428584ed09d219fc2bf8635287a4ebc3a59389272a52241c9947d0ed6540aa3ed3e10eee08d41bf92e327be287c64e94578c5612d497e53af8cfe1d2c9c4939529125204a2e839b22cd4ad606680130c464aa48c1834b0afe194c32e82090a1613b4274867f0e9650f491582b1081e4b2c95a889b275d13b610484ed00261884a64922a8413004c06683df0afe143c31192a904122b9c8c1420986a20ad42094013802613a410485e8a5f71e745ce522b8d461a9c00e52118d261a5c00e5077970e41dc5d04f3da5f62dba72ed537173939661a5843b07862b7e205830509a109fe965827f00e508261048e5915bd31ae19584d495bf004c27584ed04be2b7c9f0869104121dd43b4876f0cfe008c01084f70e9648ac908851700de01c49d38c6b1e7a08fca7093891cba4f7c0048a21138a51f29cec6a90d5621ac3ea801ca423004c27584ed04be2b7c908522b8ed21dd43b7874b112a526428b806f1e7a53849c48cdd290e00249d64adf84123964104876f002613ac2c2945709da097c3b487750cfe13dc9c48adf07ba300c3a593c727763a149c1939d138231a43ce922a95bf082400984eb0b0a13a4010889515be17b2a2bc6a903ce00729f9c3fd23460bb29f4cb6f16fe17ec5804f2f90ae1ecc91542098026507400984eb0042082479786310b0a4fa29d7c4ed09d21a8c35393ff275e0072779cbcd1de53cbe3528f2ea6234c445a44f2f819a004c10484eb09da097c31880211e7a3cbc03792110a2d3cbe2858023004213ac3188f3d00da0b1c0bf85851e5e19fc3a587630ee21a8c00e939129a24e34782d3e11e0a2d3c5de8b8516c62e7c32291f2a7bf542c42b53918ee21d8c19584d50fce098c18c4209802613ac318820909da4e4442753cf965a088458a5227903627f463488311436216c3d9953884131a941044325a3ee102a13fc2b10649082600984eb09da097c2c28631041209fc275863107fa4fca13fc27f0ed61d8c3fa815909da1d2c6019226a76b11cc5b1522789ee489c28393950d223fdc4ff89c3276a441437095530e294ed65b7952b16fd489e011824100e6489c176427f82b209fc9e793df08764ed29efc74b27124f7c965850728ad4f7e33f92b4a79f142496593b484ff03349e7827f272a0d2c205827f27be141c3bb93b5113224c45e6c5f5179954ae2f98b98a7bf489c03953cf84fe1fd43f380cd0e964f3c351801d27be01cc283938928af515c9da550fa4ba1ecc5d9842d16bd515e9dd867f1132515c9ca54838f3a4412a2bd50f073650e659993efa2ce2cea9efc2b12a920bb29e7c27f0eed489e15893ee9da70884590427f8e3a14243518073003a0ac49724209802613ac276825f0c6205642c284e9019a09fc3b58ed3069608248fb8443087615ec9d79226a59f0e841d28b10a44f007419a92b8841313b42058209060a489a104c02304120b12769c27f002613ac2c2863102b213b4769876b019a4b3c9c8c3fd102d4b3e011824109da13a496780730af64e449d7c7d110020c1c3a4539180460074130954ea59f13b41048327244e0bb2104c01d25720b8420582092a9d09fe00984eb0c621614276825f1da6056413f834b019a1ddc351801d0652489c20591f7272a141c75fd2fd220a17e45bf879d170d09fe348801309d618c42c284ed04be3b4c9dd867f0e961ddc9c4827f082a4e54351801d27fe0ca440087b110ae)) (q (ReplayFast.packedGroup 6 0x206c23d847908d227fc50289fd1aae22cc60b8be5274249e41c687b50a3a02ec9ae8087119e228449688e5054e232410a81070646414a35bc1190ee21d2c35b9486a01f181458446b78d6e04643b8874b201d4ede2b38072a01f5454807881b1ebe0e945898f5d0bf22c549dac65323fd4b461d28b0ea01f4f8450289fd199a305c63491fb25a24ed45d7834108fa44a44fe8c6906824b441d28be513fe252423e8425084e403a9dace7729454b4658e9485163d403e56e8aa114ba2ebc3d183411a8a148c7ac8d7c8d6f1d2c08c87710c12403c5768a6d176a2efc5a9941b17822eec5928b3d0676108c35983b1183a206c4ff8c9d19b6355c6dc902d0b9e435c35b500fa7c218248078ae917662ef45dc8b23167643fc1d886b3276a206a807d00f27c24b445d88bb716722d3c23e8009084622f43488a1f0c5a252409f9424a76b28144fe8c1718d24ffa9d8ca1b26eb146476152d19fee28144fe8ccd182e31a48fd92d1166e2cd473b8b0ca5a34dd49688baea6eb5214a5152d188fa4eda807c635201d394e8ac8bb1176e2c8459c8b4f072e39dc128847d1ca5403e9688b5317822cf4807942ea5a3521c9688ff717622edc59c8b4f0f66108c6b652d193fe28144fe8c9d182e31a4a6c91fb0a46108c92e50c1a76a2efa803d2a90c59381e37c86f70ee24a5425d86a91c0d12ee24a8493003212ea703c09302c218cc575943c97bf1584906450198061402563c01d2761140600987250a021dc47038771143a04641758231242a2b1c94a84bb88ce124c24a84ba958f54bc5ef44bb958e23f486084bb200d4a5635280369c7f37747ed4d0b8d524952280c11900261c942808c030ee2342c703ce3f0479342e3b88a1d05d608c4685921508ce219424984951c0e205c65cc01d0806155c319450180261c942808c031971489e3e9880099731dc408c8a1d197208f49549369252932e63b88a1d02320b9c1758231244e32e468592150926125447e450180261c94280823b2ad114063b88119143a1404913823d25524a561a89295031e3c84039848d0afa104ca22862302be4b44437529586a210442058159092612349e58073066a1f4c2da8800a44f1dc450e811905ce0bac1189069242a342c2338493092a381c00e87d30aae20042cc8c269a17342c31180368a031dc450e869526d20b9c17592151eee00dc2338493092a32e48608ac726ea401a08cc0130232140437a87252ada1274826c6f50ee21f9c826449d893a211a5fbcb79177e197438cc5f91711140608c92bf1ffe55c438c86f90dee046478787710e96489c5fb95130a01489e08c92bf244e55bc67d5227aae2046495f8f0f0ee21d2c94a867f1ef2489caad9474a52b3de437c86f72aea54a4604929513de27544fd957313cd54a690d86611c5a54a2abac0932ade3022ab8d57102324afc7ff55718232004c392956d1e1e1dc43a5957117ef2ec45db8b2116c62ce45fb957384a239dc19c8c19237d55c69bc87710232004c392956d257e08f4175884f2adf1974779521586a64852ab6ccfb0476301aa3ad475166d55967f281bd2ad5544ea52935aaa174aa42f154ff86960584a898c08a8675384a1952b5aad23024316862902b24ad29dfc6911de54ba60b08c092306103431992a926d2063c2bc867ca5674aa42ed51b7a6d21b52313c43d1daa553208cc0130ee204643138e2f0dea2a0c8e4931702be4acc60f91b6a567119c9df462782321bd48e48a832aca189c353956aa36f1c94685ca1d2a1608f2313d56502321bd43b880130e96189c39282330d4e1bd48e48a83003a53fa543c3c125d1189e37a91c915062a1c33f8bef0f2a1e643d886271a1606f48db8c1f2566104a685c67f00363e3c00c90071052342c4de556582321dc400995651c5e1bd454191c92ad61c940af86f5143a2fbc3cc956d0aaa435450e956d047a01cc1a8818f082155b6175823108220d4c4fa556b803223f2ab2c1190dea004cab2872504764354ab4d2a926d23bcaab2d5650231559e3d88f90aacb1bd43b88013150e2a0c5f7944ea3931f2c8e453879fca3b7a9b4c65526d1480e901823c946300748098a309507156c3e4879282332a0c5bc8119177e1a44a3f4c6b891231aa541c1190cfe4eec3b880130e961a449c3955d02321a445415387aaca2ec45909387176d5596aac8dbf0f6655aaaa4c43310850466aa481191ffd558e3df88caaabf0d2c00f8161181203bca89865b1cb708ec8e04119aa9204640098e5b2abb2f1471455578cb6470272dd54927761dc43a5955715522b945d88b2116ea2edc59c8b9f0dce0e5c19c82511cee396c4e689d30d0e1a244c8894300c60e2405d8483119e23943008106aaaf55243b8874b2aae55665b885ff1735555e7fb8a05182e3d7473b8dbeaaa7460c954554f919624941915549823254f600995378ca6176a08cc1190ad20464779552f8aae024a834c07120d154ae58c8e77173954a6a7085f0a11b2e248468ba2aa2718cc2bc91f729133874208830f05894ffea8988bc922f0e5c19c8251122d4dde0f192cca56b01cc2a88ea0823304648b8d44129a10f7e5d98b23177a2d949bb8b3a823304641ef44bf8b6e12fa08cc6550cb201cc95a834b047650ac8b881611c5a030c08c8632a56b195432c80730ee217a466c8aeb0c660584a7088170806) (ReplayFast.packedGroup 6 0x32cc5aa495b869e5662021c9b3011e024c021804719660a4c1df8aba807319fc08c803916de256ca0395b100e255f432994fb1812539cae589be92b7046401c910c8feb15546f5478d8aaa0634039428780260a3c14387f511324f5a01cd57b1d8600e4aac867f2b62571c15c80710f1a1c0c11483511f2252f431095cc8f1b19fcad895c7065e0ae4038957d1e6e05841a992e9242a18cc21e82eb0ab6226c2dd8e91249203a413394dc85173c0ca9a40398b9219fcabe874b0c121acc3298c7d29ce302486a815902be0b2cae395cb13aa00e44ad89e7134627e414589fb075a3954abf428b8ca6571c19782b900260a3c44c843d0c420a2c26c81e30f1955fe41486df075a35e43d3881b135628147068c172afd3b0e7618ef2ab9f119c209524986a64ba49248018aafb1c042ae8a8323920332929c1590c6546b67c894bd0f62494a761d3af002619fcabd874b1d860a1c8d695c8a8cb27b42fc8024a35b0a3c359867f04d2182415c832f17de46b4a328c092afa1c0c11483511f220844ae6c7b1048e2f0c9b155cb8e06472400d546585722fbc31a9464a35b4b2c8d68930a8cb549c41495cb16ae2cb4a328d78ab9746b420a88432b1328546669486a35b0bb490a822923590a1e009828f2b8e47dc039828703c23442147c5b92b110a1e9eb8287051e0182ae3c443065e571a761c67f0fce3b0cae4d36921a93b0e15c8ec30f2d55f64f3803912b6268c4fc89fb004a0eb4abe4ec395d63b0a9ebc34b2b2647dcae3807326d20564208830f27ae127aae3c2b9046a0bb2ae2c1990d7956d64c495b4ab873d244fa8bfd8e022ff25fccbf90f2d57060b0835325d232a420986a7057e00627a4c7031e9156fe6f58ecb2b7b155496555bb86a64ba2060c475018156e683285eaab6f1224245956aab6b2f4c2d881c70d7956ce6f5816113e956c695490d4ab5f0adc11755ad81ee177aa42d48500e556ae78188c0ab4f569c5ad55a98c062bd2ad3c60315ed569605080a309614ea6316922329f2178ca4b93a88bab175438a55a388b2213aad0ccff1f42216aacfce491f41261e4c385b0ab3b4b2cacdc2bf1a095666062837cab2f17d45ad55958f960cac244920b09a9564e8fb834b2b17103420581592b15264e4c987aca2ef20d48bb42f5a0c23ca417a82ff04e956460099588aafb206c4fe8c69140a305c04e8a09116e27fc3d38c9d105249043d4957d118e228c662892d17a60c840cd84b094531c04514558f90521a1c3448bd3114619242188842849f093c3df8a72ab1b22dc36151b7a26e01cc0f091b6ab170ae403955898aaa561e32a85809c1b282445b89ff193a10c47068842ab0b010401f8738aafb1b7c4fe8c69140a305c04e8855034e29cc39a803f2af9560e38183511d962a0c8e48411036a006aac0c5550b0148fe21a923eaaff215423a81a70e6a55f62c789b4aaf704643bb4c2b85c630aa060d241018105fe0d5817f03c955e619c8990aaef1e848c05575a3021e2280ec7bd203955c66ed8b1a8bab17541b4556f8f46228a8a7d321229e2beaab6c8992ad21b5436881e10b7201caa97cb410bf22d0aa94c3b707722bc2a8acb4b0f662d32a89cb572a1717e45aa54f981de178a10ac71916f1046608c8bbf042a2de489a947ea95b2d0c71c8b56a9571974a51c0130bb506761a0941f1b32067405c8bd6a83b176c7794e5393b2288a08cc21500260464729941d0dea1c9411d8233180e4a14427855508b15076a0e821502323c3c3b88bb1169e2c845b18bb708da22f4a7c8a20a83b085408c91351e1e1dc43a5941d2ab2528c3d992cf295950768fd8dd72839394e10a913502321dc4009874b1ca61bd4392904d108e21241758c069ca752ac72954d58b96355aa69c9fd18d2148aa43c81b17d617fc2fc86b70bb6194c713c39b16612fae1cd8b2a8d6f0e6c59642158232004c3a58771042a1bd435b8b53164a2de45f58725042608ec11992850aaa157403992ed13e6055c07580cf01fe2efc5da834104a20e94085806500962c2a5f5cbc116a61dc437a8013167a0cec2118725177e2c9459e83b10e96084c5f546b7842a1bd43b8811900261d2c35b8725042608ec11992850aaa15740398e2716422dd45a789f5069e055c07580cf01fe2ec41a0825102162c1c02583a300c9389e00986b7042a1bd4392823b023208cc3b8874b1c4d43661a094609c4f4a142aa8073290a389c58a85f91625389e1d292850aaa01cc2ae821321b211f4713548581ee542a968c1570c59389e942855500e615749e08e271442216442d87b10cfe1e54a6a95690c5943665a08b4b161e26cc968834f02ae03ac128881b019e2814459810b04ee012c57a46b782324f0410a87710e961adc5de8b39169e0cec21186f508fa436459083971c4d43664a58a2107d6436442c46b7823208543b880130e961adaa3ac42306760faa7fbc60516052fa63028af29517181457a46b7a7823fdc4fe8c6915161adc5a54a8b8dea2a2c29146b7a2b23ddc7fb89ff19b6534c4fe8be5140a305c37a8a8515822c3c593825117d20e3424186b715171ec45454bc98226041a35bca1b0e6e42cc39d8dff0dd222840588bc906c9085608c87710e961adc10a8b52a7ff181458544798392230210acbb517761b9c5bc8b2517822efc5588a6d15da0d041d2825117d2))) (q (q (ReplayFast.packedGroup 6 0x576a978e4b2029049e197812682831b7c01c93c100520464abd874b168205740a081d5050e0bce5108ccd0d2236a2143ce4b10b62d54233828386660efc44c92e309a107562dc959082bb2f345b4414180e2145c1978b41028228846ea8ccd229e36dc34882351caa22fc114844d16a905061978e4b10b62d542338127877e113444c84d08073549c41493bf2af6571c014812713fa31a442b885b0f62119c7a495930aaa55f43cb82bf2b76023c0498a308053046401c8ba9177a3d2c01c8bbd0cfe55ec014814102ba07549549007244618a42aa807302a6055ca3289f483ab2d3c59c811917522ec436f867f0e960b2c9fe8013173e075450a8dd51b6e1ad45078947084620a4714847d1ada37bca3a87b1027e0a7c7c8879513ea2054074933083ab1a1c59c8b4f067620a45728aa914ca19fca3186350c8e18b4acf89bf027e4ef450f415d96722ef45728aa914ca19fcad8832f002655f41478415087a0ce45b190c127ea22c416c4141805219fc08c81412552488c31494790aaa52120a0d57b0cfe00a4a5e95c72b6100a601c8bbd02322ea45d8957b16ea09a43a58b85050e057459c87a914ca2aa457285f3169e0cec21184ff0ef220a436f860903aa285450789c512ee260c63489470f4e30f42e085bf0436228445488a5117626244d8892311860bcca6d81410bf61a3c014851f0a7107565a7833b084613fc36f94d90c6a192c0ea8715138227244b58c7b0b9e0d9a0eacae5247e29946be891b0676108c3bc86df155219fc10d90271306252c83694da82bb00e45ba8b85050e17cc5cf867f02ba4c1c009936903a9057601c8287177a19fc036815d20d24f5a0aec0132af604645d48b8517621b7c33f874b02ba28545078dd518d208d45a78b75176217ec5838db71caa559c291415d846a0cbc03682cb06ae2d3c5ba8b8509fe20a45728a6504d21d2c2ee922305062d8c0ae924113ea1e9c46381ed1f2224243d8822519ea38e2143c039170a2ef45ba867f050e17cc5cf8c2d2b9137fe53982ff10b130b6abe8b392af620a4197828f087a2d8c6168d79193a2ce486093f506723f2a616d57d0c6a19146048c2d173e27d47c894650fce1fa40af86d7035e460a143d57b00722dd45c2867f050e131a4dfc8290d0e1a24724959f1afa558c42c428f8572485411489f483ab0a3c03981d525a227d24add5b30c65177631a8dc31966256c5b140398cfe04643a5860900723a149dd89bf0bba2b645d2938f16de2e9c5d58dff103617fc3028b9925f62c026ffc9ff140a27f44eb8c1718d2367c6d288bd05fe163c6ff851d123a25f46c6847d0f4a46022eec9bf00724eec08c8e850cfe1d2c30485dd15d22ecc5dc8b7728064ad440d85ff0c0a2e8458492fb8ca64ddc9da8bc2a56b27fc50289fd13ae305c6348d9f1b4a22f417f858f1bfe147448e897d1b1a11f4abb45dd937e00e4abd85dd00261d2ca4390c7aa6e55722eed3bb00261d2c2ee879d0f521d2c4fe8c69140a305c4ff8c9d15c22a945308baf169a1e9c04e953725f61a1c3448e49118117764fe8c69140a305c4ff8c9d0cfe18243ce8ae1154a29845d787a7013a177495490070c5205640398575218e2cdc3d4948314c22a9457089ff193a172433f86b32afe551c5b050c78bc603d486345dd8f3a4ad416589fd18d2281460b89ff193a2b845528a61175e2cdc3d3809d0bba520e97d86870d1256aa2eecb3714c22a94570832f00da0b2c2e4867f0c121acc329957f18122d8421e88991d8603e42ee52b580e208d48e080f50f3a431e8638b72937f04644df910c9b533bccab688bf2a2526fe01c89be824f1d2c40d8ef3229e55b4ab494d1259a4ad45758bc306a208ac2f781271b5126fea419526807300e4009867f137e54d695490070c52155433b85e2a8cb1c0c5418f379e6e006a983c0230e024c1a4dfc0391de6004c33f828f26d201cc968867f26d2488c009828f00e651940eac9bf0e062a0ca5081d52599442e27f8b569e6f1f2ca50428b9132344201cc0390cfe04641458b6f280e2dbc9fe910a92b70efc44c8d111d860dfc79b80fa851700e433f895b27fa0a2ca2e4db78e0215746db84f48517256c00985db0cfe00e44ad93fd05964f043a58635297a53ec4ff8a0513fa327460b8c6929b21e9cac486870d120a2c6dc8427166a2af451e8a812a690a2e520828aab132d1c6dc8b3085172c9c5428ac105162d2aa7dc81b29bb2fac713c5ff1c4d52f69fe80132ab94ff6038865318fa488ca7d93fc92b7256c7794043846a370c11480910085256e4ad803900da19fc9ebc62d0c524d1683292e995d617c286acb2b1a2f17e4596422984520adc17649bf8fce1fa43684283846a0cbc0368071077e226497189bf1d8653c41bf8d1701f5057611a832f0c5a539c062815d00324adc1598795268e0a0c24c831892b7004c01c957b0e9618d44ad95272b1218d4197940529b2226420a8ec3229d3cde0ed86cd256e4ee2761c3cb03c613624adc0390cfe55ec11a895b141e31a4a97914f0a461ec47c88bfd1cab3a848c380e71b51256eabd80392782549c11a832f0cfe370c4ad82ed0e0215741598a831cf218cc3c9801d0fd206ac36c495b846a0cbc9e0867f1b860bb415b82b30086256c319855b15d64d1400c4abb969632cc5af49bf9132076c68849a39682) (ReplayFast.packedGroup 6 0xe6c6c74bf78582084208ccaf515ee32cc584402980522efc5bc811928fd1e2e05b80e08d1f2004845879682331a440148bbf1ff239540148119177e194c5bc860526ee2c2a33bcdc9177d08be1d98b0a823300a408c8bf70026176c08c8029226a4e3208cc02916ce04645d68bbf176a2f046938a15045e10543ce8bbb0cee4e9c72a845d29b218d4911862900264bb49d485e329f21ec43c7878b01ea0dd44f98b0b04220ee412393628cef2f0420a879d17762efc71395b105d60ba4221957d167a53bc33b8c090c5a1a3c4f94677977e1d2c5e0879d177656c4abe80710c6a194c421889b1016307406886770c66156c2dd88010f621f2c3c59363262e4924123808f06a2553233bc62502c24d3c4f9422f9a4e28544b0894b00522f045b38119175a2efc5368aed0e96340c6e18f2b16a610743ce8f3b0f4e1ea472a85c90c5a04fc75f8ba31c9235f446188a312362374493822f167a53bc49c833b183a4cac85694da845f18a42aa862d2446004c9d487eb0f1e178ca7c8677045e27ca75fc01327fa54d272ac0291c4f08545df4dc98bf22de26e1c1190052349c50a8d0317823cec604922313e60b04ac14d0397822d9c5df8635271232cc6818b529a4f00a45df874b199a206ca778b79050e1c62681cd272afa3724a328dc313e6156c6814dc982be4e2c80382b9242a10441a889f29b87519498b89f3057e4852693d3691a4e0ae4abe87c90f96485498b89f302be36a61a884109a4f0ae4abe8f91242a27ca67ac305100131be38a8c6f015930b60de9058979b0ce441886df04420e5c73b88b1139926fe187840c93630cec4b54989887a4b2c9b48ec692ef0d047c648fd8f963dba45dd2cb09121352458c9c319b640ac4c84293803e03ea01cc3bf046a0a4a014c029295600e228bcdc92aa900e601480390a2d22a62fc8acc8a9720c47664517970a2dd42f99135173d12d622482b928f620542084039807200a20eac417075a12aa01cc013007105de5a3833b1661057656a89b482831c542b887ac807344d48488ef28053046401480392729010e0bb8408807300a408c8ebf0a96502408c854b28ba1e746df4029828205745a78517173e1d2cabd8b7500522ef44148bb102322ea436f893f15ca2aa453280390b921de4304804321da288450f8dd5193a25240ea80130f4e1ea472488c71156248c25a8b390bc653e407b949b1b6e155403989f5056e1c0c1a691ac851f53e414787c90f964f6447e44b591de0cec9d29475130602fc0a685c70102003c155428f8bc653e4a4d8db70aaa156c9d489f50e0655920eacc9d0f4e049a021cb4f10521d2c31a92a90cb647cc1978b63002643b45108a1f1baa32746db9463046a4f0c021415d8e9605045d8811917521b7c0ae8a211baa004c6db81d52b8222a44fa41d5aaf6046401c8141177a20a40ae8a1f193a1d2c5d88ba90dbe28846ea80131b6e075414787c90f9655ac0de8d26851f55ec08c803902822ef4414815d143e32743a58bb117521b7c5108dd5002636dc0ea851716ea3d244fa8161181247549068ca9286215542dd95b7065250520eac6352552210c1978415051d05760a08bbd105200e4014885710b61ec423395c302c20d4c8c1815c828300e408c814116de152ca034141807205040ea84b5143e32742ff953d1742004c14393272b1112d625a81d5005243b4a4644b583aa4f0401481410072194c25a454b8ca6534484a9536896b18143488f4126ee3ce20eac1410e96145c0ea84b514423334713881a896b145c0a0854b096922a660f868f82be51922eec5bb1d21152e28b8141005220a442b885b0f62119c7a485ff2b822ff44fb41d580720754abd4517aa7a00e20a0c03900521d2c0a082872a7a145c5108ccd29f5145e7ab8b40850f004c8634141aaf62ddc4148b71007200a43a581d5165654f45b6828713fe27f464e87a718d21ea47818a49159235f45bb8829151a33fc42b885b0f7e0502273d2cb2b150756ae3815da552528a01cc77900520464abd874b0c1200e45328aa915ca2ec45d48b75177a2e1436f8829127e057459c81d5143e215c42d87b109ce43b45a744e788ce5704ae141d589fe1b7c4e18c9d187a1e9c3d4923f043635f4461897b204e152c4c8833f114a1474273415d977a1b7c5c2815d169e20a45ba85fb0be62c1c5cf90ed0682287c4c88c9d0b9647cc6e18b6303c60a2a0aed5c716ea17cc5cf86912b9100e601481192af61d2c01c93af02ba44349d795270dbe4f043bc81d5127e17e45488acd149a2d0c59685170d6e206a28bc33b084627fc4fe8c9d19b625243d38c691b721ea442d90d11f4224740bd817106ce0bce10d94da83ab29245468ac916822da459581d5050f2fac40d41d593fe27f464e87a718d21ea491f95a082bb4434a938ef310521b7c134874b0c121acc0ea8517290e27fc50289fd1412270c64e87a7182e31a445b809d19fe216c0ae8c5f2b0a17e45668931165a2d5c3d4842d075a35e423b89ab010e05dc996415d96d22cac5648a8d149220a464e87a70f5248fc6be8141890a232a01cc119221a4ebc01c8ef2824f1ea4acf4039828200e49e08029023255ec3a581d50a2e049c179885b08ce0a0c0ae41278dbe0cbc11a812714423754666914f0bf21a446db8e55117e08a42268b56824f4f0442d8467024e)) (q (ReplayFast.packedGroup 6 0x349a9d1d01300324e8a0cec46903390c4e1898266a7c32d445c38bc117422c245b28b3b28ee3f829ebd4c51759475e11991d6a78717ec58453bf89fe2de29dec2e705d20df21aac3551bb54ece6678e9ea753377c1c7534fa69e17aa9c7d45b16854dee0108110a6ef11f45a1534f8bd22bac6755331a4ba2cf2996cb730f662de2995d38f17594b465c187b317114ad617382eb09a94ace1cb8b3899d718a46758632a52b252c1f65293891e1244ab551f5923e44c28eac2310e49474659b8d8116c1464e5ab8b291bca2bda89ac5a30ac1432e5d78b611d3e2c7a2abc0972825058e04b80210aae058c3194c47895612b41788195188d431eacb8b56a0db2ccc36f8b349d0f22148d24ac78b4e4a4a4adc23720951406a5094bb012111863ca82e508c10a1e0d781b9027507f699d85ea806f1554a4b4029805200dc0fe82871d0e124c94a428780520a1c0fe92d10a020a1c01b802903fa342c01492d10a0200a4968895b158d07f601486a5005207f484848399d3e2ec20fec037107200a45c2888103f920e60148839209b21d46ca4839805220e48484dab8faa123c4374839806e2d3c5de802911062d8c20e87e717620a1c0098dab176e1b9c41c877116421d2c760846706823a7c49e89411292305c1f5877f1bb5381e74f8c1924f136ae37a87c7051e1c94437906d209900de014803725a21a9414380371b56140601485010dee1be494a90c709264eca6d5c029050e00dc6d58d0b158f2b1c01488810a021bdc37c8e07256a024a6d5c7c723ea27d46d550c7892a56ec0474dab982228c2563c02925a200a46d585010df2381c94a90c72abe124c24a8ac6a18f00a46d586f70df2381caaf80929b571bd43e38795057256c24fac6f5150500de01486a5006d26ce5c091d1157500de1438013005226cc89a887513ea2fec6068c23180e198433182e905d616ec39288010dee1f5401b8dab0ac2464a4d9c029136600da836c23b2565416e2bc8632a06f2d0c9ce8f70936700a44d99090851f1f1c14749b3805222044d98ef2993f20bca3a49b38fce00a4440828700260a3c9f0945d00263d2c31a90c70052220c44089b3193e37da7a5c62d0bc606d49f2428f8dea3f943ca8adb0e490a1e014828f25a20a1c014828f1e963a1c9ca82bf0faa124c8e4906d0f2d3d2e014803700520a1c1478493092a55ac5de8ba91e96256e2ad957d12b50a3e147802910ea42424fac87513e90a3e014828f11064752147c029051e220434a8287177a2ea44fa8f4a851f0a1c2b48287177a2ea43ce828e9b6f252486549f58f8e21a2147c0290d4a0a1c5db932b173e2ef45b189cd12be004c01487c7050e2d3c5d88ba90dbe1d2c760846720b651949968b39051e2f146db92a9160e27d481b8e41069e03bc1c99347046a29ea996c93d067617ac07f8d98a6572d3c5de8b63193a32cc31a94a2850f00a41438883212126c641c89b0a60f0d044c852fb8faa404a976c46710dd4b961d88a7e850f00a41439090a5a32fec60384491819424635290908c47188caa9428780521a9414352b59812397683494fe850f00a40098881050e50721c2c739070a25aa6c9d4410c5135fe72e8bb8850f00a44408ef300261f9c014888110ea35fc143865b255218d43bb802918223b0423384931b262f1411a8a672381364e518858305961d2c5e1881b13fe27f45048c9d17ca22dc6c992b50f3a20ac5ae8d7916654ad659d83391cc5364e5d38baf17722cdc5708aa514c22d845ce931f0f4e3f6c12a8d92a4f7025c04c87d3092e21ba6d5d437003a36aa6bfcd7f00524756a1e86a5235b3d3c2f55091806e51a482dc6a51d2535fe0148d7f23593e369f0862b26f61e7472e4e2b96363a7c5ae4d7f805235fc00988812ab935fe01488750026220414389b313fe32746bf85db27ba4f84315949d26f61e7459b8b9d00d22e0a6bfcc9d27c218d4a2b49b38e9653ea4d1c1e10dad20fe1e584d687d33d24048428787d20a1a3f9d1d50c590fa68488028850f00a43e389fb00521a9471587f31f1a004c01487c7050e488c316958124f50a1e3a58e2b050e00a444094fb140a305c4ff8cdb193a1ddc134887508ba3e3400987c70c1218d495482cb1f2220fc6bf89a317662eac5b28b5116762e8436f8417075a0cec6c08db7042626cc97280af053e00dc0c98a09116e27f45f289ff1292119c25584ad07d23b840e6905a93471d2c014828710ea2204715863529f627fc64e89a30bfe56226bfd4fb13fe32746bf855b0c664f942f04d7f803200744d9483f9f1a4aa431a874b1c560a1c014888129f627fc66d887508ba4ad41098bc3107e2d945a88d7f167520fe64e8df7105e20fc6ad8b26a56b0acc972527ba92e47569f285e29c5700a47c686a50f8e56c48fa82b90f2e38ac2ad84951461097e380855d04bd46b64408ef2a15b205c73ec1611cfa4852848c8830f8e27ea836c259006d0a1e1438f8c936726cc4fc49fb8d4a21a24d9c9b3196627ea7c6cf8d1de5268e4d18b76a0b3042c022502b96b632cc5a350159d42042c2f54f8d80523e2e44087c70d2a21a2766c2b91d9a2fbc4f94f579b4e22f27a0c5df0bb643949ab4f3b9e762bec2fa8afe9e77180c2fe8b7c9d9b0ae490a4ec7861a081c1334ebf82c2024a72ac8351f15370e5a385f51685349e93d88469a07) (ReplayFast.packedGroup 6 0x3fc085810d0c66056476c81e900e604f42bf83931fe63a148b4926d141e2cd4586929f16553fce3b794bc9a9f2ecc5b28b2316ee1d5caf949e7a002302c24e90ad20ee279c5c08a4d159a2a445ab8b7f15f62da459693cf2bee353c239916105b1279e605849d268241dc8128aaf203619fc6c98f21155e50f47f9957d13cd3fce19c85f7085a3fcc581908315f142b624e8c0b21ee400402883dd201a20a4856867f0d461a9c9c193a30726406c5ab8b1524762cb29d1d0f727460afc8e48bef24365646756810b0bd94e0e4148b5b163248ec598501ba036191441484731a42288450f8a27138a375464e88b723764904ad28a81166a2c34599906d1656353c3d3801724f230f428e821ea15b364c2f485eb20d22bac085810d26a60114319870102b24dba806cb8717562ddc27f9382893b221c24e50018eea40045d18b891b064032800c77518e242b26bfc843200235faac0c34b1dae3cb440b8e7d2b0202440478a30aac711cc19c8395216d49b619c842d08e60e547e58c9d19b62644ab18842a15b1dd46c195972b21279e87b926d215a279a87bc35121ed565e4439596a2d346ec8b49390ac072c143ce8b00abb73cbca9c885aab234d04a2fd45f16d217dc57c545f8be6517a6afc5e90bd62bacaed4c0b8dea5644a1691c9181618cc318922b1abd4d065be8a5515322b545ad8ba115fe2cc423983392681580659f8b0f145e2d22affc38b1f6e52ba7f0cb531fa22e247f08ba2abfb4ddc5ab8afb165a43845a155fb8b9a0d8aafcc903044d57de5ab839f15f555b63b983c72ad957d60048b3eaa4354845a04e5d9cba364aaf9cbb916762ecca548b22abe30b1420750e98c6643a431655efa4561c12af6cb81171257ac5c153ed8d461a9c9f655eba8223692af4c5f316e5579e1ca839d1619363e1ca8d8eabcb3ab4085935aabc72d7c5888b612bc309449c055df9e2a301aaeec4e90e3d576e56b8632abb30afc90a91f70aaa1e5aaebc2eb270d483642292c70aaa48326f0cde110b140be8178842a0cf225483355d58ab618c24b1c47310523bf46908bd32b1e228c50c81cd0862258aae9cbc128065722ae8c87b1b5957361a288a4ab6f0d2c38182c123921e543e4801b02be10443fa91f69cfb058473e95b70c65572e3ba8824ab932ecc5b28bab178228bc59155c3985608fc1759214ab6f15548fb55b38dea0d2c1198bf6ab5708ec39055a1a41a27caacfc72500261c82accd1830589565ea7f8846ab231dbc739556586720e54ab29430ab171aacac4c49510d9560e58a83a9273a0ce48df43e987d20d4c0b091f097f3157406643e98fbe0afc1f487010d5315743cd406b8d5201ac2ad87dd17f156062ad87c91dae30cc049557f90ae1ec47a4543190520ce423983952861457604a815f0c5a18cc2bc8f2120d219f4208818d22ba55fc2b08023058955fe2ae82c1011d55ee1ce91beaaef1dcc6435573905e20d45e04f83906a0d047c1556d8472528c14e8299060e099aab5c3c71dd51a3e184830f0d1d559e44c832b0f961ff2ab2c015237d3eb62478facaabf006400e955eaac7173c1b1555f803600927cec395015a0d8c10d8f9caabb221c67155538ede3252aa7cd7d1186227448380d706c60d9c1d48226a83b11aca0f501d8ea240729a0c42d28394b5e1ee92d682cf007c0b34ab38d660032227c44f1565437638090dca5cf0f149a052bb8b7a4b9a7ebcd951fad49264468d1b1d52211a8bdc83322f5030641480c09fa720dc7e9493ba58e24ea8aec1612491005601f80149e8b028c8ae462b9e8a18aa0b3d2bb02cd4e7e383939e85af1d4416b5035906a40d2a7fc65729fd057654c815c931322644c454f38146553aa54c3a92ae52b7e2448adea9130d2ca44462786a2189a981d0132605493e44c924ea4171b24905529f84a24a7a559c06d156502763a6809c9cb3122472c424f8ea2093a310c0710c410c960388324a79b0d449e64c9190663242973c82d25cd4a4601192909e131a94784524d913249326ccc3391b313a1e32f94f287d31f7c1f4432d8d423a1a01cc32d0071521e19d94a88a2b145491153a5905e4e92869c3b121a5519e1ee9466a7eb128ca434dab910636aa8eac6f923a94bd61ab93f4a4e70d3497a456b813249ca2a3c56b0a8d38d63798e34a783214c9e054f7835653da936c34b24d93d6e2758f5aaa9b028405184b2aa8f11d43df885caa6f0c8425755358166536aa93d18f1bed40d62368e39206a507a7f0cb0b167a3f845b354ff8cc2301c42482e929f52f365e68b9aa9f7201478c85baa9c30d8c4d8892e9ba32e9c5b98dd1163d53466ef8fb6a98b32cc01a90cea97b538438f54bb9d3e2c8aa55ce9f1631528e1198d3ea93b1ecc6ab8a1f1cd9515e2369456a92f28745f75487a8820e7c579548585ce2012a41c6f50e421c7ca1689f7a9922b6c3cc49dd93ba27da0f5c55710e106460c881af03d521f643e881ea8ff17ac2f4887d1e9d51d61e488249f83225c7e05457883a0ceca0e5441872a0e6457b543d8bee2c02a1bc341230a3a7aa18c98305b150761d580db1f773eec16c5415872a3f2a07dc0c5030203eaa09cb550bf62bda8d7cb9917462c645ad91af17392f365cc8b7d17462cc458c8b9d0ea22f32a03c57d10094ff63ab8b1aa7cb008489a8632a1f73f3487d4d27910e)))) (q (q (q (ReplayFast.packedGroup 6 0x33e291dc095011e0d4c185522b986a006a709c8291c26215a8aecc2b082130862938e8d0ed238b46108c350d4e006a78ec47316c9308674685270d4e1da471689f91842011c00c8c0919f130863b48e2d00423082716c5a50b521d02610d32520190c2eacc8412860f0c2c183874298130c3418887428a4f3a343b48c4b1d1a127429386ff0df626cc0b08c09109a18cc83480990a9a4572426c1611c5a3022293ce8d0ed234f474687690a4e0d4424e884d13f2122c6104ebf9e4218b2646c06f1e39149e7468769191a1f3c80087410c66149c75f4c8d893a2134746876913f2122c0dc815f184218cc1a9808f09de32328aec67d058a063c90a505b856a1042716d05b1c593086601915c93f340341b58c210e8521367468769093a56ec8488d3d27b6213491549b38dfa1bfc3798acb152e27e2426c895093a56ec7468769109a011c91d90691366007419587d10ff948ae24e95bb1d1a1da44268047247648ac27780cd0c661f440ac87430cfa0c1c2be87fe808f011c0248744a47718a4316815f201a13bc024522b893a41a474687690e8a1d043e88f47058a057c6018f21081d2f662938bd8a37b2f3457f5169803a006c75050ad8a5617a2848c6fd0dfe3a82846c339166541ae5c48b7913cf17ec585484dab76279c527801d0036012498e884ca01b1d147a38740a003168c2cf87409f031d0c2d387449ecf4cb45b84f43912629aa746c02502571a449a786910bd617a4449881f1046364c575876f0eea4da4319950f1abe04ac36c85b70fee486c9f988169ce34d4c3cb4e5d937e48541a880909cb30ce47c04cf986a633e26f8c2bf0dea1e526a7cd511a9e2dba6aec29f0631353e9fe8ba49a930c1c3fe4cb9970e4f0c5bb4c15905230525fcc92f01592f3619c8df093e751ec9b449ef80ce12b24f6c339072a40ba4f3c9e702be56ec60f808e93cf025404b8bf8937b08ec1be4025804a145e43d9091103d101e246886c85770cac3fe4025804a0e1c44a8eb91f123a0c72e420f81b60d9a105d2d1170100961c38025041e22544f3820b069610ec1e18e59102e3574af7420b870e41ac8468025041e19fc44a8f890d4e279c28b81110d460f74806820b04c626f4915848906560aec18c84071ce23a3445d440793da101c3188aeb0bd927b628b8f67102d0aee24487b1062227b420a9421081d082e1a8801b102e122419582bb04160c6420587b1082a27b69dd93891a9e215a4f3c38713ab225467149bd93e627b44de89ef13aa1d5caf049dd8f3a19865308aa515c22302278ca59153a2b64460420f870e22548468d9320d200948358f890cc2145c278802306a2205c102820f1e4e2774233848b0912044451885f10b32146461087fb0e9657b45e68f43179a4e24af595e893bb0f7480688950816105496585e90afa146429685a70ff61d2c9858e8527764e246bf8a151baa1ce46d28251163d13c644a8f891d4213c440b89dd0916122465c49dd936604442f54661912a3e246c9876f1042400425e848b0912501c518867d1a92494a012d08d070e225433089e713ba43dc7c4802493bb1a9c35195c109120062012c9dd0049198633090f70bd255f4024508d994e0e1a835ceb9070d37961cc8de4a0034de483495bb136604442f8804909e257724d9c097012a057c04780cd058a15e41044661ab8205842458489195228c21c3c387269e19fc3308d27200242349e08f391442287c6ee8c9d058e41ac4d98bb2a0d74f0479c8a211bba3fcc2f9937716ae2c541ce90369fe72d1ca558b5a9cfb2d44a5d8b648cc30e1c9a786a30cfe39f4aae8887108e198460394ff0b761dd442482e910021ec4a0d80092c022d2a73ece7d1f1e43fca0d80091e5648a4afa8b0f23de3ce27c7c7751b0539f6a2693e127824d0479c8a1f144e327445b94050c8a57f272ed45f29d1353e6948d7e98170d2c40b90f70092058473e86a70bce00640678371137f26fc20849e78e02157491587cb23790e1e6a7944d093a0e1c9dd8d4f2002279c1a588170dba302c72e8d5f0cfe576c5108dd52a823e3c7f95025900a1fec185833489e313c42f44ff39fe62dba72ece5d0cfe576c5108dd5204a3e3ea2f8b9b16321d5ca954e5d8df21bdc72e943298172ecc5b28b2316ee500c5dc87571bb611cca0843879a9e40044f3834b093a302c87b8ed72b0219fc35186a71f1e0e1c4f9906b262d0e1e414907716fa2d5c57d95f72abe00940e784731a420afc5138387242941de812945f0bf62bfa835d2b72bb14096a2f8b6c9f1f57244fc8f8f0f6257626a7d00113ce12741e488250e961dbc6a795d327124f1ca9993c72a7e4f1c9e493c71fe617cc8d74ff396e24cb45178b129a9f0d2c87b8ed714f6039e0738eac93cf423424e900113ce353c9a08ff3170241ac5ab4ff3a00240942398ff3166a2c345959331166e09443ab901b9cda375c6cf4ff38bee2c0c57c8af120362c126a7c9e720023fcc6a78b8120d72e0c58a8b69165a406e3ab94a89fe72d7c5aa8b1116c22ca43d986e706721d5c1cb82511bb6578c4e9867f128641aa6a7d001093a279c6a793bb1fe62e6c5988b9d0dce49b27f9d001093a279c6a793bb0c8a3fcc33f95db1442287c6ea8c9d272246ec59a8b0d16561d5c73b4ff3a00212744f38d4f0c8a4eec0288d930bd217ac834851915d6) (ReplayFast.packedGroup 6 0x2c2c1e68b67172e16f4a248ba3148e2f04944842d1aee24bc403896a9b332cf419c8b6716162e2424e8b53082e35dc4978be51b3203fc66c8fe0900f31c41e883cd0726207c4038b3d06722e2458580db16ce51245d18889178210b431f902ea0d32e2483485da9a533ce46949404a6bf1a6ca3f4f4f991e3d3c2f451ed885a11cc8dd82d923da286296ccddd05b1488e00985db1d1948862399221117d065e0cc8197071545a68ff8b0aa0e701ac9af504d97124efc5d64f8ba4462e12788d44107111a561cf8b0680d71a547c5806a95372a6c3fe4c65829a536a563c63525b105ae0ca816b20e51a560358695209a50846328ac710d1319682693f300d61a547888c6522d150f678a9368a8671d4c5aa5421a09a01acac594691e2150463d187a51185501e58883bb15ed4ff63c183ea9a6726446998388a7e701ac34a904d27cb512c78853498fc621a2826c88100d53ee63799348907f075c41f4d7b84c2081c3ca46a5926602b2035d04d00d63a343528d7b10f6413206fcfb901bd43a60af90e8a7971bcc3b187409fe73fcc5cd4c65837206d40b08c64a2d300648b453c9829a07c41f853c39106535a9d1c20704c14d2e1288278a6871bfc53d530385c60b12933c6f3268549862348b4ca4472dd427f8ba8a09b01ac8268568a42b2e045ab8b7f234f1d3445f51718de6499a8b3cff51669440e5a3846916b541360358ef2a0271c847c8c23700e5081610282429e971bec3b68c209e1319146fb4ec1967e26c45944d5d97361d4c5b64c7d95062dc45f0c75917492f0e20b893895b70c6c6ae4a318dc226c24cfc4d502621342426d2b1103520ae19782ec82c3058431947f393fe509a28bcabd22062ae228ace2b169114065d58cf1176512ee97a8bc316710fa61cd83a715e5031e0638eac82c708dc14a41618b3e13bc87440c9933e206a048cbb90dc22eaa047c6fd0dfe0242035c6a501924d3c352806b02c2194c5f08c7d07d2057c8098c8e80d71a940b080c90a2e1f1c014806b0a2a023c0b186f513ea39ccad58d650e421e5478290070a022b6a047c097006e4aa432d8f910b761ffc17082e905ce2fbc6dd808e82c7145403580c90a2e00a40b087c70d4a1fcc95484bb1f2202642ad816301261e5c70d80ef15b652c228ac06b0192145c01481610f8e1a944268ec10a2a20ac29684bb03723192415c7c717c2156c9548f090b3220aa25dc1610d4a1f1c76080c9097628c201bd223006d213637a89f51fda1c843ca87ff15b60ca450e47f3a44651e43f944bb8a2a0c24a3c8f4b0cb64cb2035c0c90a2e00a40b086a50f8e56c4035807124ca21342dd87ff102a0ba4173832f10e2368c25d4faba436340438f40378c5200dc3164ea1842616226c9d4df07e134fe40883ec99d73fb43ff49fb95061d4c3aa86f5190e2c4a415c79705c21ffa0b0c6a501920584329917082c31a94064934f0a2e20ac82680c90d4a00a44fd92a90cb605849ca49fb8192364a415c6a501924d3c415834b102e27ec32d92a90d4a032428b802902c248145e28d5e90571a94064934f1056145c4fd865b25521a94064884c90571a94064934f0a2e27ec32d92a90c6a1a9406480291a7e2f0c0b08dbf10562854666881b150655620b0d37902c24cbc750482b90561e746758b5c9a7f27ec32e945c909b12340148883066221bc3e98faa82c3058442693e50c66165c3ff82e105d24852675c8431af2459c9f14c2f97b22cea541c74d0ea62dba4fdc0c90d4a364a39fc073109e0bac390435f81ea0dfa118c4d329da135a0f5c2311a7d032606486fb15061a949a587d71fca3a4c98140c98d4a032437987cd0ec63b0469e91a713f1032635287cd1d82032404a91a70ed60d7a064c6a5185e1f347608ceb0cb627ec44180c903d64c0c2dd873f24c107ae35281ea8e7f196c9d186fd0e7e158478453a39d820dac32f86a50e9214a4a7190e899d730bc3e68ec10d4a18a484a8f4a985f1f343528527182242b498140c98d4a336463e94b5019206cc2958529185e012467593cb1d81469e04b91a6a7231bf437f808e86bf025c0da90e90c66008c37e84ef06bd2f665a8941f16c9007637e8bd900394e0e379850b26f2205c1a980469ca3075c72853538eb21d6c5895341885a3072996c5bb0ffd4a9612e9336a4d74d5c2ed4ceb99d61584874806f20c927b640b876527b60d4c4f65253839a12b291dc34b2382110c1718410a34f21c40da90e90c6613bc6b141eb8fc207aa69cc87b1f3527b669c804683d310b44f6418783d2061c952519587922f14834c0131049342e8ac8a15143224cc45b8d0b07e93c8684a8796999f0e2c667931e9d7f532c5a54d0b885a0d8267cc3cd1cd130863ed91a68d571c8438f823d00e2143a22fc7db0f35058e3198629030a058a185ce8d093a308435584952b1646549a5845f10e64f6c0af84950d560254185834b0c5a3afc83495f098431274746876910f6079c68587cd0155149e249926a893b3a342938c210dfa1bfc37d849d02be06f491d4bdf866a1ffa24ece8d0ed212744d9c895103d127698e849d1d1a1da461086fb0dfe1bf440a85271366058492980990fa226fc5ef8f210e8e0dac67c4f218bce033c1b8882497bf32347908bdea63b313474652d19bba363a729ce530f114ade499921ea4a7127c1854cf9861a)) (q (ReplayFast.packedGroup 6 0x54fa722c6f5108e1c7c49dc57f1a6d09b65ac826d162d22262fd8b4082ff2224423866b0cae212475482e905ca57243e4817f0f32157c0108023127505fe44488470cd6195c4248ea905d20b94ae487c90f8a1f2cae9801b0e061c0490d94a70e021c0c7568a0d24ee39140ec817f035a4372ae9c8890fd2207aae4c7970f2a200427985b70abd14566ee89830dbe1452ae1c55710d616a443651918132127a7d6cc6912ca464243fc87f1d133eb47ef801b09223a22ae0c6831c954f9634d93e4a0df0d941b0817905be41baaddc3a504a202222c7ccff0f7a163c39d55b1902220343aa8ddb10aa51824f8c83713e12f3e37a8bceab4315b430e5599875a0b62acbc7b11cd9555e3d8879699570ccc441876b195554ae44888509f9b21647e691e6a5a70cec96954f992d6283c6bc53eb88e60e5419c8fba83bf03cc0ef81348037006c9f55339a2a617826afc5a51abd2a5e54b85e0a3532c24823cc4b208e2e822bdc57b0afe1b5a022c10d021648ac02250918e824ce484845e78bce06ec80650ef9c5a43bc8064faf882a38c207cc34d1ad24c9407c4a3b87924fcc07a8eef027204f44458a3a9a4f1bcc8d48fae8ceb15fc1be94510bb219d20f2cf391ee6349c9e041898da21b640c481e49943328440d44ed831e1c042765479831e1c0439284ed8afe13ac2768072a62b22547c452f984be5682814cad100d62bb2799c5df0bc2143433c4eefa7e646545e291ff0afe19e26bdc511152f15fc2ef408f989a1da40478a97192a2e8a54bc08f152e33947994a97a1ce0f240478ce5161505760368678811f439c1e394e910520f241c98acb189a00643b48c5302ba023c54b8a5515322b545ad8b9916322bfc5b68b8b08e635ec025875d142a283c50c89151bba31a445b93151a42331433f868d0bd603fc1c7824d0f4e2f4c23c843111452a5e00c90e702ba0f2454b8dbb8df6300a54bca9725f22a5c3ce860116e52a5e580860116dd023e1a5882918064df437e808f143e32744218415152e570c6dd408f98061bec1a5937d1052550c37e885b10b219fc3d89479011e03bcae1955729f1057687383c707920e4c5658c4d00321da462995970c12057477790292a413bbe56580190ed2314c31590390df61f14777952aa053214c7e88829205105765cc8b4702ba2bfaacbc85321ce1da46298fd110520f241c98acb189a565c8158b47205332748145597ab2e2bdc57e8af50d0647caacbc60116aa53145a040ab97821a0c5ca4093a0721f1493a8792811f1bfc9c8808f012602aaac5cf5517812b2e3b48c71159555f66348d42aaef1bf4abb4acb8c6a53a43b48a0b230e177c077937d1d592a5e54b8acaaaef13a48d5553f910e2142a74d4e90ed251d4a2f552b8ed240e437d8f2d1c8201220aec34116b60e7c6bd91f3281a28542c98ddd238a3bfc0ae54e98ed23134a3a94afa0ee2df26bdd02b0f3a2e7437d87c5149e35ec3a14c8b910e322a8aec18522b9519e208840b036a46d27e8cfd128ce52ba994cb8d172a4b463ce8b90a1e72ddc27f8baaa0c711cc5ac4019803208cc82440198de61da400c90632bba3eba831d0f300311d165b2863f16ad043ea338f70808f026419a40198ed21bcc0238d3d021e1d1400c8f47060e1ffc3fe88931fd91d163799577012a0982087c7690de6011c3a187450fa24c140878c990ed2418c87350f38de61da438f87d1190e13a41308744a0c7461c37990491a7a08cc1b9804720c600643e88ceb860e33aa831c10f21e617aa7f4c69b0da13db68a98d01012e25426c2c3391b093d368c18fe908193cd641488430ada05bc9574c939a4211cc9688a2087f320a48ac83f90cfe17ac07f8f35280a18d42ef80d12a6654ac649953e9e6b418c50a43f990520fe406885df0c6a34a2061c0c30bbe17842bf8511004213a47b6811101f306ec2f440c39e6a19fc2f485eb01864ca407c84e900de144279ac825079a0e4ca6b95971e6a2f045d08b0916762d940e784732afa12b279acf4d125e31a479a8825079a45acac54f4d904a0f34a748af716b620941e68f4ca9d3535c412839301a253a4abe921ea9d32caca748af2ab2f03444b0895d126631a4aaf9597167645ac5945597867203444b0893306c655f4ac5caf72b032d543008b5aaafb10b49e8555f96ce2cf491a8bc087f345649e0953327823ce451089332a7e51dc1fc553fa2b20fd41b1842d08462cfaa99c95d18d225846ee8f3913b657fa076c0ed1d59418e6ee952a9b0b105c8318d84aa574564aff550f937e127aa7fc1bb12a153b65988b5b08e6363a82dc35120b552dea5b8072a9d3180459854dfa97a454ca6f94e3812e06ec9a654df92a204442ef80210cde1442a6bc7752997221c40f54bd8bc24ca406180212a1152ee5da825100c552d628e851f17a9045e19c89c113922f9448c8c7b00c609dc08b8364a2d32e8c3019168a96340145ca8ba10c6e2e1a8e1c889238542a68a490a8a9571bbc4c84fbb885a3eea410c76d104111e625584ad063a11e2a3fc81509e951a635685e8807300e4039544da5c64cfc0394e1787660cfc70b544b842627dc36e8714a89318045d15421831e177a9f9c0f707924a9c09e53bf8b7a2e5a63fc45118fd4c8e08593229fc3201c6ccccd51d19201e1e68807078e0f446cc4807878e2cf45c4833907a2) (ReplayFast.packedGroup 6 0x20444068fa911862b4c1258fa2a41b48345bd5659971e16f45c0565796d616f45b45655971a16f45bf5653962e16f458a565195f616f457e55c9a5b65416a82955d110e34c44118b1f0cfe17ac2f481290bbe1784337911aaa0b221ca6587692aba4b74a6f50dd8cce437487c5377a6ee2e2258fcd9529961da43ba874b2aba221c22a8b1f16662c6c5ae8b8d174a2eb412894a9106611cc7ed8ba71bba211c51088491a86217c5cc87b11d5219ac660c2e505d2572258fc8872aba532c3ba876908aa272c58f8b3516be2c745da910b19822d2a5e4c473257a363c41188a707a6239c5e4510ba9961da495f8ca3173617cc5c04b1f910e5574a6587750ed211544e5883d2ca2594c58f8a89158a2c441288397021e2cfc0d18ca322152c7e22a96512ca61b7ca658775072a1da422a955d107a2c7c59296091d3e328c826954a963f0ce422a8d9529961dd43a584731b1e2fcc07f8b171066595495f8b0f02fe2c7ca0b8a211baa54142f656559b2a532c3ba8b171066002472c8b0f0b7a328c58a5653910e5574a6587750ed2272c5868b291d3e2c9c95f8ca3166217cc59656518dbe532c3b484551b2a1dd43a589411bba305c5109651167a2cbc594951f1a8649740bf8b30aca3221caae94cb0e961dd43b4845513965944b26c941182e22cc49e89c30dbe2c44128927904420e5cb268276aca3377451084551b2a532c3ba874b2c9e2c5c59284731066350c42f87b3163205fc58f564f9282305c459893d13861b7c128927904424d9cb26c53118b5272e5b78b2b16262d545b88b79067208841cb8251237e272c49e52d396de2cac5a08b1316aa4b4c5b84d95a9961da44438d951d19328e4438ca31091592e5b58afd0bf62deab24cb2f0b7a2cb2b23c097012a1f92b22cb5908da2d129c8cb0f0eba2d02067c0cf1d5949de93b9390ac87124426a420d830a3e64206820d058959065a9833b16794b7e96f8b4d10762e429dfd3bf1711505e23e94168a2b456449985151d7d24ee49d88469a930c546a4563f83c6226426c563d8d8e5112b1dcb1f0f3a2c6a72ec3f31cba1872b1cc14507d9375e6eb8ddaac6f14a47dc563588fa37828f2d1e50c2d58ce2848072ac373774b0d4caf9d5232ba33ac675109d1ebe4f087ae81d703ac75656319ace4092b16c69f2c5955ee58a939d2af558be37a8fc4979f15fc5e7562d8d42006a72ec98d12992b9e72e89bf041a2b9ab15c60516f158a65d683538dea43dc68c871f06a6142c75656278f921f2c00d5271a4e216128c8c097232158961a58410ac470d048c28f709abf1e542d1879894031f645004c0b9abe0d2c15f89bf08160c5c56b962306fa0de404c834b21ee205c2f6823f0e02302c038855f1edd588e1a589bf018a3b5c87b8eac9abf357c1a5962518560b041be88170e023ab4a5280c5081a588c24d801aac47025cb11849eac4b102c208961d036a2b5c00d96238d5a17aa6afc34b1e4e10ec1e18c2b06f2102c80084110912006c062818115ae05942f68ef91abd396672c8d20ac4321a44358e9b037a006ab0fd1f706e22a5aa10c57f0bc141a6079942099474b1c4438ca29eab18d48348f5486bb27144cd8983187a0d742eb561d8822102c0da849e99ab0f4466a561b9442350a7e7cfcf1715586624a84930035585e3ef95d8a89351245855615830a01cab09d3010bbe425c0765611a59610326f2c3391bc9583e76b8eacac132ed45b38b251d3e2d4a391c50b0e4536a61608da888ff1efc23f8858934722644d150038dd2400ab00c491091e006a7eccfd91779555637e8529296f17a434c85e78bda179c2f45301a51e4c02a47c7210e3e08ec2868072a2af03dc33485de81f31bcc6e28e4101f13cee79d948e84b738b480640f981f2096a8a7d14f160e455c5c2520d8d062df2845cb6d0d062de283acbad17321a0c5c650018916102a3edc7d90fb6006a331c48b0035096e1a693250bd9053e1df8f6125c652da024c7c50ed601243fd80930df649143c940498ed61f1437d87950f2645543a0825b09de01240a780712aaa2bba0a7c76b20ea1bec3e287950f2645543a0825b1c22400400d814f012601cc197908b0ffd053e277804900de01b40a7927515de198c906862d06a6129283ac09311361fe63b583330d92024c3e286fb0ffe3e9c3a046c98f8a1ffc2ba8dce81271dac3e296090d92024c2dc87fe81275824364876b0df6384404946cb82a618c2049c7c50ffe1b2c36285b7003600dc37d80928d931fe483a86c906521dac3e286fb0f26400478f801aa0eb1f1437d876b0e860cbc3e286fb2c0201cc194825b0f2615e483a86d2ac030cbc3b587c50df601bcb0796010f25583e194876b0df6582e69e801aac131dac3e296090652582c272801aac1b16e43fd560bac120cbc3b587c50df61e4c3fd85752c03580481c56098ed6581e3e287fcac0b4b2c24584d4ac0349c493a55fd970a18fc5c955f78fa21f3c00d55f5961a3ddc1288ea4a2ab1bec8aa55f38ed60982709cbbd1c262efa8cec885233957c6440869b10dd57be2ff8b5aabdb3a9c42855eb83fe0982af4c5ff16a93e562bf818f0cf1306673b8c192b75297e10d800b14be0d840bc8f94abc3259450755d98d5e1ab400d55d3807a00fc031430390ae0c0c42d4cbf879632faa9fc91d11420524a6d50dd86e2))) (q (q (ReplayFast.packedGroup 6 0x333a6bfd39b1afd4be603592f89d9b01ac76651698eba593a75dc831282d3ab68b48bbe9b0b0e546c24dcf804655da23fc83508fd30663aa8c188faf1a5c75d4211869a08421c3c06b070d056e3eb8dce81df03bc756415582aa3ab207ec15b1d5903960728eac81d303a475640cb81963ab2062c0c51d5902be0578eac8043008407e41658042059200fc01f02c9044600f8110aae72bec57e8e311611557658b863f1629552e3a28b58aa3350fc68c4f1d9e3a2f02a88cb590b7a2d5a7b4cf690bd15416aec94dfab12006aa65cba116ca073c58454af8cd2584aa20c46925ad2abe5578af707462c42108c23304213906720960ea6db4db45c05271a6d249c20abc1571d59504ea5180eb06f14fd6ab98f2b16a126f62ec89bd25513d3e34d8f4ea7c303fc03153778d3617a29a4c0510d9f1b3c6985325a8f64aa297fc3390dbe0e5c3a88f92a5b31d441288913127a273450f82751a8a093c2c794f2a21309441cb875122114b4e0a388c0a58724a42044e1f873a387a937d2d91fb543d61ce833921e9495650f885aa327020404187c0a1eb08847c64bf9867208844b58bf89c3f10b419c8e1e8217042c97f46cf879247fc51d86cf1c2933de67b83609f1b0b642168f169e2334f4a2385290bcd36666bc8de327d5349e01185291a4d27e60de89f89a1703d48cb4ca79f1e4894a5e4c71a6ea369251bc6530d22360c63890f48fdf0e6457f449dabee1d1a1facb2908e62cf2121c24323d233543b6806b01861a4432990f48487090c1e88d988533043451b42439d7201ac24e8e8d24aa3f443b6817f009e0a6418d82430726312c9f08f8d143222dc1fa91e7194d0a66027829900d6127492a8e8d22b21db40bf829b052e0e4c1098c4b27c23e3450a8d0b1266464a14cc06b093a3a3492a8fd122b21db40bf87ee848701ac24e8e8d24aa3f448ac876d02fe090c14c87ef848e312c9f08f8d142a28646ee88b71e220fd2121c32f1d1a49543b6824304fa1bfc93787ef104d49568f48e8c869f0d341a74fe180d63f826b1c5291ac547b60c582eb06ea116a885d10b0bb5437686e806b02fe4eea885c50d259143760bf87de99d321b46749349092a006a3efcf3f0fbe2ee283bc411137e0b127d1d2c3108d3c263e38eb18d3621a2723c3391c7b0ea48f64df7931e391a6e8c47d1d6136562fd8b2a994f504c5ab4a43903e290c4114ca38d5a4952645ca9f1bed1f7e41b8b948fbb1f743ef801a922f2bf45c78b7b16d62cbc48b8b1698ff517ca5749cba7ea510459448b98d06152a1a7c34f264a46aa443cb651e562d5c7848b5a88ab0024587417f98fe541463f89cb117205fca6587750e9655744438b7f16d22c545ab84551a622e24596964f2b0531fea1488b8939722e44438f8902fe532c3b49505170122e64e594cb0ed2221c45c817f17022c0c5b8882321ba18045cd49cb9172221c96e89ca963f11f4b1149cb9172322c0bf8c7f1b2a532c3ba955d16fe2dec58a8afb16864e7436f83a31076588c22a9376917305fc63f8d9529961da43ba874b139622e46518b6916f62c545c08afb165a4f3c9ce86df075e012c19c82771226264422a883320d522e60bf94cb0ed2557445c94df170122e68ac89cb02fe31fc6ca94cb0eea1d2c36f8b1f16d22dec58a8afb165a2d0c9e7939d075e012c41d88b8963f532c3b4955d29bd272e0bf94cb0ed25574a6f8b7e82ff05fc50689ca833b067458949cb82fe17244438f8920ed145628a8b7092ef11a4b11417f88aa17244e5907729961dd40bf8b1316aa272c57c83b51b2a2dac5bc88330ed22dc4aae8b6f0dbe31fc95f8b412a2225da4e5d4cb1b2a05fc5b58b7910661da4aae877518fe221c58f8c8b13952c7e69892d282ff05fc9248b1f1793172483b4b1f82fe221c69848d78bf62bf228ac5fb160506762fd8af082ff5574a65874b0eea1da46ca8ca7163e31fc443883d02fe297459a8ba515422d7c58e8bb52a720ce427f910b044220cc34695190a2a3afc20b894b125e31bc1f68be50dc605245e4417fa9961dd43a5955d107a05fc5ae8a89158a2c4459484ff04a20e5cb26810f034505feaae94cb0e961dd43b48d95194e2c7c33f8c7f110e05fc599908d163641d45d6839704a24afc4198473295214545a48823174e252c20b962307a60fac36e829f0f2a1fa4b1381d91c7905fe36f94cb18fe1dd4af3817f167a2c34419868308e609445989623257e2c9a0bfd4cb0eea579c36f84ff0ed231fc3a5955d107a0ce47d18a3915722c94419868b0d0611cc40989851632250c4a792bf0712546420b819d02fe374428e854511ad3e8e19c95e704a2593c74f91bf2a95329e5c68b17171e2e5c5ac8b2f067209447d14c7f9b2a532c3b487750e96557444388112b9211549df96532caa595cb2c8c7f0b7a094465394291a622d64b248fa3873a593c8df4ca798fe16f46ca95c92c9531fea6587691b2a5724b2c96572aba595422a87750e96221c6538b5718fe31249e74ca796f6594c9df88112af63e8cb278b7d2492592263fd5c929961dd43b48d952cb24e7452696572ca61d2c4438f892ca20e8c02582771226329c63f96489f47586cabd4ca79b2a57245bd8a91159a532c3ba96532aba595411083af0ed25964b2b8811101a1d2c41e89c319b61c541b0836509fa0b7c06c8ca71686) (ReplayFast.packedGroup 6 0x8843b48f3d26565982b33d66306ae1acc0358008accb598c1ab86b30011598e79e8f8f2cc31804b01565599c221ec00455718be63cf266bccd70ed2326a66bd571233620f4b2a938926563ae4b1d8c25174a22545d3908d04a2207ca5e874b22a639dc07f8cd6acab4cac61d869b0bd252f47b6911b0cca177aab8d32b27d146363a5918d25614cae40c932b07a25982995d63b174a094441e9395174a2b6452c8a9d174e4cac66d966307260f3c1e883c916ba4f8cb1d8d4f1faa423455b8363278e355c10b80d1271201ac994965515a650442f085df02d215fc88d93770cf14cae41e93952cc6273449e8ba51d0a0f3c1e883c916ba353cab88fd50f624cac7ed887b1bf9598e41e93952cc3439c41e8823104a21ec44a874b0eea4f1c9c451b386624a3a272c3c125c603c48d984d285772264afb84e50575596e44c883d2cb6207c9ca565b9132596c29582bb2cae3cf42f5810d2cbf1814b01565d89224c22b2dc5e92caf226434c869d057757dc15d801aac9f17ec76854ab868652aab26d603107a59346c19394ac9b580c0858f3d0a5214ac2f585f90bfe3b445cc869d2bee006c915832901d21ff436085de84b717fc8c5410b8bda17a4086810b04b50116294852b00890a8e1518d8cab0f268c5d387a90cc1268e3d2879d09e116ae44c85b70b561a4c89b854d134546de44c9587236d268e039936913453096612963b2c9a0e949ca564dac9e4c54b264c25ac9e0e4c591965716760ec46129394acaf2c8cb27964d074a4e5444a8d30ac9f593c591839d16c9593eb1d964f073a2d72b27d63b0f3a0e745b0564dac9a2c8c1d18b08ac9b58ec1d19602ac87226497184d309a20784af5c33100e55746b16886e814f220c3e680a6aa4745c46a495eaaa4354840d9801eaa4353f40d98164a9d7076cb214d9799fe1ef46cb54af964e22245a7915929d5516e10d8714a7230e6c19c8d44a71f1ef46304ef586720e6c21a8ef519412a6e8aa8a9b15dd436e23995989f8f1a3423b885a98e7078c44c8cbe959710b471849db842633da444cacb111229045608a850ed205fc5a89521167e31cc00c8cdd164e32544ed8b5315ea37647238b0e98e705fc5a8888918e6023c5934c73aa4222246398af516922cfc0bf961b16a22b2c70f938e98e7222462689db968e276c2fb8b4293b7276ca908fc71111276ea6b95d128b62c9c5a8961b111231cc3b29521167e2b2c4ed4c73aa422cfca2d8b2715962224639876d21b62d44b0d939113b721f45a98d2913b637e29c8cc73111259345a350dba9ae31ce5a494af28b6548486d83d3272231cca915391aa422cfca578af528b62c9c5a8964f142a29045608a8516824e448b0564faa422cfca2d8b27159622245a891bb19ca2d4aae8d4af2a45548673f8888a95f4c544448cd51f8f2c3ca2d8b27072e45645658b3f02fe2d44b0d8e1f119a33dc7e38b48a8b72224a2d8cd52691516e4448c4d2a455166a47823b046652ba9c7ccd5161d419679680ee959722246268b4702fe2d4431d8b4500d62d4c8328b4311122b2c59387690c6a29045608a85103e177c44a80d127d62cfa941c4eb0bb5420e0ff823ca0cb51644448c4d168d33e60f0906493672fcc4078dda911326cc66e8888936726cc9c74cdd8ede312a4d9c8890ede325466e89b3164e33e444993492a4533e66718888936705fc5a888890ede2d2c66e8b0f04a226cc5a98a4115822a1459f8fd121513376444877329ae2d4464a83f916a529de37b80ee911329dc4448cdd10f657445358a4299bb29dc67c888894ef222453b935f168d29de587888900d62d145a48a77167e05fc43d8b512c3618eca908d311c3e2c9a53bc88922de548251bc4f7297922265a4817f16a22d4c4448b4b07f22c3c3a88a3687f305fc7c792251d721dd44e58c4b07f128de51b8b4511122d2c5a98b4904a229dc33f86830bd217ac5a3851901fe224c6778823139a274c1c992ff12862c9c1c7919b1fa129de5a58251111205fcb0d8b53169229dc07f85ed0a3233bc4e68c1725fe288c5938e831e7129de5a5817f2c3609445a0826914ee22547c48cdd10462bd48ac90db0726012c0324a77969609445a98b3f1fa23ce41ce93a8946f22245a48b53169628dc587875104a24d3c33f86a30d4e4a0c9c08b4d14ee526447e92a8946f05fc5a88b531f1e489475c8775139628dc1fc4889a1062bd44448b42a1073a348418b5316862d142de8b49262a516c59f8b4b0dbe29045608a8502fe224c5a88d3128622c9a841cb4116862d245a5964f0bf62bd40bf8b5110f63254411877507260f245878b27119a4564841564f96862d048b785fb15e91cc64078731071959365a085ff169e1acc66a9522a7cf086c4049174a1e3586c87892dfa7ce4b7ab0dcb5127ea01ac54f50f1a1e22d4c43b8cc0a1e322348788f72998301ac3e388471d5219ac6608848ac27164c17b88caac1f35ac63b904910a208dc75440c1a4821e8c6be80c11eb22162ac4c7bf2af523063d3809d118155ee23a8858a7cf01ac9f35577867e035c1b248099012203440888b0a82f58b4436539b8342069ca125313a51e176a892d125193d43e687c866701e6425c98081eb01d149be0dd93129e57177c84b80e888f30ed423c4d299e5634a2854c39524dd000e00190a8822f0e8c08b4ccf8672)) (q (ReplayFast.packedGroup 6 0x158644087fd0ff60c6c2db8f652c424eb2093c01d2a820e844149543024e38342b04127824e288466685619e7a0074aa088bf0e960e843ac86051ff6580cb1d810b008a59322a6c3210961049e00e95432a8220f44148d21198a59948c583a12ce2049cac3868d00ce06949948ccf1faa3cf42fc86051da24ed4b014127803a55044148d210cfe0bbc0938f3c84b74ed49944127acca462c09390ad0035007600e8564824f1814b01869d1fd5007600e965a820b1b64066c1db11321fc42dc960480ff1a84b2e401d907a1ca4b38874b0ed658ec6128561103627fc50289fd193a336c4598c6917ca041403f806b00264e249bf87cf019a19fc2a68ae1174e189cafb801b003a160c9d585ab2b0e59cc8c58ef5024e3f54295825a8c4f15345d38ae1019a20f43a5876b2c76309479e881b140a22cc4fe8c6917ca01fc035937f27121f3c08289ff19b620643949671032659cc23e93ad0c4e3f54aa88339086a0884ac383650d0e17e4068918b22323b422a6c0cd0cfe20f43a5876b2c76309440d8a05116627f46348be500fe01ac9bf93890f9e04144ff8cdb199a2064b38879d0a9a064c35795870d0e1ee48c593d71132076c3eb89890c4e134c08683d88d5f20f4035938926fe3bd47ea8627275a11f41a084272251189e0af8bdc8a9b033433f883d0e961dacb1d8c250ac2206c50288b313fa31a45f2807f00d64dfc9c487cf002604144ff8cdb193a59c4afb801b003a160c9d585ab2b0e462c77a8e490a563f549d6825b88760d2c206920126364fda066c83d0e961dacb1d8c250ac2206c50288b313fa31a45f2807f00d64dfc9c487cf002604144ff8cdb2ce2286c42d90ed090a4eb406687a50f3a1ee427881691dea3f5421d834b17ba102c0af8c2b003600749fb86ff0c4e01cc2da854d2ad21602066c83d00fe01ac9c4937f0e961dacb1d8c250ac2206c4fe8c6910b6121450d8a0511662f943e78729154a2b84066801b0b0635d2066c07f107a01ac9c4874b0ed6309479e8561103627f463490ed275a4dfc50d87b1020a206404b815f17ba554420a840d240217fc40a943f0e92462c2779211019901fe082883d0ac2096c00d807f27121abc984407f94e2158412d801b032620f499487df0e961dac6128f3d103627f463489ff131e336c40c87292ce20c0c50d90ed275a393cac3807900fe18143dc960314c22e9c3d485f911863b44aa28fd52aa20ce452f884115a645ea727c0530c8632840b7861b0c32138c2c6877d0a922a947df4a718ac2096c00d8193107a4ca43ef81050e961dacb1d8c25103627f45f28c69140a22ccb38867f26124e24341868b231622640ed87cf2b0e190c650841509aa1fdc36c47cfa39a120c1a08f29275a1eec538425b84b61596b32918a84b71f3c2c1883d26521f7c082874b0ed630942b0881b13fa31a44ff898f2ce22264ae8938904b60c0c42d84852b0e190c650816f0c3614ec8e3425b8b6e19fc72791c70aca15e436841058e961dac41e8c250ac2206c4fe8c6908ce0414053848b27124dfcafb801b10b619fcb1c879d04b641d444c85b71c9e471c4008565098615e436b425b8e961dac41e8c251e7a158440d8105014e4dfc9c4848b003627f463495f708ce216c33f801304b616ae2db85ab0b3e46dab1cc74b0ed658ec41e8c250ac2206c4fe8c69020a029c9c4937f091657dc00d846710b64eac7948be5140a22cc3948ae114e259ca9d5c83d0d1a3bf4994918b0a5616aa538cf3d239a093417b833904f23f5402596032a8a4412082c4670e961dacb1d883d184a158440d89fd17ca31a44ff89490e524b7c9d6834127562a9457081051ee209345389219271129c65d387a908ce59c441e806b09224ca400d85830cc2109cb1c4105974e1ea453093ad25be119c41e96710326128403593291036051c041834113fe27f44a4898f17ca0fb41f98f710716210421381f5020a069430d861909c629c29d5c83d275a0d0496f84672ce24eac9c4806b09224ca400d8583103627fc4fe96751292263c5f2814707160fb41f981a510821e1430d56758f3a2b6452c8a9d0f4a0d044ff89fd129238ec5f28f71049a09244d18f97084e0fb29d5c34108ce214c40d84a113fa33340c98c6917ca44a466291cd084e268a2b0c83d0ed630943a587292ce20bbc2b084670912123c96f9389103627f46668c6917ca33149d683411a8a561c0298427225259ca2b0c83d275615849c453ab8fa23cf4af8825a8ac30cac04c883d0ed630943a58829103627f46348be527563bf424293912316216c7ea8899292219fc34685b91c9e4ca497185612cea13529d5cf3d2756096ab39caa524314eae41e876b184a1d2c40d89ff19b620a41778f3d2ce252442dc93ab2b0e3bd47ea96430782597a9d5d4910b72226441e876b184a1d2c40d89fd18d220a4429832b01323cf4662967308fa215433f868b1c9e4ca42b093ab117659d63668628a7574eac9eb56739132206c4fe8c6910520cac8768a1b0c0a1ee4b018b4d03c622eab38c7a70f462e9ab37c5ff272959b634c869d003559ae0ec813aacd357dc1b58746accf31349ca41278f3a1e9c5528ae114c2049c5a64be195062f82b32c5ff1e79489e4419226acc71ff478c87e4acc3598464a9664acc3598cb1d833b08460f7496f883d184a599c994863b19ee) (q (ReplayFast.packedGroup 6 0x4e542fc8ed10c0a580c2ff918b12c64dfc9c481df2a8233b44fe8ccd146e31a403a807b08ee566442d8fd50d1a096a51bc59d03be550441e821f272a258c9bf938913fa31a4ac4801d17c23a145028c17271e56144ff8c9d2ce2561c02984311086190c32489b52bb5258e4b1918b13df1a6c44091ad0bd1258e41e821f2cdd1f5e2bf92048ac311dc4f7421f83be550441e90dd0ac24ca43eb9603073e087c7ea842d0672258c2de8ed11886290c538887b2711258e7ea833903be5504216960321ba0074742812713063b4450a8c431af1087e41e81df2a821f5cb01839f0ac24ca486e859d244a58ec4b18c43146e204410f843114e24e240f388891d3e11a40a2909e94e3077caa190b7108528de41e87d712c6310c2ce963b04a2077caa09603073e437400e8e85174e28dc21881c914e2079c9c4954318a7484c4214c43803a309631a8ae18bbe176c7b6915329fe17a210fc7d72c0658ec025801d1a9e20f40ef9541073e1584994859d1d0a20442e185c5043e4e240f3888908d2381c96b851926ee462a10fc59d2c7609440ef9541003a59c49e391bf0f3a25045528ae11166087c13b4ba7907a1674b1d825103be55043eb9603073e158499490dd003a3a14b388a37174e1ea453881e7271228bcaa187bf0f7a1984346810327523482538d0dd11124984b114a37803a353cb1d883d0ac24ca40ef95410b3a3a14676879d153a2b649e3938903ce22249888e9f083a0d047038ddd26ea3f4a0f3c87b03ce328ca8249638fae593cb0147d78fae3f549128d312692224c76885f323151f5e2ce801d26561d3c0ef95411d0a1f5c27b84ff0e263b4455b8ca70bc224d4b1d80d11166310c29891088faf077caa0842d0b3a0074995874f1d0a31bc1108f8f2c751abe44988228ac3007474689630bb64aa416587d70d5e462c0ef9541107a01ac9c4859d21ba33b4b3895430ac23cbc45e8859142a2a9457087bf2b1d258e00e8e8d0fae462c41e806b2712077caa0859d21ba1abc6e38ced2ce2004c41283932a86158445e885912c22a9457087bf0d86258a3ebd53d18951abe5108561803a3a34035856114b6030a2b0c1df107a01ac9c495431baa37742ce801d1d0a58ec612825124f238041c740c38eea48947c780c283bf3cf43578fd5107a077c9ca8561112a43742ce801d1d0a33b4b388eb92c7630946a782510672207c7c49603297a012c0099153265203fc0318065127a088466d899120062a7456c8ef70b8a4262357c83d03be3a0c9ca45619da21584ab8918a8ac328dc41e81df272a335c3ce8ed1003a3a34994863f112a158479e4565907a077c9ca8895003a15949c487d71da23a3499486830c7e462c66b879d1e7a158435747d7907a15949c481df272a4374251859d14e2462c66b879d0f523ae4552963b184a1f5c61dc33904424bfc96c4a71907a077c9ca85652712225400e868326523e2440f80130f9f3a0ca5e45658cfe20f40ef9395112a101c444856514e21f3c8c596611c463f523e7c83d03be1f3c9ca4a718aca28deb018ed10bf63cf22b2c83d03be45bc9ca41df83be15921c1c383132126763d2854b117a45cc6d241df9e7a077cb2f48678c863c022cec01d2615077e44c801d107a078c51b8ed103be271c88f8f3d00e20cc431a865317c21f7c2ce899d1d86105497188671941267600e8f3d17c2206441e8c250eee32843fe9663082a0c5c26a459d907a28dc768889903be447c32987df003a3cf45f093650b6e18d44e3833103c636ac00d849129d632fc20a8c251941077e0f18899103200740ef962d0656123c65f899c83bf007444c81e30b3a19fc51b8ed1103220f49c4937f14e2309450d87b103be1b6c89b928e83bf22642dc85b70eee01443fe8331065601cc00d81bb03bd29c69bf883d2712007444c81e30b3a19fc1998cbf25723b0c23381bd10b6006c5108e91199a16e440d92e310cf0e6c7ea459d8e964ac48c68cbf1d6a167418b88670fc928de2fc8f3c938f4a3c88f499d8faa1ddc3fe49898b6e489a3f8ccbb12811f5e8cd8fd48f9f3ae4b1d883d003a335c3ce8baf04a23094b018c3b1e7a3f540258221146e0b5a2b0cbaf0e9e13fc1e785bd1e8601448ad80d10bae26744e38d31273d049e19c8cad179900760939541107a007473f9394824f20f409387cd27121ec400e939521ba11cc42c85611faa10b48f78c372c763354b014561907a00740479394824f20f400e939521ba049c9c487cf112a224caa0918b0fae4ca431d8d43143e32746bc85608faf20f400e93950ed21f3c44a87d7104a090c04783d28faf20f400e93950f9e224c8c5812727122254aa195410ed2437466a88252c760f247ea800923de22246a1885b265219fc6b185e927b64fdc0b047cf907a007467093948d5f17ecb014561811e3f52093c83d003a4e543b4806b10f64ca43fd8127231618ac44496611faa34e469785612c0518ae43d8ce90b3658822b0c393107a00749ca87692cc23f5462994412a81049e41e9667003b20f400e95412cca462c09393890f9a1a849d68469003a5504b32918b107a049c9c487cd0d424eb420e834100d64ca43ef83a10ac225844af8ddd199a32744a488bf0c560fb43a5860f1a651586aa0918b0d424eb41d085610e96206c4fe8be523962afa350c8810c4f3a6c2d5d62d10d1) (ReplayFast.packedGroup 6 0x2de2107c41d19410096035820f176a26f41dc8bc10cae1974603802523aa389c9ed8e8d047608dc40a86f7177e2cf4592833928c2506c23393f7230526f603580291dd60b5a1dcc20f00d64e2c37c83b905ae3a34954865b0ca6376411b832f009e0a5c1338099062a4cb21dcc06b041e2ed41dc8bbf137a206c3a98b78937b27fc4de936925524e324decc9d0c6a20f4035938b0dea4eec4218415041e2ed45df86f90dee2054038806d1b9219f44de8b3d13ce0ce46bc93f7230610444df8b6708ce0c4c170966328c213049ba49bd847626f4393538b80d6083c9da8bbf277e2cf4ad5936925524e2a9dfc06b041e4ed49df8bbea76b01ac16b93b51d194efe9e3835700d63724a1e8b89276a4efca0d543d80d64d846e4c06b1b914fce45d801aa78f01ac1078b67085a4f1c5c48e8d177e17d45d1806b041e2ed4a1e8721164a084c3aa8d5aa78f01ac1078bb5276a1c845bc82d7164a084c5df87571ab5083e035820f278e3ffa9edc0250e3d4f1e035820f1b922efa107c06b05ae1bcc3b995df1782006431a93b5041d37263298b8900d637229dfd2a90e3e10f4390850b03d60b8c9fb943f08214ed678a92a8a71b01ac9c64eeb8ee600a2713c0250e4d083e0358b892b3e084c59e8e8d06162224b20842313ce2854499820f19aa2c2a1dcc06b07722cf49d583931c4e3bac5df4e2780d60ee47138b3ca7570b5c59283b1177d0ee61c9806b07724eac11d823926d20b5c7ff43b980d60ee45df956b05ad0ee60358819077208ec9d6d3691ffd0ee61c983b906ee2054acf43b9903201acacf86f30dee1be401480e70e4e2c2c2bf83b925c62d9a9d5d3472b3d40c61d28b249c4f01ac1ab940a804b01ac32b865d17462e2471386f3004a40c2713c013180e07ac03586572b3e577cad582eb05c60b5c5928b3d177e506c19c8e270822103c233943f28c213a49488bb49c4f4fdc285806b0616389a9cfc76300512fd60af8bf4a6ff1dac01453778842536a273c48929921554273537582c62c92995c6350bc94c6e372834712d54c46944958b10862f02365c18f03161b2c2ae80cea41303a42f049e793ce2d4a2d1c0230e06168a4cec7a3133941fe175818b00e541363e5879505664dba127c24f0f7e11d49044f55a5120c2c9fa4d7581da177a699d61f181531be99292f88d9f03d465a42d785ae05fc5e042d780a235d48268b890d9e0b5ca0d8c6f1a661bcc69394469ddb03440d881349a672eb43b48a0b0f3a34cc5dd4c6f80a235d48268b890d9e2cf45928b79176a1d5c7768bad04421b7c97f9315122627345b391091c4a10b42988c6e9ddb0b5c41e80511aea41345c486cf28362c945da8251167a0e5c83f931516ce3bb431a8f55261f176c2ef92618252454a83fd0dd25121bd4a8c94972b3d3bb619c81e91af2034450a85e11bba3bb2826cb7905ae41fa6bacb7905ae51224f3cdb916791f3e73f87ce86e317a42f681bb1ae90b5e5928b7902fe224c5e089e7189a2ed416b93491d0633744118b6722ae2eb436f8de91b4a146488e8e0706e2222460589629bd316e493042d7964a2cf44f38c4b0ede2eb41108c4d176a224c5bc8823072637a458594bd009613dc12882d69bd3279c6268bb518961dbc5d686df164a08845bc875702fe2f044498f8916ce10b497f8c6f1226273488485311c49279e4498ce113ce2cf474693bf02fe4a245da8b2519ba2eb482682210dbe37a462d49e79712224c5bc8d3113cd4c2e07485de91ef23dc0e952d783b65812930c66522f9497e0da801ea44f0d2c381961f01de0df2909c3cf03c6135c269936b05d201cc0c5915b80a2456a2d1c7950f32168c2af4eed9dda454a908c0ef06f11f5e2ef87d70bc148066b19446a39704fc0674033929200ca87dd0fb2b81045608a931ea38f061c0748134a36f2d6431d8b649a170f249f98d0aa35b1c5c2f04c97a13e56dc2338c9728692b765af8aa115ba2974a9c90f4a31b17a42f6869d26f5349e3b28d26a317108c5e64f4b8eda1bec7a587c51a7a00de9f68037003545ce3e28794a28f1c1c40c8f530e9a01245da4c13982626fc31686310b42006a609c15f18253f3621982dd22fd0c761d4831d08ea1eec7e651379f8e232c7ac9146996b3f5411d8cb50bc20de428591869fab3f541bd512581c2002ca9a509fab2656dc2aa865b0c62097c9fb5075a87e37125e3c6f7178d3efe75584571f7d29de37c8a769fd71434ad14fbf9d5608ec7df837d1fab20545e391869f7f3aac11d85d91f7d19d61a58cfb1d56197411d867506fa3efe39291d514ed3db631d95489e7b282ca1f4f2f90d221ac24995d89e0358b4a6f4ed19da22ce477dd25f15e53b461e990e71da22cb46cacd9515e53b465868b292bce0f4c59a8251297a454c412882301fe224c43d801316622cf41fa8b2f1c9f4ea46a14e23997a3814a534da58bd217b434e8d7592a24dec28885e09a7347dc605412ba6be04ac9444d338df6511a697c203102d33b62cc85e899d3190c461435596ca2ecc59186df06a9314618b8c5099af4dec2964ccf83b6006a65dc963175532b61cb83a315e5329e57e80db16f5310e1288976974f1054b0e4a71a24a36e251bd30f0965258e00e8f3c84b711dc77d421faaea33420efc4310c92328200ec1df2a82007441e821f272a2f8445f883d043e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d410980d10e421bcc2ef8e8d112652c217cc2f900d2336c64e882f084620f419d87730eca0b5c4de884326be0f341b18395236e2d6a1e6c82f108620f46f194b085f3336c211833b00d23adc16b8e6907260d8c068935f00d63274417883d108618d42ef94b080d30f34136806905f233745ae42f9879a09b40348cdb14b62c441cb8a7e80d30f340348c4d112641044a48cdb105e108c19d8eb91f121fbc62283630426034488c882114fe33745c68887153a37bc23e82f9193d221e8018e3b174a58bc5d742f999b63ae44498f890fde0d8c059816d042e03441098c59213222942b3891f0f4644c417c82fd07123774510885f0c26264436e8fc511263e2488e83709043336c211833b0fde0d8c6228c59208225244178af114fa2c7458b8def08fa034c8018c9f059e07c47cb889d12061e9c11347ef86ae32b41cc8af0879b09b466d8423079a2d6c44a88211732221c737909316321dd443187ee910f088475c8b18904309b41e689d516b50f361369041129232744178423107a0cec78188430ae618d41e687071042084c01682dd1d1e58bc4638909001a09a475c8227236e07c483c935690430f343b7842319b634ac73743cd993a20bc21188430ae63c0c82089490676258c3bc83cd14b2449c23e8424879b32744b18779105e108c42185731e060f74631806904da41043d483cd14a22d6446388ab1246237c41082211d722c5a410c5c91292336c4178423067639bc1b3839922490f3664e8963105e108c421863500d2336c19d90af193a20bc21188430c6a1ea43bc85731e060f74631904112920cec016821b0e1a231c455892311de536c09f862d0cfe11f47c18c9f017e0f3222ac39929a243b21e6d13101b702040a6406999b6327421184551d1a208406d83cd110e01a444a8b9924660f3c8de48879042225464e80db0e0e11547468423107a221c37d8d7e910f11547468c9d0ed21c1c06d8423107a0f746bf87c5110d0f3606d882108aa3a3464e8423107a0f741e687071afe1bec3e288950ed2221e54d8794879b108c7468cdb16fe1d943798721042639bc1c988952465036e41084551d1a036c1e6911316fd0f3606d882108aa3a3466d87691f823ae457d8fa5075e2c5206dc82108aa3a3466d8edb08460cec1c983cd079e31141b18fa50426036c7048b00904311541368853193a20f41ab83dd263a221a22ac26d193a20f422a954b1b71115664e89af08aa336c2118821225a3e6c1c983cd188a084c7d28e09194d3e96211833b06c631141ab8a7f1f4a4f3a7cdc4551db7225c7cd4ca7993a38c45bf4821912e336c41087691f8120865bd842306762bf4653905506c62c5c1c9882088ab09b466d8c9d08aa2dec5ac89af225a462c57e49af907a1746a588db888ab115413685d116ae2dfc3b78dd119362df22e8cc9d084638c222ac45514ba2e045508b8f2cb21e743d387a92082252466d882f08460cec72a91750dc61c347cb94db210e495a22ac26d105e108c19d86df1322544422a8b7b0ba23ae4b2945d199b6270c11087510ba20d9a22acc9d1b7222542de894919b620bc211883d06760d5c1ee94b10c1e0fb475c8467279e55749098e6f075e2bea136c949193a20bc19d846d2376327c9d2829f135e1c1c4b190c522e609b45c08e8d0dbe4dd45bd426d867632748dd894908da327c14f89af0e0e258c8628cdb14ea4e940b88573084a214c820835707ba09b4304938d147226ac35984549d7f20942ef83931db509b664e91bb129211b464f829f135e1c1c4b19173274a128c9c6870719b620bc19d835707ba09b49c58ebea71b0f7442983f8a18b128c66d8c9d08460cec2e480691aee38c48628e8d22e71bec8b950c599b63274211883d04da2e2c7a19572935f32748dd894908da4e940b88573067610948208cdb084620f48628c59188a0d8c463821313be1eac3bc8963209226bc2e485cf1d1a52749b649af993a0cec4a4846d084a46ec2b99041274a05c466d90c518b2231c4ef87ab188a327c3c1890903e2089c134805f135e456e64e91bb129211b49d281710ae620bc19d800d13221acc307864ea18b0e4c1d490c51cf62c6a862c3932b95410664e90c515ca456c576902926be410456a515ba71a2b148ad8acd014232748dd86350bbe03446c2538da18a2b9466d8895271a311475c8ab90442338c56c538d912a3e241cc8ab4a18b336c211833b218a0344a5f538b8dbe4dd63078990a18b32748ad90c515994cb67828510a2b732746dc8cdb0c8a18fc56a8ad1265a2b949ba80d101b62ad48ad8cdd15b1456e66d8f43157229fc53a839322b62b129bac5c91d1a01e403b807500ae0284029805508460cec1b183670726462c55a8dbd09e2088455c876d1f823614562532d99b6108c19d932d0b9e52fa996d32d0676108c31f8cdb26ea035ca5f5375905e0cec4c8807700ea014c4a4937511da247c0a681fb290d4dd6417833b1322015466d8423120e44bc1cd8e6ea25f1c34897532d8c7e40a403b807500a6252466d882f08460cec1d8847d06c6327c9d280d70b9e05344c888ef124207ea995d32b1af147563218ca09dd722446b84e27865622640f18e9109ad3726038806d0cf5030e03582d70eea030c7f04c07a552188c8c18ad70bd5279e03595cb05ad030e035802505ae194c06143b98ebe) (ReplayFast.packedGroup 6 0x173c4d589d521922a42092c0db193a0b744178423108615cc01690411292336c19d92e508fa0ec49d2836321ae449c6f185cf024923ee35980db005a410466d8c9d105e108c19d874b11f6210c2b982dd12ea4b9423e83b121ae206c8938ccd225125d6034897514f22bc44ea937f15f9275606d8c9d05ba20bc21188430ae600b4820890319d125d62fe8e6891f7236406d802d00d241044a4882f08460cec5548b071a562e4c47d8b210ee21dac5d48bb10446086c80186df13221e9c5698f97123e1e74a6d48fb80d2036c6958b930e96410466d882f08460cec11083af17523bdc8b1876313aa2dd45d88571009615bc2b68dfd0a3e1a2c3de88fb12ea14e26fec06901b634ac66d833b084608845d4882f172641041d78ef722c6275410987a3176e1bd43928f5b043a00b455482170ec62ec480188a5123e2524a6d814711422dd4025874b1132434474b8bd5193e0bbc17887bf053e006c13c879703b624443f48c6910be19fc36c4d2ba73e4dfc7698ba893ab2aa4016822121322ea43b190031761236644c85b711b21acc6fe80691552160c04b80db005a410464e882f0846210c2b982dd1a562e4c3218fa113aa2edc8939627044220041998b209bfb1d2c2c180db005a01a48208c9d105e108c421857305ba34ac6fe85c91cd229e457e869f0c86449c4618221120539a606d8c9d05ba20bc21188430ae61d2c016904119b60cec1d98ef7103626ac23e8edc9bfb036c64e82dd105e108c4218573005a410466d883d067655cc1d985fd1dee206c5488b7b1f423b72695d39f00523be44b148d98b6e226464e882f0846210c31a87fb0b521b42169d4fd0be1049630789aa81b7336c19d842306ce00ac73790411292327441788430ae605ec06d8707024a0b4c455912711de237c46c83b313221e0c1f583f1033e02cc695814c91b3410464e882f0846210c2b98cdb06760d9c01580db0e0e05ec1699127024a06b4034894911b22efa6f1c949105e0cec46cc99108fa1e0c64f42d399b6108c737839b00d20cec4a48425035a11f45df412599b60cec2118367193a20bc421817b0c6a03447378069208225242e780b711b20b4c21283f1033e183c0a688ed11ba049246cc0b70b9e05ec31a857301a200ac45588df024b03841d990a081b7336c19d842306ce3274417884302f600ac73780db0b9e02dc46c812501c1236664e882f0846210c2b981ad2082252419d88d911be23a445587a905a610945d683f10902183c0a640db99b60cec2118367193a20bc421817b0ae600ac73780692082264406d83b301a62aa48d08ba881b70cec4b1877919b6108c1b38e6f00d20d5c06d9481175134ae71880e081b732744178423108605ec2b9802b2082252419d87a922ea22ac46388ef11be248c89294db0c7e036a622c6b3135526be37a959e81b73274417923f0846210c4a4833b0b9e035c4c8814d033e327c9d280db03f5240e64e882f0846210c32185732082252419d89af12052ebe8988c9e9207221c4c8469fa082327441784231086190c34f9410835b2ebc0d6469f8ae641044a4882f08460cec17c89af132106b603580690d3e240c0d68bb70f4a01a48208949067611a464f93a5054e34aa0d6c69f035a1f1c62249038d3e06b464e882f0846210c2b990411292336c19d83ad1322316486b8fcd2222449c3c1846907d51a7e0d68c9d105e108c421857303e62204035904112920cec5228a8916b2264436e8de305f22d843ca829f0d3e4bb41f5469f8676108c417894903e6220464e81ad1bc641044218573148a2a240358b5913220be45b08903107a552c31a869f1eb6176a17cc82f0dde1e9417c4de38f8e1f345b08d5716bd06b664e882f0846210c31a81f3110201ac4a4833b1bc62d6430783ed0d36323c2338fe90daa57c42db81ad25f5378e64e882f0846210c2b981f30d6601ac03490411292336c19d8de32bfa0eb46c08c5906c6435c16e85cf1356230c54889ae9bc732744178423108618d40f988810d36323c36a81ad24d2177a6dccb7f0c7e2e326bfc8810faa505a5eacaa914ca2f52695caa914ca2e4c71d87a31f2d329e440886f2c0226242db833109864a3c36b4c45929220bc19d899108d21b740428c9e80ff01fc15d45aba2da123c2d54bff8dea2ffa5d7c1f311022ebc248848f003658b44c485b709861b625d7c1f3110221b434d81f295371dc475a49d580d2299455490411292327c9d282a5028a4b4a4dec77106660f3439341f380d632744178423108607cc5c5806920123daa0f9c06b00d23274417842310863dac41e94b10736108c1ee8c9d18c6295454c882f1086190c2e485732082252466d833b188a0d8c16e88c71186248c46e89af132207cc5b682f90c0a449217cc9491c761e0c17c49af8c1e2b4c0f8948692071e5c14f8dfd07d50be67cb83f080d301a417c8c9d12c625242e8882f0846210c31a8820910f0b74986912e904321ec3e3886b08ce327c14f8f210bb501a64108069193a108c41e82d714b64c422e8c82100d2327421185d1172e38c45c445d19042327441e935f0ba12086034806b05ae20843b68fe100d201ac16b88210eda030c66d842306763afa410c0690186336c211833b1d1a176c0098ebe879b1434a7d42f999b632744178423107a0cec17c881f104a0e4c4218c4506c6)) (q (ReplayFast.packedGroup 6 0x45245698de6835b3e3c16b40db82fe562c94482d71d722d9c5e080bf03d22cf205fd22505ad001e16b8eb916ce2e8c06185df01a2001c5a994990aaa157405f8b0b039e361459e83c713cd02fe75c817f232a3a1c074845d00e60cbc114400785ae001c7c78b0a800f030c2ef82d71d722d9c1cf811301a2030c0bf8bc11746489487b8b3d21ca50d421686312abe157466d944712be485c12c4003905e108c19d835719b625248208069035a036c109802d000a2efc5588007164a4eac00492e5042e0d8c5d680d1017e000c6c3904302da03545858b8907da521c1dc81e305f644645bc805120922e5c09a8bb501fe400ca5d825108f622944a094b5123e305c0fd8738800702fc66d8423067606b4002800700d22efc59292e5175a036c10b902d06ae0024558802d0426410441780030462230c569899105f2449a118c60927560d8c06887a31776085437a8b7900a21c9428586051616078c09a9059021a4bdc15b9627066239c49dc85971eb5000e66d81ad000a001c0348bbf164a4b945d680db04262e5c00187a3135e2eea001c1ad000a336c0348bbf000e2c945cb842306764eac1b180d101b640b41ab800915624104417800322322e22001c02d118e277c6be8217204e035c4c88003213102fe0348357035a00145df800700121acc66d842306764eac1b180db164a085c81692e5156200b48208c9d105e2d9c421857302f622ac89389ad0d3e0ebc32786ed2a9d001e0d68069000a2efc1ab8269017e001c16794ef0b9d001e05f8269035a001406d802d2082252464e882f08460cec1ee8ba318c6210c16e85731156221c47789910462001c00581f11b250b3e0d6800500d22efc1ab940b035a001419980db04260b3c5d687710766013c14b877111320ccc3908eb51a923c64824914c876706b400282cf175a1dc421180db0426336c19d836301a2226419987aa859f06b40028423105e036c109806919b60cec1b182cf0166034444c8333017e4104111821b07661bc458587ab83c60f2c6398f19052a0dac0dc81368de301a40d680052c562efa167c423067606b40028069129220bc1f68467059d115627b85e487672ac4016937f0ee21dac1d98b96859f31cc16743b3975a2ed48019080859f2efc092d62b161502fe0d6800500d22efc66d8c9d105e108c1ab88432816435a002c2cf017e32744178423000a210c66d835715663de4006812512e90b3e64e882f084601a4002884319b609a416792f521ad0b3e64e8005105e108c421857301b60b74016904112920cec455888711de2644118848108da2a244ea800700164f22118cc9d105e108c42180db1292327c9d281f10c1e001a05fcc9d00d200144178423108615cc06d82dd005a41044a4833b15522d8c2368c9f274a07c40b888c7115635f44ef89ad017e26443079027000e09a48ad40bf85ba1c343c187aa800b01a40028aa9059e036c016904112923274417842310860b742b980bf08fa327c0f8823104d208848938783075f036c0168c9d105e108c421857305ba41046be81ad06760d5c34f89910012409c6224231993a20bc21188430ae6036c16e802d2082230c0348aa90676221c4818007132102fe034894919b620bc211883d06760d5c1ee81690c9205c486b8b9f07da0e4c44c81e308ce08c2002ccdb193a20bc2118843000a0e6c86b4005993a20bc21188430ae6036c16e802d2082252419d88ab1186231c477890712460ebc0068269110e264400289d5000e002c0f883eb07e212040a6400781b6327416e882f0846210c2b99041005a231c49188c3120e22ac47789490676089c3ce94db017e0534040819f175d001641783dd000a01ec0038a99044e318c3ce8c64875f036c0168c9d105e108c421857305ba410445588ef1afa0b3c4a4833b06ae1acc44c81e3024a221c2e789911eee32fc2338c9f274a07c405f860f1356053403d9026859f327421183dd059e0ebc0068269076611546318a9913a9115657e860317150ece1678069075e00341998c9d105e108c421863501b6084c304937f08aa1c9c37883b3135e26f4285850d0e42412402786f9052e0a749ab84cb04ce055c186942288ab18241d78c9d105e108c167884308aa0ecc378c6450bfa2bfa1d9c3b315f5115664e89630ef218241d7882f0846210c2b980db05ba00b4820894919b60cec2e4839b06c6435c45588c711be248c89283b3993a20bc21188430ae6036c16e802d2082336c19d83b31dee180c4d543af993a01a4167882f0846210c2b980db005a06b4820833b160e3dac5cf86091e060ebc443899101b600b464e882f0846210c2b982dd208222ac477806912920d5c1ee8def017e0534866939b08a90ebe1ab826900110b3e06d8069208220bc211833b11f62bc41678b07042608845d48cdb20aa0ebc1b180d122c63bdc37887a31a551bc65c2822117522aa4016821321321bc488c8b928de3400c37842cf80d22bc4583839915e201a45838cdb08460cec8b18ef711f6236406d9041129220bc6f7847d193e07c41678b2106662aa444c82131d6a013c14b8f47032633a43d387a3175234ae2c48bb699d300b445588c3110e23bc45289910b860532578c6b319b632744178423108604941cd8975a1ae173e417833b2082036c0168c9d0846210c2b9888713220b743598cdb06c6) (ReplayFast.packedGroup 6 0x15964148899066627f4634885910ae119c689964303b6589c2b284e78ee235aa139c0f51b5e08d497b425984b20e8456242598726080c55c8ac90c0a17e455a8acd07362af412c91ff22ae1994a2642418e02300a101c27315ca01d403b805500f2014c02b82031cca1d5412083a5103509061398ae5074a2814459824084e709cc47d43b3885a5532139c273158a0ecc03a807700aa01e40298057040639941288abd06720e5c44a80a3013e2b243ab8279122230fc5f2838d01fe17b440f85190ede33bc27843b384e62b1441e8269159201448cd84e684e70e74139954d2b4a1074560847303ce2bb2139c07500ee015403c805300ae080c73280a3013e25844ae891518d20ecc3a5875115b23254576859704260944139459780ea01dc02a807900a6015c1018e652c5e11466c586608767245403a807700aa01e4029805704063994051809f2695090603a807700aa01e4029805704063994051809f15921d5c9a5420380f201dc03a805700a601541d986610de20cdc4ba8451157a165c562820315ca05fc574842d2a9a201c4b082131e2d080e120904908a22af42cb8ac512ea1bc419b821304062ba42168cdf2a99080e22882690de2080c11e82eb04821d8c40a871f1276303444680091e7a2b02120c451157a1bc413482408b2f114455e86f104d239fc57285970483240c10182408b2f39fc572869f1cfe2b944ba90490426165a228c8870f561bc41a58ac112ea028c050869f08a22b142348cd3096111464d1845115d1268e34f83b312ea015403c805700ee014c03a86610b2e084c82489a288a311448cf4887910e2b9455a89bd8c0a2b224bac3a515ca0e4c87346f19b8a25d457286f10426015402b807500ee01e402984f10eb60e942cb49758766015402b807500ee01e40298dc509e2015403c805700ee014c03a86610f3a23ea46cc76519291bc646c8ae50de22af4481c3b100aa01e402b807700a601d482484f104421d6c2cb48d991b223ee0bf8ae891b3015403c805700ee014c03a83b30cc2201e03c807700ea015c0298e0913451bc63788ae5100e1bc40bf8ae4910f05fc403c08f15d11eae57283c921cd1bc637883930f560dea378c6f10f572b2412cc5f90c0a0962378c6f10e961d6c7018ad88de30ecc3788ae906fa10542288ac519a65532378c05500f2015c03b805300ea19843ce904915b11a7e3af8ac88cef20b4814464f88e656921d9d17307661bec134915518124e8a2e7c3b122bd165e40d8c5d20e1145e12391548a03427456a43b387661da41d28ae487670ecc3b48ae489cf2b542f98601159a3bbc55a44cb85ca3aa21d9c4cb140a22cc1d944cb80aa015c03a807700f2014c3b1915f09e10ee637d83ae8767028c04f874b04f2091c3b182690a2e1bec6079187075f14a43a485e924de17b216bcacd058717e45644259959a03d455a40ebabba4a4205fcbc12806140201bc007177e096412f80370e0602fc58580eb0c062e8c2ef94a519b108be2f184f7289503ae83580bf806e1c0c12c825f2616034a01bc037017e2d4c0038bbf01d62cf400189ff045e0b0c116959e845f02fc5a980eb167a000c4ff8007177e08bc161cbad228e50ba117d59f017e27dc2aa825901362d4c0758b3d000627fc01b8007177e0ccc161806d046e0bac8268bad0036451c9ec8e51045e206a161c25904be01cc16185df01a50b0e0038bbf01da0394ab040eb806e096412f80bf000e2efc16b80eb046a27dc2aa822900e6055c839862c81d7096416b809b006e0efc12f80071ffe0b0c98b94c90aaa4b8c1bf94f101d601ca16bc03704b208ac12f9187000e3ffc1d794e705ad0ebe12f9187075e113493843af8456368216bd4a11ea24c5a161d4b90d2e18b201bcb25017e2d4c0038bbf05861bec3e28795006e2cf450e82f90e961c847a9403785861bec3e287951df2096416b82b3006d0b5e16186fb0f8a09649b795ad01a50b0e5928259017e2d4c0038bbf176a00a43aa82f9167a0b5c1d7855529360b0a1d7c25f230e001c5df8a8702490b0e12f91870b0a5194b1392850f2e1bd41618305185629ec3fe84cb26a90b5e0038bbf017e2d4c5928bb50eaa0be459e825906620b5c06942f980060ec489d42d780e2097c97195af059f03bc2ef425981a6194c118cba3000e3ff2114d187029d06b60ed86cd2c4e4ee206dc3c12c7d034e5c480070ced02fe05f83510e0656fc6f584e70916156c98b40bf81a62e240038bbf26c206b406d9369287e4fdc05f95bd182507ee15c8410835b10f476640db8e0215744f9825e81b30efc68440d381a61c0438193f701b202fc94592a925963b3206cc7010e064fdc40a87910aaa4b2c20840d381a6139c06c85550ab64b2c5fa801a81b337ac63740d3a87e0d442ae8c6e8187030c3218641118d030e42184310f4e231a003c00714b60b5a05fcdeb25f1001e00382d70eea201c412400785ae1dd46c180bf000e2cf406980c31e81034e16b8b0b067205fc5e08eb916ce10b41d58ba3039e001c5dd93bb04d229b4576958b01b64c446298cf701b2286423788b709663644190956f124d001e16b8eb916ce05fc5e08775174609a45368ab1000e2e5c944958b035a2c2c05f80db039e2cf406983ab085a35e46298a0f14323f442378339116e33dc2598d91064258a449289290436))) (q (q (ReplayFast.packedGroup 6 0x5802045c6a1150a0f0c7448aa50dce00fc01e80412be21ec439e89d31286022a33bc6031531140e434886b1fca5762203c43b0696101c56f95d888a3140c53c83a708a219da281c4610a0611441e1803f007a1cec4a08a05247a2a1440d839307360e841d28a81151229f421d8c848e770f0c01f803b008222cc60b8cef0e762a743d888010ff60c6c3b88a7d074a09e2281c3c3007e00ec02085ad0b722a343a9881d116625e460b85030a72334467787390bf213dc5528a9d0dba2a445e2928f0e4a2a044ad8213073609dc53e481d807e00f44a08a05247a2a1445f881b15120e6c1d281e325962a046888a7c8a071d4c01d804112f214e42fc84f70bb62a421e1c50307851a7e2ff8a98853b0efc3b8823906660a74a5187210dee4d1c073804e87870f0c554845115120f0c55483a107862aa433bc03f007a206c50289fd182e2f9494e95848c9f2a34293c60514f111862308a988a07226454c83c30a032aa4230c5ff151911463a98a8c8787114443d83c3153a22545448ab1007e01042808cef13a6250c69d445190f62ac41e18a9d007e0104540889511262a2454c84510f662a942308cef0a031d3c546446195621ca460b8a2308c22a1472595c10cfe4d3c54a4461869605fc55688290e5243dc40b870108c2350c54a44619d1a325c9fb80ef0cb648ec954445182fe2ab441486df0e5200fc020873d182e288c71c885910ae22242338683152a3a343ce909f15490f463ca82c108c10f0e1e1887b15610f0e1e183d1112a214c01f80410ede312c004888908a233445528e732c5e287437a879909d65462228ca7d15022a241d489d31286574a1e1c3c302fe2ab21e1c3c315624d7c54c8451098f411453c445187a24d7c54c8a8d00a228ec2f98a9087870f0c4498a9887871ca42288a951d1a465453c83c3103a39ea1e1c03f007a0104412839307862a24239838f1282377460b896119a2433c5528e2f1111114601f803d0ede20941c983c3151211cc72743d187a255ac54043d1a9ae2ab41e88ab10ee61ca42208a911d1a2a5431f84511512326c8118a9888a3535c5568829007a37e2220d4d7155a20a43b9803d104a3adc1c995d315120ce46fc893d085a18d466d8ebe87a31dcc6c18a7910fa411454c43b380a620b431d88430c2e186416f856d02de449a161c6f90dee482212cc3432b99080e26e896d12fa15243ce8502814b3f3c5bd40a397664db455d40a1953e20ec5ca409f85820ae407e81510aa601ca03cc0952c3901de03c8077111e21243e286fb0f26223c61c8c7680f3223c624817f1752211c4248e4518ee1dc42bc8bce80ef05fc4478b75109205fc4478d71170a13fc5d886df18922ce42208b4f1e1e0cec03a85bd107601e403b833312d62c844e08df480f305fc63b888f1ae22e142dc84c680ef014c0bf8441169e31dc78780751076223c6b88b850b7a312459c833b0ace10545d8874f09fe1b7c3bc8a65155201dc7198bbf0f6239544b58813139a27044a7938f0e6a1cdc38a851d03de088c7cb953f21a20fb203bc45318ee110444787c7288a30e4975407582fe2e4a02bd2470f250156aec933c80a7014c572820315720154a6b8ae880ab080c55c805315ca015c1e38abd06720f4455a839300aa2b1421683b312c2257c4998c9d06c635dc0688acd0bbe18d442191bb0ced015e0298ae50406572c55c405584062ae40298eb915c9014e02a805700ea01dc03c8053013e13c444387591591027e1618ac50a02080c55c8771013e091c12c80a301420294576852708ce12c44b08ddd1d3a268a052c2c3158a080c55c877100f201dc03a805700a60154052864f157a25746438c8918d21bd42288e648a4f22046a49416858714041018ab90ee2027c199889905862bb44c48eb51e8e12446bf42c38a020b0c566820315721dc444c83331ad60b5c57488291132080c55c8333013e091c12c8eb51e3220143d88f47019a2b041a0963485af31dc68740a5813e091c32784731c7e258204fc203157227543b582d7213a2b544de8ab513aa080c55c95550a4e27fc04f8ad90de643e46438ae9157a4104a238ac0813f149c502897913aa427456a89bd156a042c28c955505ae2b2404f80a50eb214e427b88a90e861a7c6368ae891531bfc904469f93aa01e403b807500ae014c02a87c513b9149e564825900f201dc03a805700a6015429384f10eb2206a293c9d5213a2b544de8ab504062ae4085852b05ae149c1e586f318e60ccc44c89f902c7058c4e3452795922b1434f89d5213a2b5456488a9120611cc2348aed15821a6c293933c920709641018ab901460284258896112ba3774634890301fe340c1c58abd066e09ca481cc8f0bd6240c57649d5959201e403b807500ae014c02a8e650ea6221e4ea888713aa2b243028ab50bf22b3484e8ad513ce1a6c64792591b5604342db801a93cf080c55c83cb03c6096457683332c7e277c63b92cb25c62ba49fa8ac1157a45640018fca93bf19948a249d59592181455a909d15aa119c1018ab918e62b14239846915da268e3508ac092eb216c42e880b1e15240e33f869110b620cc568464f84b2193a350c8810d423a6c3e98f0091f729dc2f14887958a096445f8cc92b49201e0aa80728f574bdc07993008de3226478c469f8c0a2ad212cc2590a01165e31a8e211829) (ReplayFast.packedGroup 6 0xec029954e951300ec7ce4a8580a63ea2540c053007650c253ec03b00a6559253dc03b00a6515a53cc05323d5291e01d94f2947700ec02995b4936b014c01d89b493f3014c01d958e802b014c00a49f380a600ec90c49e780a600ec9ae49dd8076014c7cb42d980a600ec16c49d5807645224dec03b00a63d624d5c05300764a8a0d1c0530076068a4d1c053255d25f602992ac92f300ec029917a92b700ec569495780763d12481c03b00a64582467c03b204d232e01d8db4918f014c01d901c918b014c4d548c38076399a456c03b00a63e12008c03b0021229e01d88a6914300ec45048ab80a600ec7e948a58076229244ec03b113922a601d805317a5228e01d8053119d221e029803b119521f601d8053115921e601d80531189021e01d8053010d21ce02988aa903b014c463405f80a6017a3b2c05311851cee02988a28e27014c6be469f80a62f5a33bd6270f2504e61e781388c9f014c01d8b2b16ee29245898e4716a91676029803b1666423452c8b5d163638f45d54539966a2c7456e8bb28a4f10ec8004501a6a6397c58d44c78f3a2eac5c3809121e61c52228c4511751083e1d0820e88c34ae4368445197621b7c228435586aa2eaa228cbb1169e2d8ca1b8b2088830d045a74407a9862ed21e3cbbf169e2ec45d486df1f050f0e6348be51eea5822050c0a12c350b460eb810d026d090e244840e8117220c65183c280fb54842f6407b81ce01a682c81368083014c01d89490682148c876847d1f6e47346a285931f0a021c05d80b9124626446f783f305a2422201ec3eb07e605bc866403b807a2a24546808b04862a6444c807d00f62a8401d81db0d3a1b544ef85eb0bd24a3c334810d037214a419884d50a22492c9718e050bc100ee54682431532010401d801a808301ec550803f8d3242b201dc07b15422a340458243153200f454482bb0ed629f4a4885ad00d22aa454e8759007e00ec02083a522be2814459897904ee1c4c29c43c39b56006a045ca8d00d22aa4045869e84db461ca09408b80f62a843b1808b00fa1bcc38f850b209238d4546803d15120aec1368073078603b497b43c3842608b41198a7d150201a4554803f00761d7c1d8827718ba3fea136c03d1512076c44c807b15421d8c379806906620bacad5823709b230b488f83d8811701f403d8aa10de61d8c38f85d904da18d42859049042638d4546808b155a00f4544806915520f0c5428a57150256ac8c38a870a4d0f0e03e807b154238d4546803d15124b2c1e38899078509b603e806915520e4c65a8a81076209b453e43c78c6a01ec550807d2092084c3b18e350de6022c556803d15120f1c15d928f03b60cc4ad584d92c0a2a041c98a5715090f1e54683c380d21a7c554408b807a2a240458a991dd601f201ec069155211841e18069155200f44a18a09117e1d7c546403d80d22aa41d0803f007a48dc55f8473150a1a8455843c394fa01a4554864f00d22aa41d0807d007e00f41e18a81078e2ab40458a9904e647fc19b834b0c6a0e3482f8a84878f0f0c54092e700f90f0e0348aa9074201f403d8aa12ba637744a18a2114121dac1e18ab1117e042c54680450bfe1d642f58a99153a19fc34890f9251234821e1c07b15420f0c12e8054878701ec55087cd00fa28cc99b86fd0dfe03a46bd85e0869f0ccc3b5960e80fb2a44034807d155109b603d8aa10de61dac0348aa90736321c540424380d217fc554408b80d2140203ec5f9151901a603d8aa119c205fc0348aad00f62a8401e887b112a023c5588a89150220a40458a9500fa29f41218f4b01d718d46fc407d80d22a7403e887b156222545448069153a01ec550808f15021da401f803b26ce244c2ce826d0f8a1bec9008888811720a44498a99007a1a0c649407d8eba2a32034c07b1542315403d8aa10eca01f45568a47153201a454a803d10e6222c5588a891066022c3418c93150101f60348a9500fa0e4c03d8aa10eca022c54095d3127a327466d881f01d62a2444b83cf098e2a62075c82d1af22b2c91a86352149022e03d8019154101a603e807b15421d943798069078e0d3c40b406980f62a843b286f302fe2ab40358ab100fa0e4c54095d3127a01a44448817061650fc22080ea80fb01ec6de8aa080f701ec1e1807d0e96207a03ec07b078601f436f8ce3153901f6045807d2b09022e03d83c3150236b4540958513a629f41e1807b1a6229e44a18919007e00ec01e83a304ee084c1c6838f068222247938a8908e6079c558407d93a6250c03d83c310460e4cae9407b95520f0c01f804108a22ac40458a790cee128c7448aa50dce1cec03d8a7d079601f44a08c170e7a1ce43d88f1a80fb0f0c01f803d2ba60e345408341080e2a1203dc07d007e00ec03d803d0eaa56144e98919128609e413b82d5064624944ab838f071a0d04243473b8e760e9453e473b87863a241cd8a8110f20a744b18aac8cef2aa454483a1155211845448aa908a22ac41e1803f007a010434d86a1150a11a491b873b12822ab460b881c81172aa43018a991552114455892a108ce2aa433b803d15520f0c2288ab1074e00fc1c78941182e022c020869b0d422a1439d8aad103b476466087b1154a1b9c39e473b807a00fc1c78ddd12c224f464e8a891966107431a8d550959022e1e1845115620e9c33b808b1946)) (q (ReplayFast.packedGroup 6 0x2946dc8b9287a32b0425843358c4e4a22122c70307a10296052817f2652338c58b8335165e12dc5ac83a9014a2e34110817f172a01d443d935f17161f1c69284c9111258842cd87fb06722adc3b4892f171e2f9412244c98752088453f8a57125e18d47788947104112de0bf8b9500ea02945c6887f25a10cd603a8335014a05fc43d8e8926510cd65ac84c911120cd45c7817f172a01d443d935f1716338c58b84b71a622bf2264c1e700e912de9d9903a866b05fc0478b9480eb0cd4444800719c62c5c0528b8d1032294403a8b95096e2d64b2284c9165e088419d83a9156513266958b8b19c612dc5b58b5911260cd44448b17014a2e346988c4d171e1b7c2648b7b1c0e2b8428c86651b4913266958b8b112634c446b44b79a562e2c25b919b165d12de6958b8b1bfa0cd4444881900ea2e542118ce3162e02945c684a31a562e2c6ef8827000d0cd60038de7172a0cd45978dbd11624b2c6958b8b112e128c20a8335165e38146f38b951bbe001c6718b17014a2e3425b891709921facb068769171e209e1108339072e0d8466d87a915791fae44b87eb104d245e2dc8e03112e338c58b80a5171a2cbc11093b90d5e589c0ed84d7079e277c48b44b78916122425b96271c4138268aa8b8e9163001c6f38b95066a2cbc6de8e0519c6029470488b11c661224acd48b1800e379c5ca8335165e36f46958b8b11263814b1387c50916076c5c784d5063622c2719c0a519c6381419a80071bce2e545978dbd1c1234ac5c588931c420c6c6fe88b1866a2cbc6718b17072e0ce46958b8b1c0602945c682211bbe1b7c12882751226270c4588c5b16f613dc9894e21a77216dc2dc92d70035382603883310572168c9fd46af8ed2581a19ace05014a338c35783c91816001c35780a519c634ac5c58e052336418c1e48de7172a2d645c68b17082a110c22291f7112631342dc8b8f22fa28bc2cb85790f620cd415f87968d5f34ac3578b8a803f0d2c1bc83771856589403c80fb0302007c0b280e69c0b379c05293289c07338c58b80a5171a1d446fecc4d171d379e69591c31715377e003928923863dca695cd2b112a3e246ef4d2b800e206403a8b951a562cbc6decb59014a2e346718b1714a2418c55c4d2ba0422dec6718dbd26922bf2671cce31f1e2bf2671cdbd14b62e2a556d28d10b11c8e3df8858814b338c052889516b1029667180a510f6001a052c4a314a2214c6f39289172a34ac58b9063014a0064597836da3de2ad442c82470f6245c2052c76f014a34ac58b8de7172a2e3ca3a8722814b338c4498de7172a214c94480a506da00645568b2e86db02946f38afd1a562c5c5ca8b8f06da1c8e3918b2e9beb2874901472389462944831825115690db65c784a30ede418c4128df5102a461c1b687229beb34ac58b8251076a37d46ee8dd5071e03fc68c85ed172214646684df5944222f46fa4d2b9bb234acb2548d791ae2daa695cdd9009e379c5ca885325122ab46958b2e955b2bf41cf84a320c6294419c90b7155937d668c8b909bcf206403a4de3910e31226efcafd1b7b18045b54db98bf22daa6dad47f287d36ce1a591e08213076408481349b570e8c5f94da195821c4a6cccc772a55299e2d28a669b27025c04a852d0046099a6c8d4e322a5361e2bf911b06e109161288bf3237e119c1228006945b10745164d0b80a2342a6c2c0f51d5621146bb4d7d84a234225efc0990fa62f7a0aec07102b935ee1a6937c9aef0f1499f488b903e535c412888b07a535c60c5884e9ad32e7c33f86831b662e4a613c529184d355607a83c504723f52023d02529f6011c2dd4d498a1a1c9a695d1e92ad9343e37a87929a13350c6ef91be99d3452c3ff4ce191ba1d9266fc16b0959336607b8a7725e601ca669d1ed0e4933263aa8b1299831ec43c94c97837635a23d7c05f0f5d3216011823e98df1bdc37c80e698db08742198d5a983f29b452e87b314c1036611580d88c4747dc4df4161a7da05842f445858b0a057c04a93ed02c202549f685e88b0b188c2ae8701264a1612094c1290bc11b2e5df8bad26c62ed2311c15f0c46401ca1f8eaf2305188e60f943f037a06ec31186cb0b09307ea1f809721d206f4311815f24d51b2e0af840d2306155460f86cb00e53196220896a98bb492c0674c498f4a1e8c3894c458c3e186c4ad863d0ec930ee7bb92b3164130e600d836b061e0842616c2b700e52fd697f893c97af1ea45624bd598561e525e9c8a511452f3e2159252975f3b945c049b3987e2f944d94a99934e285451086190c2e43b454c4af1872a0b646ee8a7c95db22743894ae98f4e1c4a572c9cd182e327451192411f8e2b7e44387128a7336e42ce42598a722e92061d49314e500ee01d825880a7014c0614ad980a62f5256ac053224d2b4e0298f7e95a300ec02990da933b014c4ce4acd8076014c8f14ac98076014c89b4ac5807630ea560c0530076584a55ec03b25b12306029803b11812ae6029803b21e92ad601d805321512ace029803b1f192ac601d80531c8d030601d805301812ab601d80531b31297e0298a5e955300ec02994b4934b00ec02989a4954b014c01d959889f700ec02984fa954300ec02993ea953b00ec0298fba88f300ec02984789533014c79a4a9580a641ba0b5c03b00a605aa547c053151d2a460299410951b) (ReplayFast.packedGroup 6 0x1fbc586419d86ba02943e785c900f64d7c41e8f55033a285427f85bd13060ce46ca419d8f9e068c03d8eb906ba02942de883d0b924d7c7aa80071c620b7c29c8c4d1b2a48fc3278339130625ac4b488131442270460b89431a8a06746a7851518be231c6ed464f8b924fa229cc07b0b921f3c27fcc4d0a2a1b7c9f4435d8b924c7403d41a380f6224c521807b1126218c3e7883d0b924d7c7aa8007189a29ac7468d4f04b214e405286df0b7a18fc0d188430c9e285427f835c90c701ec9af800716522cac3e78b33147a218c41e85c91eaa224c45387b111b231345358e8d166a41b458695e7014a59243d4824f0f7a310c3d3888915ca49e487b85190bd217b49289059057e1c043ca48d9901201ea453c07b11264d7c00383f50f9e20f42e48f5510b228846ea8a43112631345358b3520da353ca8f48638f9e258a404c89314851f3e66e807a8d5f0ce423994148d1f098c13283151e911a0645388de87c700bc01585d686ab3f7caec868f10d501ee1f1835500f6554c1f1464591c61a0434288a9020e459203dc3e30d5e1f3c322833900f5191643d86dd1d0a1f1c281407b87c601ac052882d0b7a01ec3228983142a35e42f9896310fe2d523e7d03300f51abe67283e28bef1f144b143e387c6001c03d86450b9220f43b785f328be376443194750c9d131e50e840e87c70f8c03d88950b923e24a2f43e380f6172432283e32042131c64e85f706163f444448e8d000e20f47aa8b5506823f2c1ca94e9165517de2f9807a829b053447588a887c70f8c00385f30ba3350c5aa43e38c8a287c64e84c707c60292263c83d0b923d544218e8d061653a446643e38c8a001c34185f316aa47cc444883d0b923d543228a1f193a182442184150be62d5421685f716562be47c7801e8793287c64e884314420f741f18abb20323d8a1b6c9870d79007e1e4801e83471b7c216843316220ce41cb822113222af203dc07b112a3e245e4407b8b9231fc2e4807b1662068c43d8ce514d6079c4448ff30ba224f20d1c00700f62cc45ad917914aa11cc19c839524da2ad455980150e1a2e6c5cc807b16622d6c8bc8a55179223640038cd5163211cc1b6407b80f617243b7947518fd01ee5ad91790b9220f45cc81a31d1a2e6c05290050dbe16f41aa800717920f246988f8f28ea2c643f391af253611cc1ce89771112007c20a8445048a314c0e0807a86ab172443d8d3118fd068e2e494e8827305fc00c412b914a247a061c0fd081901d67e3830311510066095807500323354591401980ea04ac1aa801901862e1c8798b771eaa2eac134875d00a2068c19c822102721f3c5b285f31742131c449876922aa091c35744c797562ee4048910f098d1abe00c8bab04420e5c19c83551782030c7aa91bf127a25044c888b301221abc13a47cf82562ddc061912d1bf904e600c8bab04420e5c19c83551782030c5c3880d0b7a202438a8b95127a27241858c7b11120d9453a8fb701a22d9407f813885332fd40e941a381862ddc6fe87cf025501d6095801901862e1c8798b7706aa3d545d58bc117663a3403a85bd0be62e8414c8b2303461f3e59d8387912634c20d1c2510dbe0e5c58f81a285333e3c095ccb901870a6465480c302564f42061c29923521dd400c8b7705320d546548ae10f9e4f443328da50a32224c4118f1d17662eac3a786df16122f0459183a304a234ac1c3834116a234cc93c940313a6030c4a1867f1cc20e3a3e7cd870f9d34ae6548bb304a20a6458483a316ee2b8400c8bab0dbe0d545e08b6527a246fc33289411b4a305c28c9278930f161c4c34d2793aa1c524c3c887130d32a63b4829923512fd643c88f893eb32a400d42999f1e0a62355d28f0bc90a6698a829926920e1e5b28b23176609441aa8bc100322eac59d8d3b22d22dda14cc769164600645d5835510c6209478e839307922ceca378b770eba00645d580ab17660ce41aa8bc105323f2c86e93c10df63c4214ccb6500322eac66d8c0514ea1b747888b5081570ce45fa8bf28033381c1c3801916763814028876f18962e841aa8bc1104a39fc1c98b6506720a6469592890156350c6848c931442091c07f893322e257dc824821306ca3bb42f542999a4e39fc3b786f31a7a00640288c4b0532179c9158045238e1aaa1c3ce0516461dbc6258ba116ee0d545e08bb30eae381ca3a882510c62cec1c98b65067252a46be8bb9172a1bd44fa83871d0e0a64826801a9c0f2c243b790469c0b1dbc6258ba116ee3e3c7d84e038df24d6ca5291ac97db52942f54241861a4e8a03dc24100f50d5643d8e0319ca2fb43d887d30faa006caec886d092a222464a874b0eea1dbc1aa4bed9c0633945d98b6510f62ddc9af8ba117da21ac79795d906121ff43ba876f164639f45d59169167634c47d84e03a6be2ddc43d8ba11f123ec26fecba10be62e1a6f3c6f7180536f637b84eb0e3d0d361a6923099c73ae40044a7f923a22a248bc0d701ba2bb2357c31b0d5d235e18d87fc86bf0f041af48b18c022c1a410cf871ee62d4a292c5251d65168e1718eaa88ab034422a43b18ce248240b3c66f1d561974963816720b50ade3378eab0cba0adc2d140c9876203223f5c2671d8e1f2c3ca4627903a24b2064c75b044203220d9c1ab036604ea264c42d06d245fc1b080d10e2a202c27b932a896f)))) (q (q (q (ReplayFast.packedGroup 6 0x122c70e4bf5865659b45b580a517264d943028afc97cf1e9c39d45ab814a2e4c2d5833317af2c5c5e4c75f16d516ae3a58ebc865b22142d5919d065a1f8400d4699968a2f9463480a517261a641a091cc84e309c457e43bb814a2e4c1c98a7d153e12dc5bd8add16b22f2458b83bb15fa078c0288e14979329f454f84b716f62b745ac80a517260e9c57e80f525ee11346bb4b8b994a0b3a58fc3750bbd2b960f189df1c2a4b8c145805095bb02941d08b928acb1ec42b24ac58dbe365c4604a7d965e02941cd8b9290430cccb1f44718d422e5a17ec47111510bc60528b9304e318145b5416b814a2e4c5628b9707ba20842519645032a38e420b83ad1c9633140a6816b0959053620b833b12c2257c499894906c60faca0f82fd034202cc0b6814c82d702945c98ac5172e0f742519645104206546628e39082e0eb40338a7d02d6257c25582f7159905ae20b833b19b625241b183eb283e048c17e816a832b105c19d83ad1442287c5138933199a252445b8d8106c6206c1f5941f095a2a4c255827102e60bc40ca905c958b27bc54fcb8b14fb029480541af835e2a7a535c6eb1149292e5068b9494872e340358bac945b0d445fb42c5881e302416249c9a30e39023f7c6410fdd24de84b85df0bb603a4079850d0df21cfa455c837130622aa24dc49b14961f54aec8c2889374b7449b8ea70935177695c8c228937155c2ee801b217e126a49bd2c117f5240e24a849300361f4c61185a10f2e0fdc42448d999463a6ca8248b5970a16f44f848a78ec641243e6952290c754a4a0347f3962e01ac59247ef905a269cad047cf989e256a19ac25508de0e220cbca09116e27f45f28471032e12b20ccc4ab033212ca0d7c83d25123cfc44087c7066900e62db85b911320a0c9718d11035e07841b580388e1723940834705876e1d54128881b17ce48da35dc3bb20a51a6657e8b45074e11f41a091c51599193e63793468beb0e8419c89ff19b60d8c50488b713fa2f945498d031e4a1d940588d4c8bab0e8423984550d6a348222aca27116e1aea1d4c3a90c9e2ec21d4c26906ae128c95883a919b61fca1d4c26925622e9411083a90c6a457c34c89ff1766270c22a8b810bea2e6c4468851082a45fc2ea4455909e10548bf836908aa1c5234cc3a922be27fc66d89c3044218d452e842d0f520d848bf8369067a0cfc38a80d102f613ec27b85e51701193e5d284a303d205fc5cd8bb30c7602940358add176907a60f4813889330cc4b0243c986663b0a1e1c9fd17ca31a44ff808904920102075c899153502ae0038829078602ac216807b0792126433f85eb15c203fc075449980f60f0c055842d000e20a41e48499143e327461291ba893302ac8b5800687933a3457d920d1b950d4e00d86b10bd6254456b85df0bc23e544df40ab80f62d5c1e48b1106a6554caa0887b10460e4caa98b5d16be1f1c435846701550d4e1e48b5f16aa2c443ab83c316be001c006888910522c4403d8b570c9e0d4c5ae8827086612621a9c76f06a5193e5888b5f04a20e5c0038b612bc639dc33f89d30bd6250c9f04499872e2b121e4cb5507862d6c3ba8d830c022bda1e1d35f000e07a45af81111052296c588839719ba2f5c5ae436f8b8a1a7a0f4c1111126208c9af800706ae20240f48635261d07a641481e8858f20a450a8a21237604543218c4883d3558c8dd41e5a0222a82088ccdd022106762398ab48223296c03d935f16fe3a345bd81110c82190c0038b8116ae10b4526882906ae2c549e78d510752093c3d48b6910e61c4c46f8115144224cc4818e18822b3f1c7078886822301ec5c08e8d16ae4d7c00391bb143222dc50a8ddd00f62934414958314fa37e40f48473072a3d0c08a9650814702c41c5407b80f6337403d819d112634c462680a304c6079408880970d3a486c2f442638bda17ac34c921a83cb067403d8c4d26be224c0f280a3102a172474680a51a6236b441e8f55000e2b5c13182c70132025490d895126f617a41be87050cfe10547188a0f18d20f0c42d8319857e573a163c893031216dc1634263912634c456b8c4d1b5a098c4118c4b102a3a349af836f185608fc208806d05ce372424c917d0fd216dc18c82c7a436006c8c6924a83cb3a0c0ce40a3833a3a0c0f2807b079216e42db801b0326028c6ee819d00f631342e48e8d014a18fc4498d311b5a20f44b18d39058e193c50f8c9d0bf60462327c07b26be3f4441e85c91eaa001c66295011112067403d88931b5a313441e85c926be3d54003864f0f7e0bdc17e8b1d145a2d7a327c9630ef2028c03d819d112636b4626887d13d61f046ee807b26be172474680a50b7a20f47aa88891c561b7c1a089828147067403d8c4d26be172474680a50c7e224c6988dad107a3d540038a15144238c44b1841505be302c4448fd101463d8ca80841d084e33143d387bf148a2b7a1e4c1e5033a01ec4498d310313062434e8f1f0db1062600d8699031107960ce8e83012a02640ce807b189a224c69881e50cfe17a466b85ea83cb01ec9af819d000e0f2460181e48793172474680a50c7e16f40ce883d00f64d7c7aa8a1f131e186460183c9111114e60c686da8a2b1e54907880089ff006c2db869926c90d76010905883470d94497893712d622d438585d6833b01ec0d188971f12068c75c819d195a) (ReplayFast.packedGroup 6 0x32cc2348662835f2dec1968b97196206bc5ca44e581d62b745ac44c595521ce2196c0eb16b20cb42628b94865b03ac5ac8473014a2e4c1d08b6b16f629440d784e7251e15ac3358ccd154a2cbc27280eb16b202945c98b7b16d60e84273928f035e15ac33584731c1a28144fe8c6914a233345528b2f1e521ec4196842f182e1a644b185df251e03dc0398f490b7203bc2a98bcb0b011a66528870725ee03dc53b807318f2159c71a8b1718122b52196c0a5172603ac5ac847307422dac3598a510cc60cb2335c0a51726206c3ac8753171a2e3c84b90748cc72824ac6866a8ad702945c980eb16b211cc1d08b6b0d6629445a2856b02d60d045978663103627fc33589490849198e0528b9309cb1d2c3ac84e50ea62e3458b8c89171d139e2738635059606bc0528b9301d62d6423983a116d62dec3598a510cc62e34335881b0e9618142ef81eb212e03a457e466b9c1a15cc46246638eb2206c70687a71189139e0d780a5172603ac5ac83a110a62dac5bd856b065a10542168b2f0696198c4b184e70572519a331c34b00e208ec6d191c114ee31e2196c0a5172611cc1d088431942285450c874b0eb213943a98933116e0cb45c6456b814a2e4c0758b5907422dac5bd86b3168a05ac20e8cb3165e3284507875909ca1a645c68d55162d139e03882b924ca1e5c40a86fb0dea1c042af8be101322e9c65044b9941222dc4fe8be513fe2524234856a8777139c34d8b97250e03ac5ac966d0cfe12e46908a21199a0eec5b545ab865216aa1ddc3bb014a2e4c3ac87531ff62e345c78b170de638422d5c7fd0d8a1ffa2b5c341083a3a747b283eb048e2b6a25cc4e707761a6c5cb80eb0cfe418c25c45659986206a273c0eb16b213169248b2f02d64afc5a2432d962e0cb45c744b9814a2e4c94389ce869f4124a429024865b02945c987290742294438386f304d6321c597426b885a2ad419c826a84e301c40379300834f48e400d4105862e06f42d4801a81d72dac0528b93020a12e40528b93171a1d6407587b10d660eec0d78271172e206c50d8a0513fa305c63481a70bee2e3a0d3cf29034e1d6436f809d1b2e26d2138c0eb0f9a1f1c5c7832d1721041644c80eb0f6202945c98271165e04143a5875f0ea62c5c5c783330f9a0d3cafb8805172e2e540ed80cd168a000c50f8f290c0a119c65f8afc820b02945c9810509732e546b99106896f0ccc27342f19f6e4714080869e820b0bc45c8889901d61ec40528b9304e22cbc1dd81af065a2e3c3e6876305762e5c0ed8104891f0ce48e6432d877602945c9881b0dce06bc1dd80eb0f6202945c98271165e1acc4ff8a0513fa000c60b8c69168a4e8439a851f08e2286c73682ff834e0bfc4da42f1913203ac3d880a5172609c459790eb0f8e1f14b138b95172e4a245c781db07761d4c082c81b143627fc33f8003020a2d12075c271165e02945c982f1065a2e5424784b901d62c5c2b28b910dea13145c78755096e27fc0018b451d9634143c98a1d013e1034a1f8bcb0e49159625c80eb162e02945c984c5171e1d5425b84c5171e0bc424784b901d62c5c1968b95113209c459780a5172627fc5028003182e2d142638b9710de5744a2286c718d5131e3aa8e76898b0bc424784b901d62c5c1968b95113209c459780a517261d8c15d87fb0ffa16e41988b6b00e61d7c17c8b4502a2131c82444b9865a2e544b18271165e0cb45ca82f1171a12e425b89ff00062d1450288b3091e0eec44c8d05098a0afc710831b06661fdc58b822104ea09041288e08898b34147658b8d014a1fec400831b06662c5c3bb822104ea1bec1238793013e1034a1f84ef0e9112e60528b930eb22daa247c32d172a09c4597848f0b724b2c5a2800313fe16ac25bc3bb014a206c5c9448f882a0cb45ca81af077622640528b930ff620043a584cd194218d436d432d85e212dc247832d096f226463b866b0b72450c400448f8b7222649268d990fee50e2196c8990659027e15f82b9013e006c2a7856b100d0bc61388a7d08ce09c459786b3014a2e4c2478b97096e2e5494482f10b6e12445a28339000624f450f9391239a2b32178c2f1277112de25b91dd112231dc25c866b0db512de8ee85b918ed12462448662891f0bc4248848f1312006a178c2f1061209c459780a517260ccc2db87f7162e006c5b5924d09161d7c5ca82f916890bc617883092cd90cb6927885085e3130c26286d884e322641dd80a5172609c45cb82f1162e0cb45c7875504a2206c50289fd182e2f9425b869b10de4f0c3d893a1172112de233848d1ee22d12196c271065a2e5a178c89904e22e5c1998a4b053a258c3e382f117ea16dcb008bd685e309c45cb83330f8e4ee2138c3bb014a2e4c1788a21199a206c25b8b7b09ca2c5c1df8ae504e113960528bc917250bc644c8a4b035e13943d888590a46119c5a2843b17ae15941784bd786660efc2684565814a2f5c5c942c582aa0b12178c4e50f62148c5a2843b014a2e4c52581af10b2119c44c83bb1036281460b8565162e2fdc17881db15fa0f042694565877e15925fbd6272bee2fda604ce77171d13960528b9309ca2fd406d827097ef2e3c73b8b9097eb4b8c2dc93b889cb2fd4199805106560cc40528b9314960eec2d5881b13fa22640d786b30b6e16e400d92e300e6076c272869902a2)) (q (ReplayFast.packedGroup 6 0x5422054c01d26f20314a7e9338803b02a437989ed003902a600f807d92c604e200ec01d00cb01ec09c401d827200743b487cd10f618ac3fd401d907a00745ab801f0616029486e800700ca2df4a588d43143e3274a748d791659019600f8cdd12c500765b4889502fe006400f8c550039007e00f8cdd003e04e403d807d00ca24c40548111112636b459640a9803e4d7c003813900f601f4032893116ae11cc526876d23d22cb428b8ab480cb007c09c807b00fa0c2c0328b810df61f1444987692c1a1d041b8874280cb007c09c807b00fa2c545bf935f000e1ca4449806502222d5c5968a2f1a621ec46058d39088a16e48be880103120c1424f4065803e04e403d935f000e01f44498b7f162a1d449ce8a4d0616377c251919b165a3e249e78b6906720e5c4138afb086a10cc0258117221201944888103187e231c539401f80fa0c2c052817f003201ec4168a4d16fa007c2518931162a0a340948b7f03021b7c59693cf06720e5c0548007104e10d42198abd1386336c801899118b61e9c2e2871300be22744b88a5f0c020132094c76f26f205fc00c807b00fa007c49886f50e3e1c847178d19025208f21b8c24124ea1e6a146c07d02fe006403d8b810f8a3d2403e817f003201ec5c0801f12620a3404a82610df60ebca23428d82fe006403d807d003e24c452786fb003609843b48f80830305fc00c807b00fa007c498830b069610ec793828d18565894205852701f606040b2925f01cd007e0f3801e83634a04083401f82fe006403d807d061652c4052882d16ae001c9068d21143e32746bc8b2d10861054717922500fa0c2c00f8c0a82bb090499a840e80fb100c0ae90f700fa06c40aa825883632a8c036806f0e02142c27584e906e253242f685e91d0e03cc97b8f69021a16a4358407da1ee100c0ae807d00e62a5c1fe81b104b350fc6f99446836343dc03e8073152e0ff420187b11dae1c0428385530696176c6da8525180253249458cbd0c6a3aac28c85290036029400c810d105a17ac33f96170362001c42b8f8f144201446a78dd502760f3c2ce8cf104b10ff60628ed70e02154c735407da1ee057415c807d0bb6177c2c28129902a50fc275947a80fb057403e8449057201c41fe9183102a50fca3d8bef09da13bc33c85ed0bd2463409486c110450ff60ae807d087a112422182b900e243dc1fe8ed71a3212d4200407d8572102c2078815287e51ec5f784ef00f9100e20186a9287e205415c87d78f262f2c2a98aa300e51e462ed8aa70af21e4a354cf491dae205c37d86a926162b82354c15d0d52103420182b9031e01cc2bf85e1080605747a482b90d5210340c780730afe205c37d8ed720ca03a4a5e46a988063d2476b82b902aa031403994211e923b5c06285de880705747a48403096a2054354943e896b3b5c9fb8412880705747a48403096a161676b80c5082512d625a8815287e4a0c3cd44b58806057424f8f491a0a1e548fb92c72596205438080c51e99100e2ef8403093f15e43cb440382ba177c7cc840325963412201c403288e2f2c2f0440382ba01cc1928f49102a1c0437a89d10bbe1006404867886a7157c7ad85790bc505760ae840321ee205c76b8d19018a1f5a0aed0f70b0a127c53e815d1dae1c042008eaf0fba1e6c27584ef0ab2176c55185e10bd217b471196190d621b04a8d415da87e511c1a98791082205747d192c7108a15dc2ed415da87e511c1a98791082229f42c2849f02ba323424995d924ea17a21a9d4472a320d4c25a886517da1f5a25ac353153e3cba1a9ca9f02ba12d4755884f07ee1e5a0aeca7d23225464a1f8585093e20240ae8eaf06a50576a1f80e92616033c0ae81b908ca543a404c809261644549044a9f94fa3abc3ee4a7d94fa124476b87010ab210043cc4a7d89225464a2387d7294a17ac2d294a68b0b0d2c76b858508764194146458586963b5c87b8c031c5e419406781b90b0a1f743cb82b907ee2f423eec7dd236916163c8962523ee15e42bb85e2893f127c24895d50ab6196c954863325960ae40828411102a3c8a24fd0f70b0a01ac24f91b514fa18c42ae944726161bec5704a7da5522ff4a2386fb298e3dba232c18f08c929464748712945b1c0c5164a4b9e2601ca4fdc33b028e260c94a49cf838e11dc2564903805600b41b448ff91122d3a2a2c007177d14f62a2853d15d922469c3961c91070eb48e743b1a87e0ec2428cfeb0bc5201e39d8dec88ab216422a8c148e731bd43ca8793248a4d42363c0bb1159028e05a80a2895311b44ab84a911d61cec16690b0808333141a08041001622b235ac46d08aa1ad472546c594ee1c6ca9d4699855600f2335c0f52801004600888fe8cc7213c68282b91d5516863e38875120621aa2b5c33f1149139e344919310ad13963c992450ffd11c6241922e877710ec1a5837d06f20efc11f42d38e061c043c885a10b3e0b4cb12432d8e021e4a04fc09f0f25022e441808b2bb21f548cc408b9106469404542b7857e57620b3c67102cd06be3a6881a82d70adc11995a30a1a412a075c74b13f5029654f80a5172636e40758b59065a2e5c0d78b2f02d61a845a241af89ca0cb45cb8b6b077602945c981af103618143a58753191e17a457e8045171d06be19681af08e22d120d7c9ff193a06bc2729249172a03ac5ac86b314a2) (ReplayFast.packedGroup 6 0x4e1400d4105804a028494486f50f2a1e4c15f8c11003603962cf946881370394067403790fa27aa014c0251e920282012c06b27ea009401493f705821c0c3ca802500d64fd401493f7287e057c0ac81190e061fd404d80730036575c7a84029804a046412f402580d64fd4012855d190204a431888290a8a46e49549072804b01ac9fa943f004a2b9c20684111b520ae460989f5037a06e4319878d019d0096003810500d64fd408d8829006e048c03593f5020a3d2403593f5020a046c4148037191a04bc01280072baa50d40358829167a2d9c2a28415287e1824405802900e6062c06780ff0376006c15f841308ce363c49e894319b628241b0942f0426451c4d78a428053001caea806b10522cf45b38545287e182440582b923060ba4175879508ce4f641b586fb0dea00a45da8bad28c2451c3f99341052a0a5c06883d7025a033a012c06b023620a459e93f5006e04bc2a28415287e202c232802502fe460c5d680d108ce451c067881b01fe27f45f28d02806f01ac01b412f80d6046c4148545025e00dca77412f800e01ac08d8829020a4fd421d8123888647dc2228555048a4eb49fc411b800e2ef40978b65074201ac097810527ea046c22191f7088a15541228122825f041403593f5087a4b2c2aa8c33024704bc9fc411b96ca2cec20a810500d64fd4a1f8f1d02723d2408d806b27ea50fc06780ff1b1e37744b084ad02464164584411b800e2ef403593f5287e202c60e8363125e336c5f2895f0712340c25584ad048e03fc13781c102362c8c5848137026a0a2451680ce8273001c59d8bbd082a202c0688f4d183a0fdc3ca86fb0dea2a0c5d9410580d64fd4a1f81390ab61e3c2098c51020a17aa0bfc06b0a8a009459e8bad228e307209cc63300d64fd4a1f810508260afc9f6412980d64fd42ae8631025204be0038bbd26d24aa49ee41298e0251ea08cc06b27ea189409493f70e021e4c03593f502524fdc380862502be04bc03593f502524fdc380862502b2169c08c41298c4a01ac6f593f4823328a42bf947b00e5045e419861e8223001c5328b4f176e05240a2853c81572f142bf866b1b5e4b9c8fb929880cb01945e0407b888e19d2032c545257e3fe200cc0071ae64afc2ef85e10cde19c4285943f02ce41649ad80cf01fa061c09b813502660a4480940138682461455f400780f63a0c0038e7f00f5001e03d8895103e01ec003806b1d1a3ae400988890032194c0044019a446001e032800700f6517c1e7906700ca1acc003807b28be0f3c63a8019002622244b1887f19c5001e03286b30156001c052807b0026222408894290032374475c92288223004c03286b30156001c052807b111252f457091531b2215fc9bd85111d6e572400c8dd1245102ae03d916f297a2b84aa98d8680cb019440c80ab16fa044408b931500f5045e009888908fa05dc598807b15fe52f41cc915301fe0e2c49e800325b60062055c0650156045c5c040ab822e0194009888902722cb4211935f000e01ec25180ab19ba3ae45bf88271629045e03d889710463e2440f8117297a19946c3850b1aa502ae0098889103220ec41a80a500d61512047c9dd03d101ee0558ce50026222404781190012001c0bf801900f6004c444882f011e04a45968b5700061aba094c007002605fc1fc80188157004c444817f003220bc0478181060a001c0948f8f22b2272ca9980ab20ad0c1664a87750251023e912808e851b01ac052408f811e04a20f4cc450c72186a0f3c5e9192e17b20c0c1e70252079c0f4818102260f4c047c17f011e00620f4c1e721ce04a20f3c1e729ae00620f3c119002601ec5be8775192a0fe4003418992c228848ed84b1198a3f1c14c418182fe0602088c1110a89060608c8aff003201ec5be818903022e6c9a480132caa22220c4c1191f1e2bfa0c0c11900321ca40098181127a3fca0c0c11915fe01ec5be80131112000c6858b30825305fc00c807b0232004c444812916ae2df458a8e8d17023bc4a8b41618d0e24fa094c119022204a208cca5b027201ec08c8b5702c22cb462681e882c3046409c807b162a2d5c1c38afb076a004c444841d26be001c2368a4d105e023c66e8e8d17022dfc0529037145e1ea46ee87bd12c228843d38fc708f1046644988230726224c4118c4b0e96296c66e8c4d0026222409c882f26be001c1a0847d1f96045c64e86350cca50149a48da50a322aec0098889068220f46598f6302322c4436f82510fe236aa094c013111204a40b08aae8253004c4448007025205869a48008825305fc0098889106a0d0423e8fcb193a2b8431a81192b0205fc00c80131966222208bc5df0bb64984570411182224d7c692887b0f8e0d52088c1392aa6258a03ec04b2179007e1009302803b29fc1544013803e01f466e801d002631fa00eccdd003902a6af28816803b05fc00c8dd900f6004c00e8b81273a2c545b4801d00f62e043ab801f17060c2c0f38007241a4e02009c0130dee142c3b7871e80274de4054943f003e0444a5285df002601b40c7907680270444a528a9700e6396c08894a5152e01cc00985e120b250fc08b93c5104a222c1e98c9b1e65045ea6b877318963cca009c11120b2529402785df0bc22a5c054943f003a007c0098e7b180e058440b923b103e0c4c26083090e360a5c1e94111803a))) (q (q (ReplayFast.packedGroup 6 0xa2600384a3097601ac0528c9d05122e6c6918b34851301ac0528c9d19b6214c3bc8309108618ec32186411556295459887a922220ce4029876513d20a22184cc9d1386128c03580a510a61de421693e3086210bc51e906d0f4e1d34029876513d20a241a1803b151e16cc59542898e9a206c4fe8be5140a305c4c8833512b6094c7678ea50b221f0a107c007094612ec0128a6917422eac5d98b3b0e9a1b7c19c881b13fe27f450489c319b6263c4c8900317ca22dc95585c5066a07042158a850c0615b42b887150436256c45088ed1252191419081e91b12052a0e0c5c50b7a0ce46ad821b12b624a420481cd039e2a2208dc007020a056c0dc81190272128c072802500d602943bc811b22b212ec0e08a6916a22eac5d991a31676105c3a686df1036356c4ff89fd043625244c88be512b60fac19a91f48383001c25184bb041e01ac052863b0bfe2dc400384a30976009446681c0841f2e845cc8b9b03e61d3489d411b81ca04640dc813902b6031408282690946009403580a5041e08fc4ff89fd1412270c64e8be5116e0a243a68d1d0612046c3d48b472206014c20e8341074224b4255833506410c2608c80e5037204e4251815b018a041403580a5041e08fc4ff89c3193a0a243a68d1d0dbe282445b89fd17ca09a40128b5123460d041d0838913220cd412985bd12b62e1c49482b729960c16361854c8237046407281b90272056c082806b014a083c11f89ff193a18ec6598dc3023203940dc81390946056c082806b014a083c11f89ff193a18ec65982b702362bd215bc0e523fe2f142bf932c85132e6c5d9863b157508fe8d39558841f00945d58b49174a2aac20e83a103832a0c6504105800e0314134815b0372046409c84a301ca009403580a5173e2ef45d48f6b041e51f459c810512be001c251947d108628544998b3917621b7c53284bb067202b44c1821b044607044ad81cd2585083e003806b023206e45de8f6b01ca2e7c09c80250f8e083c5a78cb3083a283c50c8947116e2dd42f98b85088211a481d83eb160e0a7c7908bc4841f001c5ba800702322e7ca07800703722ef409c806b004a04640628b9f1ed61f1c11f867f10e2119c1078415069619ac458420f800e0d2c251820f051204a211fc007069604645cf80c50272128c11f812916ea0a262f9817f170908fe00387c70372009408c8139177a01ac7b588d9069606ec4388467047e0312122c0070ad108fe003834b00d63dac5cf820f082a37ec003866b1c51083e003834b0946314c0e78b07078a2dd42f98b851b5e02ac58f91d2837701ac05295d903760afc8f884150f2e04fc421853b2bc2186a062c00702b606e408c81390946039401287c700d602941228099012a528414488710cfe083c15f8d050f2a1e5c20a88150e0214ec2af91f100e2323409f80c5047e0d4c9a394b10726186c4d3898d199a285c42688431779083e144806b014a1f1c0728119037204e40ad820f04890a460038bbd16a22eac5e18b22841f001c2518025216a083c7b5863b259e213425c8b46841f083c147c007169e2c8482f8838841f4ac4107948c8513001c12280990f8e0254a50811900d6124c7f28c310e023d6c2af85790aea3a4443285eb0bb6416479d426f800e1142122c7c72bb221c4122826f1d26006a137c00702b604e425180e50f8e167c2cc87770f2e1ffc1708bde848b57642f4415b8f8e056c7a48a4f18224c1412295f314dd081e528814a82b7056c3e386fb0f2a01ac1378aef061a081c03892752be640e20f9cc9d00d602944668c63168e07cc598426f800e056c37d81b9023204e4072806b14de28cc8aa909509de1d2c1378bbd17522d3c7b58b21196628544998a7529822ce2137c4a300d60294a2e826f13fe327466d94c1119a322c6318aab168e2c649728b3084df001ca138e29178a3bca122c6fb0489097e0a5861a848b293cb0541c1800e170c2e285bd10222994251947d167212ec70f8ab71512086c11181cf12b64b0a0ddd5d910ca3b7a09cc0070272022c5b141b98f8e168443a8847181a06ec22981b918ed06ee43a8847037616843e3806b031e116c17482e50bba1e543808d610f2d06ee43a85a10f8e346c424884708b206e6435857924f9060629d861a82ff02ac8ff413981160464097d5e916b504b644387a9028a1c4a094c00725c21a545b140e581ca04664408f0881cb039437a87c70f2601ac28188750246046404c8f5b0f223bca08cc7c717fe1bd43c9811900d6576443881291eb60a3a094c7c710e22ffc37a87930232022c2ab411998223d2415f801b2bb20462091c0071c51046e301902a81cb001c5cf86f50f8e1e4c0358b75248a046c2f98b850f220394509411b97fe1f1c43a807726a104662ac859f20b217c2082c00700d6009464e800311fe1a847b588428187001c9ca40a180d602940128b87296244fa012c0250fbe01ac9dd4029a87e030a012c02525121f1c0129289014204140148701056e1e52014c029020a00940509289287e47c4aec4029800e041401280a5105a00a45de80a12512027c38080c50d5a576434d82bf0f2e0d4c9ee409f813e1e52082c007004a02944169289014204644388467177a12345b283a1101604145d586fb17661d3445f89fd17ca398a08cc025251221c4012879301421e5415f9289092a) (ReplayFast.packedGroup 6 0x18f439d88a9028e045c40883f28223186408892068a1f204430a83f2811f1e2430b82a70b86023a27cc8310f721eec3be861b028e051456f449b931e252472181451a7d106e3cf87a10eca1cec37083eb07da1e1415282a7028e27744ad88a909f2146c47844198a5619ea1f0ca1f2b810dbe38380c310ea0d1c0dd8d730693126c424434786a617cc107411191fe0d1c08842cd8c7e395a0d7c7e1279616942cc9309035d070e10785f3037506be93387632b562f7a0ccc86b166222040cc87cd1d61066e2ff804c833301ac595808b0336305c50284b103722cd40cc81af1665066e0cd8a0503722cd40cc8b330e9a206c04584b08337022c25881991666070c4ec819b03722cd459b874d0cda206c593828d106e2cd40458b29147a27fc4fe8be522b23a744f8900306dd070e0cc81c310522cea0e1c1b9258a345a0cdc08b0962022c0cc8b3327de2ca4593846b051a051c59b883703722cd43a68a3d103627fc4fe8a091292263c45b819b082a106420d81c3102216f42e283f3165a0a9c425853d16621a140f441c381162ca4593841b0832263c0cc8b3327de0a3459b883720da2cd451e89f126360d241f0853d0f12187c3d8867f17e1066e2358147106e0fbc1f684ab095a0b3415388110692070c0cd853d0c3d066659a808b037228f4146806b166e20dc4428b2710e2143c59d84b1119a2cac3a9881b194227f450486410c862f9445b87a50e7606645f440278dce009c9ac466d8dce1ed46304199924e23d4359808b1652044c336840903a60204190819885931dc419781eb0ffa0b24445c23710550b2618882c88cdb022c74f8b288a1f21c4593806b166e1b9c146883701162ca46068bfb195e3434753866d05d62cb42de9437161a1dc43bb87270dee143a444c98f106e52ac4f883450a7a02f2442c6a110e121fe31f85bd1bed21ee161871e89eb1c0427a4871966221ae7cf81b890cb0fa4639849e90a316f48c78e30873b0e841ce835490730f2c26c818b026d20b619d94e0905301ac4b148278cae211a3ebc7010fad1db6414882680a720b40294001867a000205ec81101791ac638092268b431684aaf418f80da063a04fcf49013d19e640a876c8c13182433c467b8c121ac2318c6090cf5059630481648ac718242b1455f8c12157a052c631014918a631480a48c5b18b4052482fa7ee02920abc1570149196e32d80a48cbf197c052415382a602920acc1590149057e0af80a48cbb197405245518aa20292353c6a701491a5e34b80a48d271a4c05246918d22029232cc6590149195e32b80a48cab195405246538ca602922adc55b01491a8e35180a48abb157405245558aaa0292412c83d004a3c0a411c83d004a210a2cbc83d004a35e22bec57d0b2d11564148454903f11cc57840018002297a1c2cc3f070902f640580bc891f0e6c2474075906601d240cc8311591202696f93de820b041447f439f873e510208ac83302291fd61ce8d7c8fe701bc6f447f1905a3db2106d139047d063e0c7820c8fbf57d40dc47dda42a06ea3e3c02517b11e460128c2e802b00540ce478d8b3a38923bbc77120251dd67df88508d771d7c35d47738056245a101c571040501e680080788edf20cc7e344fb805e13ea3b6c6f326851da60168a8e8e8701c491d4741a3a20c22365c3c115c9149638085248d6f1be461c46af8dfa4c621cac3952469149e1a585268d5b2214a7546a98df6280234ac3bf289919d637d8c2088bf1bec22f43518f9a45c20b3c35102cd19ce16e912e84231be4108404980d60122335cd5d06a519165f5820e8c73520408d46338d6e06ea317cdbf061118aea9788fe8c4b502c2a245dda20a0c222d3d48d11fd1686a7785448b3f47e411f459d9ea615122c2cf5d06a915d62749370875b426c1d6812e8ad318bc05245578c660292289c83510b5140e0fa8c4689771ffc3fd832b0509026e82c809a8973094c4674005a1da001450f4007800e42aa25ac007116912c600384ba893f001c61d4495800e1b2a249c0071ad11236003939288f3001c6324465800e5332220c0070881116e0038ad8878f001c1e34453800e43f2228c0071fb1012600380488893001c709442f800e453a201c0071d5910060038f8a87fb001c41c43f9800e4a4a099c00702650f7e00383de87ef001c86043db800e51f21ecc00725e90f5e00394e487ab001ca1243d3800e42d21e7c00728c50ebe0038da2870f001c6b74371800e0f6a1aac00716410d4e0038b9e861b001c532430b800e2d8a184c007176d0ade00383d48513001c1ec4285800e226a11fc0071779083e0038b748377001c5c241b9800e2ce20adc007160d04e60038bb08237001c5d44119800e1dda082cb4b1d4a2d22072c25b0606221a05ec6170c3a068405e40c5967618ec59840a181de0a22035c0070232083c03582b71c5101ae10787c702362364082815b027206e408c80e500d603143808f050a4901ae03594b1069630440129619003621c48f8867f027e06ec0508bab134e333411f40c58d5a33b43e381190236083c062806b037219cc3568f4901ca51a42f5859f294a144c2c091f7069647041bc94b3050a1ffa144c2cf28761782107c00702360f7408280c504d2056c0dc81190272128c072802500d602943bc84bb041e0a244ff881b150604640ad95590209)) (q (ReplayFast.packedGroup 6 0x275c37383dd00be0074271878884971b9c6ed405f8dce0f74418830d139a305c64e89d71446215c45e8dc70cfe1a2400e87891b1a14ec4c0862900be106c41281b8803b0bec00e40118dce20c42e3801112ce25fc12590b327022734344868713ae0a8c45442e782721b9c11f883106a622e45108a1f1baa355c80185c505ce0d5410787571bb50b9e09c88b9143e32745108dd50dce046c186829d0ee206e44128c49152222744ca81ed0a364cbca1f82e70a6618049ad815b0e3e03a428685df2c2a033a299c2690ec2315a173d05905ce056a28dc07100da08dc3bb820f178e4d6c82c860102b5124e6b9807a845b1bcc3b38f1480f7023c18484f9045a050c2498139000e0c2c6c58a27116e289450f89d7129228846ee815b0616046c418885306a60c341fb807b11fe3a7c1aa8d55037212c481a8fdb1b1e2f3c20b83350d863dec05c825309560fac3c287af0642083c2b789251552221c343859480f7214c1fb86e7047e0c2c08d883106a60c3403d81b909622f3c3618bf30f5e0d542b39051258e0a7c427888b1d55124e0a1815b045a08fc047811b0de6124c3b193830e3d124e24986f30a3619bc33887630eee1c7c02885d9056e465a28dc493109e3a9c824907f0bbd124e07a877485cf1804107422d811e13e41a98309061a1e943d1822d0c6a19243b288dd02860c2c2e483091062046c186815b092606e417381390dce362c51089830f162a82173c15b10a620f41428e350ec64124a7d82e729e908b618487a30f4a0c2c047811b0b9213e4186814302b6124c0dc83db0b2e2854507893318d2146c1aa87711b1604e43798e3520921ddc38f8213045a05a42858367015e35343b2451b86160c345584493841e214c41e828506160c246aa849306aa04e4003875707ee0e7474a450f8ee2143a249d267209238d43b184928a1f08e463c86c50e4d13e6091834703760cdc047811b08820ce422381b8895f2f1428691c10e3a124e11d8046888f03d440b86c50bc1106e32d865f00e608ec31082b5238210665e380ee87cf1d2c3b183e687df58944df801e87cf39dc09c43e584b6331445443e1812a007c03c43d98e9e083a046c88f01190dbe06891ca840f1a9c351801a811f0d1c0474111914a26aa047c707018606ec6b98707018606ec184836f0f421e7c047865d0222177c1d582070bb50eae3148d590149081e81e8e812a3a18b2088c65d109e10541848cfb258e0444103815a872f1bfc37e80e885c706e4258921e840f1974185854510621b843838353061a177c2ed820f212a141c314849301d21a8c353801b05de045c09c854b0e9e289c49f83f7096222dc0e384ac822f1bfca23411186160fdc0dc835302261974184854510623c944ae8c6910b619fc249862d0aee43942f2408f8e0e030c184836f0f421e7c1a9808f0222045c103814305de006c2a28683061611d442e81bb144e22dc510893311fe0c2441886e102b607a467d844706962b8c75582e300f1081e1a985450d060c2c23a885d144e22dc510893311fe20c4370814302b606ec2a2919103d233ec223834b15c6168c76441e98d060c2c18681b9096239640008bcf0353256c3b241438226048a08bc1110e0e030c04788ff06a60dbc2a2868306160c2441887a10f3e1b8418681170a86215c5108a1f1266275c3c481430c6a18f44278cfb10e6207420a81b911be248c154800b067a07c41b08367075603820a1c30910621a0c42b8a1f131e150c041830d0c2e186c0a185c5039a081a0a1c3090d0620c467385af041d045e08881bb011e23fc1a9836f0a8a1a0c185870701860c243d0879f022e04e42a58a27116e050c41886830a960c340e38ce7144237540d4820e838f07340e38ade83531d3c2998cf082870c2c18686350c7a213c67d881d0e7610540dc892d115211dc0e389cf095e0e5c19041178e0e030c04788ff06a60dbc2a283090f421e7c37081e9022e0fdc1858353039a1514341885d1442289451389c5137622dc35e8143010e21f4496898b0b6214d429b81230e2a084c1ec81b908560884a9b414386a615143418193028606a407f85eb083217b208bc1e90d060c2c186881d0e7624b44548477038e21745108a25144e27144dd88b714761af430085350a6e056c38a8213022e0f66223834b15c5045e18581b9022e08842a641e98d060c2c18686350c7a213c67d873b082a22a423b81c710ba045c6d341118e0e030c04788ff06a60dbc2a2868306160c2441887a10f3e0c343dc87bb0efa04441fb81e90c3618d431e885b109e33ec39d8a27082a045c45488b7139d07a61a98683131e4952088c3090efa0dbc2a287bb0f721c1c061808f11fe20c43d0879f07ee04fc1a985450d0606ec42d8a21143e28945138933131e26ec45b811119f63aac3a180f502450446341830b061a06e408b8bcf02221cec7928415109e180431a8a3a822f0f640dc41118d0600045e7873b0eca22a44ad89cf2172185a047c35306de151418583e106de1514185846d07ba0d4c341870701860c2441887a10f3e1b841868949131e045c04787850a1e044431a8611109e10541f7408f86de1514185846d06a61a0c18683090f3e1e8408b885d1442275c4c7894910621b843c4808f054e18f40f483e707ca106c1074117931e252434188310f721eec3bf877d09f2) (q (ReplayFast.packedGroup 6 0xc241aa815104e204e48248213015a24bc4a393fd136109c6373943682a30d540dd85bd11fe0c2c20b92df0236114c5fc408f8016023c92480c282130fb41f58147028a1dfc152871310be1a2c443408f91fe0c2c234844125be00cc0dd800b06120c3408490490272023c37383550ee231e49248d410e4e205437b823f09ee10740a8828d1102570c31f85bd115611e44c1867f132e252c43688690bae0fb4628836e82a30c2c11f841d061204e437384690a8a001c45e8d6d10a2287c31a89490d220fb4088c13f0c59042611c835511fe4b7c01981bb0612023c0a891871b89023e185846902720ff437394371bba16f4510828d117a1512019c00b011e09c401986f30ec65164824403384e20424047800b00660cdc2208111047608cc9479097059d044628783af23ee110c22286650a1a23ec6794033861204e4138800b011e0424686823f0f461e94012830b041e0c3416188ff083a00cc3b88c791aaa08e49978d4114ee013c09482b1015e04441238297065e4bda088c4690dce3a7449e89411292305c1f683eb0efe0a9439e851f0a3a0442019c46902720d541ce83fd0eae094449e803318350b0e09c830b041e143c1aa839d0eae09443508139061215141fb800718350ac623481ed04a60a9c07783eb1faa252c1c98ddd1d3909c6184800b011e0424686823f0f461e94012830b0e0e0c340dc83db09620ce41388545051a220435088ff08ba11a4001893d05622adc109904902720ff474e835504a61dc416482271a9201cc484816910390ac647f830d125e251c1f683eb028a1e0c1538a9112b611e2138c3390f4a1c1c1868473033a2a8455982d9042607bc6ee904902723d5c5f9817302c7089c4838a908213023c0058271011e0424005816305622f1c3928e030e4d0ac6175907f0d55058e71b81391132058c0ad82c30d960f2439281b906aa127c136c3390426078c2ed85e1251e034495a836508ce24bc5f28bf282c738dc09c83090226178455180d119b244f40dc8c8f26b60ce41cc85450e4a1c7c3bb82130e960d541b28c411ced0426047850d0016058c084854504da2264198832b251e01ccb1681e10da909b644c89890d5a0fe400d8d7f09aa58f443741098a1a0b5c0848139004a142c44c820f0612214c003826d05460d543ab82511cee274c60b894314460b1438b82e7062201cc17682b10bb20f5c0dc849f06722fcc17dc46709aa13440f182888563226417d81db03c6056c1d1808911fe0ac4710801b0fd21182188c1e10cd20bee26a86d508ce227a173c89906621fdc9478cf303c21b6a162c50d0a161c8437c82c506624a3c6ba8072858b22643fe9663062e0c4426a82ed27a90a8e44c83c90ee20ccc54d804f2cc60c5414b426d90a6143444c871d0e3609b41998a9b0eee598c18b8ee684db1c6c38e821310a604e4286850b11320c241aa875704a239dc4e9891904da1ff4b31831709aa13440f081e3291e0a22136c31b066209d4039839304da127a084c50d0a16226437987630576076c1518669251e17643bb948f066207ac02884d902120a22151c2bb03b62264b2b86d482c7002c0b1808e851f3a042b4416382c6151434d807f051e17a203fc76300fd0a3e68087d3194d058e28682d7047e4b8c0dc92cb11fe000c50f893d21da19fc73081b9113248f47db82470726127c1cc87710666058c0ad408f80163434061400b80161514045808e843f1dc419983cd0e3d02a60a281471bc5023e0058545011e091427c821f0151050e5e2850b230e2f148ff857f0c1251440c28233013502a614683530236092c11f863b06160c2441b814301520a3c3b8932f1a824164a83959081534de4151943f01510a8e6f38bc703720f6c25889da8287050c0ad425d86f20df411c8370849721d41a4421f811e046c379800b0a8a087c3b1904906a21f349e5824b0b323fb2125cce90ffe09f4841421f811e046c0058545035f499c379876320920d443e68233266a09840d78cea8017002c12241518de61d8c6e7871e81fb1d9c37987d104ba0ca43a387ff0aea1c7a03dc7711a81017e3b888052cc61ff418b8311081e102c0ac88151ace1dda007c35510a60fdc128800e803b0d5409c8309117a28846ea80111ced003e185839d1bc1002e047811b061201ec249800b11fe003c0038139047e007414e81b9003f000c921401d86aa3f74008c757041d003e47f823f1c6a1d8c997800f04520ccc0dc8003143e1d8c3798d3d1fda423c3ff400fa09223fc429800f04660022007c8ff10a61d8c379932f23563ee4004400b892601ec047811b10a6002c3798e350ec64124965932f1a7a12447f6800f002241243b181eb040248ac0398151081d00468d58011012a03f400f840e802357dc25d9304801f1d8c379822d0eee3504162400b892601ec047811b09f20d4c184800705ce04e411f87a30f4a002c1aa8011041d002e09c86e707ba1724418830d053a1dc40dc932f287e002c6a080af105e00745108a1f001e260a00ec83110ae22f433f84670c5a103432d92ca801f1b9c3d187a5106232744eb8825189221cc48d85c709c6138410f400b83721e8c3d285c9061a273464e8d57104a0074624800b001e2402008c6e7047e20c43ab824b182e25a42e4830d003a002c0078010803b20c460b8a2310ae1a246e388bd139a) (ReplayFast.packedGroup 6 0x1cc11d904906fa0ddc09c800701a20e4c60a808f0862204462484b91bc100ee005807f002202a4061828d047e0d2c1fb830b06121514418803303760c3401d86911b8a18b43148139000e22f45108a1f1baa32749208c49119e07b4767882f0e9636f201dc00b00fe004405480c3069601e401d80d106fa0d3411d820107dd01e6184800b00fe0044054823f0f4a030c146834b07ee15141ee803303760c3420a91f70b7202b40988e3723ae160403c8139000e1544a4e8c15105e0d0c32684130c5a3124663891b05de0aa2098c28d07ee151418485770a12029441782330422528c82482470e9604e4003901a815b47dc2dc828d0a8a0a7c1ff80790aee029203cc309106238dc2c08139000e14ec3738e53117900ee005807f002202a411f80c3051a0fdc1848545106200cc0dd830d015a19345488079053e0a3c71b8139000e1b9ca4e88bd0076287c26d89d702621e2429d80a4851f0c24054823f051a01e41a583f7056204c44df8e1d2322331c1474131869610140ac882f02be1be4119834d05263b5415a93cd06ee04c403985b50d261b4a158c28d0a8a0c3426d86f709d613a401d8c79014a5274120815f02721d8c24e407986960a341fb8545061a102c03c841123221adc41784db0076527409c87631c6e13a4b3440ad801601fc00880a901860d2c146808f015a102c03c841123221adc100c159105e01cc2a885b90a121602056c08f001601fc00880a901860d2c14f80ad209238dc10083ef02b2063eb19882e815b0044146823f07ee0c2c1848545106200cc0dd830d0159023e005807f002202a411f828d01860d2c1fb830b06121514418803303760c34047823b05da412414f80ad8272001c373949d117a30541a183451442287c218899b13ae31242eb878912f622742a085468153195c67d401180fe004411f92bf0015023e17083272c39004601981bb0b7a01fc1ee800b06120c344b187a50c7e023c2a280ad06aa02a41588c4911d20b140c781db057600420c7c309006601fc1ee81bb0b7a258c3d2863f011e1514056835505620c3462488e9058a02a400582d70622056c15d883d2cae063a188c1bb0bf6083a0c7c48b012a22649b285b90daa063c31842d786120f742de863f0a8a0d5418680118272094444489cd0022367a162c30d0ec60f9c09c888913990ac60478545015205440058899015a0d5401981bb061220f42de883700fe05a415881390dce0b1403985b905ae0c443a588af041e0ce40dc85fb0876056c635966d26c90c462dc8899100a1fec1959647003616a4107936505cf17ec0ad42c582d201c41988631058a0b5e0f1842e858b226445d96052cc6388400d87e925721b5a158c169001602a444c896300fe1d8c15d81db0562126403942b18152002c4b187630576076c44c8e372cae15ea0a8c00b1132258c184830d0f62001c3b182bb0ffa1fec0c983310b7226f40398169189102a6056808f0a8a00cc0dd863f0612258c2de883700fe0f74186830b07ee0e7405480070efa38dc27b8151189249042188a1518a60a8e4cd81730bad05463dd8837137a206434691e481530fdc18585450c7e1e942de8837061a02a460a8e6d027210c45108a1f1c6e31244cd8ddd131e52ac27b88e90bae028c29e91b0815b023c2a28963006606ec2de807f00160c241868771015a001c3bd86f324ce03f469e81b900362a04084830a815b258c3b8808f0a8a00cc0dd863f00fe002c05686f324ce03f469e801b02120fdc1ed8c1482131dc444c833303b635acb0240ad92c61dc40478033037618fc2de807f07ba002c1848139015222641998d6b2cc64b2c63582a303c23e42054c5450f4a0c3418583f7182a39b42188a1f189223a4444408f80fe1a84005407f806606ec0058309061a4b7c47f8441011e0544061823f015a0a3403f85bd02721b9c4b58985125e2634054810906660a744c481b907f2462c639815a821306ec14685bd06aa004445740a98f6a1edc3be80a9257502b61848151047e1e8c3d2844111fe4b7c01981bb061a151423e82b10c7e042451080ad084e148c8768cc518921eec346888685874b8c2dc93648563002c047869105621a4444c95b903c2196436a42b18aae18b432a816382c617a2152c3e706a909c61cc815a82c713bc78641518016283404741098b7a107c4c186ef0f061e044ee8e5c815b252c5108108811f023c25881b911fe0c2c234803303760c2405680c3047e1c1c001895f143e054414685bd000624f43d28707082e11a41868fdb048e0d4409c83fd0dce094c4d8882d125e03740b18ab682a308fc185830d0a8a0b6445e893304d502b6005888d104e23fc185808f0372105c258846908824b7c01981bb06120c342de815104e204e437384b508f227ec41689830026588c4e6892f01a203744a580ff04aa094c05683d507d6084c16e813f0efe0a943cf87110ee61c4c39a8521110d0a9608d87711a821c8440a86f7019d0a5e16e8ebb02121a2c3cf88872bf109c60a88269006606ec2de88ff0616023c0dc8417096211a422092df00160c2418687291b6215141388e551362260cb118a1f125e252c05683eb05ba242c3cf810884e323fc185808f0372105c234844125be0c24229878320920fac10986a51295054601981bb0b7a23fc185808f0372105c234844125be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e03f83930962127c13882d7064e04e403b823f004a1de4312820f066606e4186835303ae08143a587710c721b7c0b087a70352035414980cf1dfa22a43d4873a819f0cb403f84b100ee08fc10781b904e2287c00188ff1e9250fc82c882f019e03a40d9432d8aba0cb2194ccf11d9e146428e889d015e15745e584f48527120c3df8255155903564128a0f18d20354241872281ab20945078c691dfa0ce436f8a151306375449989c50c9210d40b481611152228c43c83290cfe0a4c2d98367187a03542e34293923a1de4898829311fe11f453843298dbe0c34876885b11fe0e047a4815119de1c0428e852f015e516c45241a9804a1b7c0b0823f06720c3431d86831ba206a402c843510ce112450a8a0f0f7e260c63485c50b863bf422d88a90d3e086c464891d055906a634186df0f4e05840d48a1514421fc477e830315bd06a63d387a906721b7c4c18dd1103a1d940d4892312b61efc156821b04a623420d4c68310ae06a45104205866608143ff41a99baa1b7c3a787a713063b3c0d440698ee201a20ebc07706a608fc3d896270f92007c0eb810d11fe12442678415065206fc0af863b0d061122194c353047e19fc353863b0891081603b823f066606e4922832900e216d41a488ff003e1ec410243498666124410296270fda20fa102c7970f263b1c37a820505290ca692294fb0fda1e5c76382951a1e280a193c3330ed6084418ad0390d923e9c6e642a58dfe2842143c52b054908463b5833318e6496c37895f718a232620dbc2110aaa4a140528629036e0a1a188cecf05f61ba445242fb9d9e1cdc39a825515510b964ad912b11490b8652781fc85af01fc00542c5acda555480a42bb949e1bec7a487930ab615742aa849100364b2c01442b5a87e5842158c8250c92382a034d32f1a8203a403442a58b364242108c6fb0fb2084203fc49f00fe10541c9827109620cccb1f94dc85273d240a88701202905463c992650aaa01ca03fc39b02a2127c258807f0f62496c1cd86450bfe2cc4149827100fe127c1cd8199167a1dac92e84b106660a943d8839303c64ee4b1f89df20d201cc1728797212a2bac2ed86bf0bd107f6b3681fc854b127c3b8849f00fe1ec425883330ffa2264a6e407f85260a9424f839b03322cf459d827109620e4c19994dd10ca22640f1963f08ce277c9658c150c6a41a42ed86d508c659b4172831700fe3c844b1415182a22cc2152c39b096219142ff8eeb166104460888dee852718cc2fc8644851f042c02285ea84e30fa413881b8850f006c15e845e82a7054c316427f8fc64a9213bc8c30d7908462ad879282b301cc0ac862c8403156c349862883eb10f421f930083df155431441b38be618ca0a8c5ff0c8904c603388c2821304340eb828703661a9c0df40fd959e0d7206dc1590149030e077915704220abc98040a98cae18a203fc77106521ff202fc5751c6d00ee23b8475136900ce2968d01178e178411d8cbc803b195432c80728023226425b400b801600cc03f8011051a151401d8079141a08fc0a8801d087602a406d805f0185036e32a86592bd60232061c15b0152030c15d8ec506aa04e41288309041e1d5c9d089d3123204ac18d80da81533b141aa843b06960a342a283090e961d8c07e8139041e274c128891901520424037807100be056c02583a304ee084c1be80fb0526522202fc43b1132078c1e0805f0922134a095c04b074609e2084c7630152226406d8331065601cc06181e100be006a06dc43b01b610ba054c43b0696226414686550cb201cc198823b01b650ac13f80fb21c6388489a87e52572155a00ec03b001601fc0088079141a08fc44c828d0a8a054418481b9067204ac00e86550cb24b2c0398331011a1d2c3b1877102720d5412882fb1835023644c8f19100a1244a1c401d8372004414685450076002c03f8079141a08fc0a883090f4a20c41ee803303760c3400e80a902b62f3449a8c1713b2030c07e82bb02721b9c09386910c5a023456b8ee319a103f63b882a48187226434b9238815322640f1805f0152078c44c832b228a22ea02fc5b70d261b5a00ec011051a151400e84850906119c0dc803b001601fc03c8a0d047e22640198309061a105421a8c49110e160c02f81e318d602a600d808f82be1a5c316405f9132017c00d810903b60a24269405f851a0cac268828901fa017a00ec00b00fe00ec03c8011141a08fc09581b906720a342a2815106121e94418803303760c3405480c3082a10d47368de1189228846ee8dd5083e0e2c07f801d02b6379408081ef1139007644c828d0a8a0c240f183c906aa00741f382bb02be1a5c047412b8372226424f83990ee20ccc0ad8f19092231ca061c3391132283411f87a501522f340ad81e3015b1a4436a40a9851a151441883dd061a24d449789d918d22f9442f8389071619fc07f808d12d61b9c09c87630576057c0ed808f891606fa046c80d0b8216fc314853b0f1246040fa812a80f300ec008807f0016030c32b808c807701fc005803b257e030a01dc03b0962004414683f70612151403f80330376002c3838079257e08fa03cc1b906720c2c418830d0f4a1e8c1ed82d9033a2a84499841f00620374546403b80220a341fb830b06121514418807f006606ec005830d069602a4061823f007618d432a865923ee) (ReplayFast.packedGroup 6 0x19411681651a1a0eb4383865d109e1054753810b030627fc5028a0902ce336c4a48c17116e2de45a9941b2c822ed43a98d811ef609a43b885db0426162496f838106f22eec039813f004e19b416583f1114607c46cd41838cba206c091874b126d059e0b2822d00321974032884f1d4e27f463481670cfe1a9c10388092c4e1bd43ca82b3064d059e316862903064d12085c1650032019432e884f1d4e0e6c6868ba3168e45dc1f085db001a065442c850b28da392c83d873f0cfe060c316401983123f8c0b28d0d00ca0eb41f78189003227f463488330d06216c42b83ff08ce1ec437a810b2afe1e5493292c708960fec1fc40199036048c3a5910b265e059c074801887ff0ffc0c483ef1a1a22e431743ff831208b47f843f999e635943b88df487af0cf42b5418987de0e6c11681651a1a0eb452a8ba310c22e6c335881b13fe27f45048ccd19b631a45f288b71c1e1dbcac48087125a0fe43bc83d7067211cca30818915260c821fccb9b1746362c5ce43ef80ca1974885422d82ca343403286f31c6a1d8c99783b10b4e00241168d410eee3aac6ba43b180ca1d8c99790748737059468688708733412471a865d109e0bac19343879076051ca0e406580ca092e686824a840b27fc1c341b18676256c4ee891f26ee1d92085c85b10ae119c3d886628163197442783f3258d0196686823100ca0594102810b0042059468683530b921a0c18588ff08da06e420b88331e720fe487d8a21143e289c6498ddd093622dc058834d1ef606c21cbd2ab0f59042e2e481651a1a01940858204870f2a0c40d410b875a0e1c085883322b23f4479c8a21143e289c4998ddd199a252445b812f0c06206c2d385ff0a022cac5b782691106105ca0f81d506c6448c77088e106410e1e1d688330d0629540bb8b5b17322d1c59883e107de105c40d89ff13fa28244a48c69116e0fb40ea84ad0292184c4ab88cb1ca90816032865d0bbe176c84a83aa82172d6c5a383ef0ac9019641e810b00c907a64c988a8821705941cc83970216046c1cd81131a1a0d4c0dc820f061600841fb8d430672342450f824703d2159c9638327109e0ae410283e907620ee41c3874f02710e1e7c98c0506aa084c41541e980420c2c0dc8d43144e22dc5e78339144224cc549830d106617240f487130dba0e1c4ea92651e921f5c05743ef97321d645b643d796622d6c41994ed02020ce4239848f1a760f5c4f943978016042e1cc883302ca34341d6840507360ffc1f78a21199a206c2ff874b15062dc408b810b0a5214aca23867b072e49da1f7c399106610146868165075a0ffc2ff83ee822f17a42f58529022e41621ffcb9916da1d6440d89fd18d20ffa202c1651a1a0eb41cc867f0d06422c5cc8759103627f45f28e6129d90e6641e80650cba0f9c35382070732101400543998cba0afc1cc8555259110166868405106218ba202c1651a1a0eb432e83e70cfe426c09185df0bb603444278415258e141c07481172bb64adc51043e187c22d6a1ffcd2116b50fe618582e32afa24ba1f9c555014a01fe03f815f2c4d0fbe2e88b6c87d34254902879887cf429c31443818316060c1bc85e282cb059422c866f23fe0e021f0cba308da2d1a1ebd0030d3d0e060918165070211621bcc0a5207a18b21b7c3d728e62e720b5c80b102218720b2c84f1d5605947df866f0ce2199c1f080f506de01445e2851102d60434531416b8e02589c3c987950ab20acc00d4165a666213c7df866f0ce23aac32e866702d60de41f0811301ea0dbc2808bc50a22059496f83e710363f444fe8c6919223f8a1f3cba316b62e6458c8b470786200a0b2c34b238205943a143e1909e199c09143d78d0620221e6c95b11450e7666985e286fb2e2c03941819dae41941be416b80164b740b5830b1a1a4ccc1a98545073603d48ff86350cba3aac4228d851066350c34183551442287c6ee898f030223fc1fe86fb0f8a1e4c84a8bc483030d2c15c874328ce04fc0c0879687373434091416b9f7e002c427816b171611621ccd6270f2d0e0644687f282cb0f840b2437982524b9c1b3436f88ae35da097c12f06150d9e1ce92cf06150d760f189de86a320cc3418a1a869b028c07042fd88de0bf21a4c09714cd0c9e0398eab1ae2177a187c87313590b5e2ad8628854f43bc2f4429580e614e41bc42718caa00749718331035a1362102c6dd070e1e520ebd18725aa03ba0d9c8150e061c04908416186ee2054392942d075504b64a48e3b0c8217143078765114a035615383f2819f027c5ee407f865a3d24417402180fe0084040c06b0015008624f84b1066601fc13883930c4a0b5c03b8025047e0c9c09c80cf104231cc20a80210c7203549dc85b90b6e4b2c040832d0d22513a040c20f0e9e1b7c0dc88ff000627349c7893d08ce0ce4186811302c206cc4a5894d130626343d385bd037604b404087bf05f504b62e18113025a075c0c9868d00360c3c3cb853b212a4c9c30d41d78d3e228c385923c825b051c09641b3837223fc00189cd271e24f418683d5193e051c14f82fb0f2e1efc2af88a309b6239434f8107247905862e281491a0d035663988210666589c3e48c510d3a122c16885ef26ca4dac83f8d930fd20a52010cc731132078c19383330ee22a6c03495670de2589c628966d05a217bc41c80210a59)) (q (ReplayFast.packedGroup 6 0xce410783550442068c056880d0b9a36747da40ad815a046a0d1c00d0a8a08fc18683fe815b0034107833906aa0884202823f1132078c0d186350c7e02b20d1c00d0dc61b9411f83390f52088401287a70ee6068a202c025221e3ed21ffc3f715720c2a1fcc3f90f9a220475843fb801a54921fcc00d004a10bc1fc8a4d165a2dfc5c48b8700422da43ac881b13fe27f466d879d000631a45f287a917062d0c1f893cf00a20fbc3d38cfd156e356c77a939101a22d5c20a8713110e22640f18583026a31ac99d43f9801a10bc1ea8013004217e41f88b7716de292458980250eb608842e789ff1386327466d93e70f5248fc3d395770e2613ec69343f18f8a1dac33a82a505890fbe012848e87ab00342fc92fc87631a442f5436f887e0dba1d6c7c5057501de0068cba804b0094006c00d141a01da1cec4910036076c269439b84421b844e18cdb0f421c54737836509fa1084670878a87331d741074219843209d21c1cef3048901de1c1800d00ee002c1c1c00d1ae63bca1c0d02d15090dbe24884d4827b0f040ee80f102790d1e451895b13690c9e10d8c0485fb081c0af42eb8b7a18dc7d642e98c6a18b216bc55d0aad057e16b862d02be006a126caeb0c51079e40b852903cd051e19c8f7c801f1cec40e82fd115224241c4824d044d0036006800f028e0912156c253055a234a172d00314d626420a3c147001f003c43b8f4e852f2f8c2d8424b8ee2520a017c6870d1200ba116d5311409058e4be8382805f021c0e3892d0609003e00681630376003c1a3402d8f2a1e4c50e942d209500ae017802b005a47f451e41898a4a006a0b1c00f028f003477941458676105c8998d80824f336cafd899081532d2c3a98b4080630edc8a840138bf22caa007c88d001e15141fb80310026211c0a28656802749240dc833900421de400681bb0616046c0a381390dbe4afc47f80a9082e06242de8983102625dc009812713f6252c63d825507aa0fac7378149020e44c449088e68063002c007c00f031205140b18030828b492444692bf0dea212442381451d4e092c7544163801a544c0b18189001e49240108779001a4afc7e8915903f200844fe87dd103617e45418b7083f320cc6348be501ae5404662876f2b1257fc1c488a304a61ccc397872d0f9e0e120b1c00f028f1f1437d8795028b223442384cb1091035e6348be50ede03568e689f2801f003c018c00d0429003e116800f03124afc96f8fd1111a003406a8a4516ae2d8459f8b5f0b7a4924424834118321b9c4f88ec1165210544099623143e24bc4fd83610062253c12a829681ab035c116800f03124afc96f8fd10d660034924915901aa206c3a581450b7a17e47b38de12a02288449989830dba1cac39091671695051696f8a4d17062d0c5c08b2d0416514c20b9035186e37845108f57028a051c0a4825305ca23da06ad2df1fa227fc4fe82e901aa336c63486dd0ee2540439095151fea4cc206ad2df1fa227fc4fe80d518d22f94407876f2a023314aff8389239a545460f804103f2228c86581010dda229206bc00f1d0a062495f92df1fa20034924802122b2035c5228b5716c22d7459f8b2916be16f44d887b32c4624bc90387a10f3e0954821868b0d1a2b7a06bd15900423a1496f8fd101aa1f742fc881b0bfa16f41758b41132225ac72c8417127a287c497868b0d1a0d8ca8080d71159035696f8fd113fe27f463494532a0216f49839514801f4afc7e8800d042a223400787630de624ec71b400f801e0034924915900424b7c06a832719b6206c96f81630b7a17e44c88b6f0dc21c243a08b4c864f45640108fca82c72dfc3ac8b6881ab4564010872925be27f46348be51a8a47344f980d516ae2d7459f8b290b7a28c206ac3a10e524b7c4ff89fd18d22f94a808f39198a1dbc06a880f239a27cc370910c81ab4b7c06a85bd13220d0431540d592924b7c5c18b430f760d0445189910f9e184c06a400f911a492432b8691001e57b40b142eba4c62cca174c83313fe27f4634945310b216f4abc933084970bac6af879928f2157a11bc76b0a2908b692480208313195c65b418390661a2c2c5861682cf1a442f44165807e0b820abc3a11d39042e2fc8b708163055c31640a9906a43c2032c6b3136a2b3472590f0806f0b040144019806e1f02007c69101510036125800d0a8a34341a9816503720c2c03280191fae1bd405888ff0676105c41a846d001e570450f894907d60a7c3cc87951abe1f9c997871f0a1a157a007c165001a06e418580b111fe105c19d8d0d00ca006437a85450cba0e644278ea7073a142c085835502720c2c236883507fa003c49e87b11b6d042e37a87710eee16246a0815713ee18b492292f1040d02c6686806500321bd4006854506a605940dc830b076204e405883390fea0d543b885890e3e08dc2868eab25910066005800d9a1a003400c806510ea2fec6068ca31d5619bc17582e90b762f1c400852d0faa576400d946b1851006603286f3001a21d471a87631a6d00360068b55001a3434af7400d80320e6c1168d0d02163fe403281651a1a0eb40b3892f13fa206c2d381230e9600346c0932f1a82084c82c8177a6b61c820b3c1651a1a01940b386831066413a0b3c3ad02ee2d1c3358417001a206c3b889ff13fa336c63483611d420dba085c0190736) (ReplayFast.packedGroup 6 0x1792070c2bb149e1f6c34b815e805700ac0709409001a09845d54291801a05ac5d540e1801a00ac0708bc1009301244b141f78666069a070c00d01c200ac0fb876b04c20a144b186fb0f8a015a130c09312c508765688b5483ef038401583330ed605ac0d3c31512c505ae3b589630f8a496a070c02b01c200340b5819f8eb22dda0b5c00d16ca1dac5bb816b0cfe0a3c807416b804a487440d40e1801a517401fc00d06661dac44c925b100a2ddc3d895f70eb2033440d94d316a100ae062802b007e2eb206ac059043a0c7c665836909660cfc0e9929701c100fe280800d17562964009881b199a00fc5688b5c807f00340128bab12c61bec3e28b1b05f22d243c9853b0f2a206c4ff8c9d10ce499452789fd18d2263c3bc8a590e5200fc5cc863b0d060d443f88c910c360c0c56a819f0032159c2c1855f04820ee201fd28f113200fcb3681a680570314009802b0b3a00345e08b2522be27fc64e89c319b6088406a816589922d9a06ac025001a2f04592915f13fe1e745dd86fb0f8a1e4c29d8c9d0f4e1ea45368867103a24b450288b30442172425190bb16f200948af89ff138632743d387a910ce21cc4778765131e336c17c82210b66012c1eb800101920d844ad8841236102d644c95952cd900ae0628165016a1404394881b13fe33344e18cdb00562b44012881b13fa2f946348b11091e05f205ac00d004a059406280130b9229a42cf8b2328de2d9440d829113fe27f45038a0907ba270c66d898f18d226ec45b876f01aa05ac0fb80b5039a038c341836c82d700345b28f1d0d850356012805b0ae215cc2b6871523fa203437286e32362187447680b3114902d60068025103627f4634876f141222dc4ff898f19b6270c53480d503ee10ac8888dc106c21c5405a816d02e6204419e816b095a186426e84750d162f4a0fbc00d004a1dbc5348a850e2626f4abd881881ab003453480e301a9059601280c50e52004c2518501103627fc4fe8a071386327466d8c6917ca26ec015816512c61e743d487a70006219c1f786fb0e7605f458787c52722293c7a4809f13e622a413084670b06161c345801b03ee2c6431d86bd0c062b4a0fbc6af2cda076c92581be82fb00943d4881b13fe327443387a7103a24b419187650e761e744fe8be518d22814459822104ea356c9c88249108222a44ad868b12f10596012800d103627fc4e18cdb005627f45f28c6909461ca4a378339272205940048ba1152a1a0c3cf85710ae6405c4bc4165804a003440d89ff19b633f46ad817905be27f46348be52722123c5918a051166128c394817d16ee1e7c5dc89f30c0a522c0b28b0882fb00340128cdb13861724542881d0eca1b8449690bb16ee16cc02583d7152a0e6c4b540e382f605f41b440d5861e1942062cb3d1666031406a83f5082200340128b29166628f459d881b13fa383463487a91a422164662840e81ab2ccc208881b01aa27f2062c0e304d22ccc06281f708222cca0fbc00d004a0fd45948b3d147a2cec394881b13fe27f464e8c6917ca1ea4690885900a619fc48785eb01fe48dc1c5830103ee095a0fec1e106dd031600680e30666128c3b58b3d166628f459d89630f4e37343e285ad24b62cc4062868303fa10463ac8b2a83fb009440d8ca113fa281c63489bb21da1af40ba89a281c700340128b33161a457c4fe8c69167a28f459d80e303fa2ca41fa87a91a4221646628e0d081f19fc01287b100262f94634872912c61e743d386fb0e26278c3e082ef239a45640a8865f02bd07f60718b33161a457c4fe8b3d01ab00340128be518d22ccc59d872912c61e743e282bb164e456423e8d4501a9038e006802516662c348af89fd18d21d6c59e8a3d16761ca40718b2907ea3b443d4840f0ede00fc6628e0d03fa0bbc4d240e3801a00942518b33161a457c50389bb13fa31a43ad8b3d147a2cec00989630f521e9c0718ca10822002459889a30d063bf40ba836d860617fc1b64411801a128c51e8b3b165600fc2088427164e18141708af2882300944d186050785038e0068025161a28f459d85c91082031432187651656237401f860515e6038c1e182e1295d103e0068025103627f46348b3104b6281c4dd8b3b018a1a0c1a88c910f3a32841818019094e428a205c32b0035062e012856081fb0094562401381fa004c12240fd80263bca056c3ad12c5004e0108013023602b409c86df037606e420080fd0672103a07ec025037604e421786df0372226419c840b06aa31cc1e48467082a049c49e841101a23b640c5836301fa24bc4b585bd0d224ba42ab44119fce4bba207c00d004a06e411f830b07b6103c1b1902f125e172c4b5440f804a174c2e694f88817009436f822118b634b44e085cd12d5037601284350c9a03748174405804a1efc6ff4013801a02b40098b7f170e2ebc2028b81165a00840068025170e1d34526881b13fe28144fe8c9d00061e7460b8c6917ca1ea45a18b831b2e0fe4174c02510ce10d43488ca100fe0ba2202c82917110f560128435194205ec60e4013802601ac1ea401380264402085c07f0c59004e056801318fa0fec08584050042206a202c9ff140a27f460b8c6917ca17e45bc8025193a48fc3d48c7d138634741ffc6df1b2e0fe69c888c0815b0fe404083f9037606e42178021015a0fc400540ad8236))) (q (q (ReplayFast.packedGroup 6 0x305c20287a70f52282445b804300ce11dc70686270609010e012874d0dbe365c20280fd010e10c449680431941052e012874d103627f46348a05182e1b7c6cb840513fe1e9c64e87a917ca0704594886707f1014e015812502422ed4029807593fe05f2029c02b166a2d7c52e86b30026172464e87a923761e9c02988c502f62a82029c02b166a2d7c0098c7d004a32743d48a5d0f4e219c43988ef00a627a43b2873b19b610b4888879d0006263c4e1881b099227f45048ccd043631a445b8aa512b6062c23a89911cca0cfc1eb868b004a206c50d89fd232631a40a580750a7e187a092c02b00260594012827b167a29b40ea86df03d21de402e8333113204840098125127a2de43028b0b0792078c1ae8c73049a456420a846716a6340c1c480ff04a64bbc41c80d100e60d8c165892f128e25ac3d385c3036104960018b53049a049213dc1d50e9a07a402e81210056004c40d89ff138634740b280250e9a1b7c40d89ff193a1ea44fe8c69140a305c6cb83331132098413d88671182064c346962710b6119c17a8301a77238842dc959c85eb31cc15dca8b168109ee1308b27049a3bea130c0250e9a206c4fe8c69140a305c130842723a9098601287a90e9a1b7c6cb88c108fa28aa0eac1e900ba0ccc44c81210056004c59a81d513fe000c1308b4b0ca6023c03f96270c5a029490586930aaa4fca130c12100562cd402e801318fa00940018b4b049a2c0c64e88670f52336c52e82610f4e1c343898e1713a9098652e87a70eca009452e833913220c9c4ad424d91320f241ae92ca83d3258c09041d5805605f663e881a82cb194c0a6c691049a059a0a0c00d004a336c4e186df0e9a29a443e88a313c20f5c4c892ab12b6086c0a04121801a00ac59d8013001a2ecc3a68bc1024200345bb81a7004a00343bc8bb30dbe1d3440d89fd18d2281460b8d97080a2f944ff8cdb1386053438a85b30ae205940068a6910fa228c4f083d7072d053600680250ef2263c5d986df14d2086c0b2887911460534477895b00b615cc4c88e550ada02f20b2c0252721053611181e8824300340128bc11036281460b9403276202fa02ec14d0242017401592b1002621344ff89c3193a336c0be8b2504420594012884d13fe270c5da8b250442316c9588c9d0f4e000c5a987a91a3a281460b88b309460754433873b124e42ec5bc85310f190756329808f041905f602e8121029a00ac42689ff193a1ea495889c31a3a282445b89fd17ca31a45028c170006004c0be81d504c22c3c58882e9085a062c07e4261804a32743d4800319b6270c11084c9167e0ba41ff41d596be2c741d491ba82fb009442689ff2562270c68e89fd18d2281460b889902fa1b7c6cb81d5041b04640cf41d5804a32743d4819303b61a7446086d510ce194a0cfc8992c4e1fec3fe85b7081505f625192b1109a27fc4e18d1d13fa31a450288b3163a088417a817d034d0536090805d00564ac40098a3d167a2cd440d8a0513fa1e9c60b8c690f5202740a68b27033e2ca40d381c1804a206c4fe8c69022a1c4c21891d4833f281460b802b166a41b4958889902321f7ca8f85190f62583496580b50bd1053659e802b25622cd440d89fd161a2f94add412192c60172056c95b12510176006802b17822c8c9588013109a27fc50289fd1412270c66d88b3182e31a445b805d004a00343bc8bb3164651bc62d85710dbe365c2028b3b0d6617240568b51029a2d94090876f0ca6042e348810a824321f44f087ad08520c7c5618a3f01aa048413d414d801a2cec5918bb328de316c2b88779015a29a42518260815b003453480ad070101760068bb30dbe2f04a018dda805700ac035800d00ba32ea0a2c0250676320a053c0250289017602e882900550176006802b0332004c035809100ba27bc0534145aaf227fa053c00d174217240cf800d004a32ac5b2806b17721e843cf826914d20a3440d89ff1412336c45b83391c7626440e0842b0eca256c301800080bb00340158199164651bc2cf805d015a2d440538b650856356a056c4211271017600680250b3e0664035809128de2c8c8af89ff13861c5466d89fd17721e843cf8a69051a004c2e488730eca237c4b7833919fa38ec4b5878b0c0a0132024c00d16ed00fe006802516ca2d44a3b81448057003401f8bc10092003401f805d178200aca0d80ad060100fe01f802b057605343b5896302460a3c33a8206832b2d6c23982d8829b1dac00989630f8a057c34b86930b56006a02ec02b04190166006802516ca29a45a894770676105c0ca8e391c9633140a681d5031612b417b8ac1124a0c8402c805d152640fc254426b88e609aa180c28505f100fe006803f0056083414282bb05f3258c37d87c50f2a1e4c9228cf50a290aee015800d041a5172148c00d1f65083600981a78d22057e32983e6818b0034106403f801a031401f8bab0ed60ccc14881a6807f03140af803f03ef1dac0fb415f818a00fc070c00d28b900fe0b5803e818b0034009802b018a057c5d580e1001202b45a440e1801a2c6c5d586530a020be45a480e112c5057e0af800900560aec4b183ad0b4d0aee0068009005603142cf946f001a206c4ff8cdb16a229a425183ad17721e7c130c3391529057e009802b0ca6226434885e90bd61b4488f86d50a5216e40f08511227a) (ReplayFast.packedGroup 6 0x423423890031152228c48280a70b8a26447e684f10fde02cc05c83650e624a7c33940a78d3e0c4442a83888107009444c8b6f103627f46348a0511662e9450d885b0f62119c041831b06560ccc198966d16364a3c88f82510d762c02041c899060101de02e802b0026194c44c81670d221b54368911f03c216dc680852d197a179202ec00d004e2eac02e93e300562d745cc8ba5150600340128bab175a1754650407580ce01fc9658209081a0ae4a1f80730aba197c052405d804e2e640158ba51506003401284a3004e2eac5d6802b174a2ccc52c881b13fe27f45038c9d18d226ec4128dc700ba0d44341863b0fe222e43df8ad50ade1af4301813080bb00340128027175a2eac0158ba5103627f46348dc7166627fc0018b4917ca004c2518a5900ee019c03f92cb1b52423402e84711a8a1b7437486eb1152228405781e9024901760068027175600ac5d28b3300261724846805d08660b746ad405d804a00345d5881b13fe26444fe8c691b8e11c45f28d4510f2421444388f31152241446d8c9d104a281c4dd8a05182e22cc66d84f1148e191c2b7805d044e051c67e405dab62094413c86bd071a04740e84027805601d4013805c80a70ce436f8765103a256c491821b0559009e006807500d61b7c3a68199051a014c015881b13fe281450489c319b6305c45b8d1d12c62e845dc80a70f4220440418b65017e10ac0e6802706c212cc110821b015a0c8205fc00d051a1d3440d86df00d6029c4088bb90f42281460b89fd0f3e1d944ad821b04a63b3c3bf88c88107022c03ac05300565564006807500a600ac00985c90e9a206c4ff89c3193a34740418bc1167a2e8c5b38003104a1e9c2cb938916a618d431d807f014a18b42ae943f040e00344ff8bc100062d4c21682bf0826119c2fa4083801a00943a6881b13fa31a45028c1701062cec5988b290f52096c0ef80fc810700340418ba116ca00943a6881b13fa31a412d8603004a1d3440d89fd18d2281460b86df1b2e2f944ff80bf102211cc42c86c71a0502fe0129578807f0034a3b88bd007d020e04180250e9a206c4ff8cdb193a209421a8b5b1942010c11080e2810700943a6881b0f5227f45f28c69140a305c1ff407580a600ac00980bf00ea03240a58ba30e9a206c4ff89c31a3a27f45f283390106066e77f82550929020e006874d103627fc64e87a9104a1e9c40e89e912b21d9438980032712009436f874d103627fc4c88b5313fa2f945028c170ef2020c23384910712340c2c1825301761f0c77488a481071d342518083090e0e2468182530176256c452807f00ce136c15a40838ef225cc36f81930106589c3e18f490e6a3b3c270850512b60ca20a5c74d103627fc4e1802b1a3a00943a6881b140a305c4fe8c690f522f9419c83d507fd032601280bf00ea1d3436f8053103627fc4e18c9d0f5200ac68e8a07137627f45f28c69140a305c4c780130b922cf459887a71b2e02740a58811019219243ce884302de05d40bd8d45115221e40ea890512da421413482250e2a137c0cd41e98aba19fc2ab41d590222c343ef8251071a138405d85c682f7009432486830b86186c35e85490bfe0a5a0a5c02500a62cc459e80750e9a00ac40d89ff138634744fe8c9d0dbe02fc4c88337019239243248b2712c6210c20a8fad028301fc20689bf0922081c090c55b0aad032659e874d10361ea44fe8c69140a305c0128b310e9a3bf407e4075817e00ac5da80750242004c2e4802b00a62cd45cd8c7d004a206c4fe8c6917ca123c0128c9d0f5229743d388250e76279440d89fd18d203243ce84e6819332743d48a5d0f4e2094439898f00061cec4f2871311d20504842890d0eca23740648257103627f45f288e310220e3405d8603020d0506012881b13fa31a434183510f3a171431d83030f8216348c9825e819320440a380c8824300ac0298b35173631f40128a5d103627fc4fe8c9d000631a45f287a7104a1ea45a5873b0e262794090833913221b7474286e113aa01fc27381250d0e123c7324125804a286cabf87b1015e15743cd8557057e081a090c02518d21a0c3ce863b09ce25e205fc00d004a128c029802b0026172459d8bb317422f043a686df103627fc50289fd19b6275c60b8c6917ca365c202812110224aac0a083dd024a351443c887d010e42144c08923055202fc3bc80250e9a206c4fe8c690dbe281460b8d97080a2f944088d4510fa278443c895511be27fc66d92ab0f5a016c21c8363028f180c3c540bf801a00945e08bb9280602fc2708d8c824b0094006874d103627fc5028c1713fa31a420286df1b2e2e8445c8efd02490506006802517661d3440d89ff19b6048440892ab140a305c4fe8c69080a1b7c6cb8be512922e845a891df10f2021c4778923291602247db88bd1922094c34c41258b860502090c025001a2ecc3a6881b028e27fa033c65b07e5014e4f7805280bb00344148bb280a70094090805d0d6600ac00985c9024a014c3a6881b13fe270c64e8cdb1a3a1ea40338b3d16ce165c3d3814b1dea23120a5c0250e9a206c4ff8c9d0f4e1b7c4e187a919b6219c3b284c90436256cabc4067804a1d3440d89fd18d227fc134814b0ca6010c59480030f3a2cfc5b0808f00fe18b4052867f0d26157442d801b287e0c62021c0250e9a206c4fe8c69140a)) (q (ReplayFast.packedGroup 6 0x6e408d814b061a2264026800101261bec3e2835500a623fc5278f49013e4994b368e2100524a3c26686d480a708840018a5708fa244c50f86430a26077c14b802b0d1a41844544001802600bc013814b023601343d387a90ef206e418685c902721b7c0e381b106720a4c0298a15141e24cc6ee8dd504f231a41f785c50b860ad4443845b0e26086c4d4800080a722641ee81390ef2046c0a5830d0866208c20a80b500a6056c126911f138e0464198808c80a71c4c14983390dbe07dc029893d139a07520d8c1b902960c3447f83cf0676295c50a8a0f043609e44a385c30361071e08d81390dbe052c3d387a90ef2128c18688410c8600ac38981c711fe0ce4149876d06aa09340ad81f700a6182c49e8a1f0412471445441f784be09ec12a8943182e075650f91c507de221a0e3c6df0006273450f83ef080a11f445480e58d1a144a026c8990ca61a4403a86d50c5a33e42f5402f804e0204017804d02da009c0a585450372046c00980e503aa287c00181c683ab004c013811b0a8a01340b6802f01ca0c2c2a2835302da07da072c14b07b60c2c1a981b9061a172409c875101ca288450f8a271266327445b87a90f4e20940ea88730e22249c46f836106d2102419f907c81cb0c2c1a9813902960f6c0dc805d11fe052c186800b0e22039433f868300fe18b431a833907cd00be026816d004e0d4c0dc802f04b6287c11b425b8296000c20588ff01460c2211bc02706a601340b6802f061615140fbc1b900ba071e47f800b01471f1437d8a4f0f26015c922823680bb096c0a5830d0676000c71c846d1c9624f44af859321c22a7405188ac805f009c2a2811b002604e402e800b02960f6c18581b9061a17240178a21143e289c4998ddd193a22dc3d487a7104a21cc46f83f705c63c941a6402f861615140a5830d0f521e9c072867f0d06019c03f862d0aae18d432f855d237601cca1f8a151432460c6ea88b708ce10140d1802e81cb1e9c3d4825b07da551c0f080e5038e22a43d8871303aa0ac450c85ad116e28da0eac7a90f4e209439d405d82961e7402e415d8f3a0c22026c027023601341ec81390236052c1cc81f706a9007e001893d003e1cb40444005800a052a026c0270016009c009811b009a04e42a2835303720b9403a868306a6052c31d87c50df6046c0fb8f49149e027c3c983550a760884014841507ce208c4088a0f12ca0752014c6fb02ba1d2435486af260a124401442e5804e052c47f80130236013409c81f70011009601282e482c700940b14127804a049a06bc02501ad0a4e0128292836300940d8412d804a04b20a1c02507c90036006814288670094433442b804a2142214c02510fd10860068608883f003431840e5804a0392137c02504dd106e00693d0882f003489c4041804a0102208c025130d0f0e01283c2881f009454c440b801a123201ec02500790ffe01291cc87f3009462943f3804a2b321f7c0251b2d0fb60128dc6849f0094127431d804a0c7212dc02504b50fae012958887cf009467b43df801a3c72060c02501810f5e012900287ab003422843d3804a588a1dcc0250b1d0eb60128ca0875300343a2439b801a16821c2c02507090e5e0129500812300340484389804a40ba1c0c0252bb50dbe00687c686db00343c84365804a37821adc0252a4d0d66012957e86a30094706433d801a0f7a194c00d21fd0c9e006940286470034726431f801a0f4a18cc02514350c56006948a86230094a6d430f801a51da181c00d274d0c06006859e85eb00948d842f3804a4902174c0250d710b760128956802f009400b42b5804a3512156c025227d0aa6012893e852f00946624285804a3f2a13dc02512d109e6012898284bf00944094257804a25aa12ac025132108fe0128f30844f009479c4209804a33fa102c0251a4107a60068a6883c3009442b41df804a21620eac0250c2d0746012861c839b00941f641cb801a2ee20d4c02510b505b600682848297003411f4147801a2d92098c00d167504960068b08824300345c3411d801a2eca071c00d174103260068bc0817f003433e40bd804a0faa05cc00d08b902b60068baa814f00345914077801a2d42026c00b0a8a0d4c0dc85c90ef2017403a8025001a0d4c2a287790dbe08fc18687a7009a28545078a171baa31a44dd8d97080a01dc0418887134206a400680250d0608fc31d89870d7a072c3034083804a3bf203bc02518d200ac77e88a8809b0094006823f0f4e1ea41a9863b07ba1de42a2830d104a210c01581a9004a21cc47787650d061b7c02689b9139a287c6cb840510b6201cae288a8809b00944b786df138601dc8018991009a516c4ad4077931e336c4e180bd06b60d6469a91fc80eb01d403f84910d46048202ec00d004a1b7c0dc823f061a23fc00189cd143e365c20291df010e22a4491802508460cec3d4802b104a1924507902f19ee251c0b682f280571ea45f34027801a009c5d58829001a009c5d58963004e00ac5d28205004e00ac5d28a83001a009c5d58b3300062d2403b8b5d193a165c2b9863519b61de4009805d27c629641748ad505ba40441b44077801a009c5d589630056009c5d28a83001a009403b805d004e2eac5d6802b174a2ccc52c8013103627fc50289fd199a327466d8003182e31a45f288671692383c5b780830d1a) (q (ReplayFast.packedGroup 6 0x1d2c3cb809b1035004644c801125960f22016c005005a00043798763006a1a4421783b10ca62b5c3164035a96e01141d8402d806a01642a2802d000a0004069800a806b015c10a803500ae435201ac05900ae0004383812717022d7c08e8a5d2a720b6455089330ba609ac01a8596824f015c034800502a2016402b81650bf22d545b9842d0dce54b450f8339024d05963598b5704164e5c2168b690ea6206c18c8a0513fa282460b8c69116e4e3c1f5818b1369054602c802d000a0004069c07f0dea1a4431685570c6a195432c801d0aba054415c943f0f622244209841508ce30543bb800e80b300b402b8005085e1a4444c81e326ca1b542dc85b7003a4b2c2489140805b015c0698057000a1acc02c81b9027206ec47f80dd0016000437a81b91132052c0018a1f08fa077c3d88a9b005903760a58003143e257c211833b061a0c2c06e8a7b08da38e40c584ad052e1efc14c405980ae016486a415586a2395c4fe8a090c96017663488b70d8622f456a405980ae017402c81538c5604de00189ff103602de00f93ae80b304c402c8269001d01ee59f8b4b00622c3a02ec05721aa015c034800500ba2264348805700f6026c40d874b085e18ac2ee81e300061b5450f801d066211f4acb87fc813727fc5028003182e2d2c58784c7169901ee19980010ee2001444c8eb52cc60c5c639842e80bb015c000805d166a2c9c5958753103627f45f2824b00eb56ec586405d80ae0174034c3fb0241017600094830e96206c4ff80030c55015e0b28004804f1d543a98b12801301ec7954005804e15140dc830d0296000400287630de6002418583f706723f2455940098002009c0028057001201a447f405780020ccc02e800a804f3bcc04d80b701c62cc402b8b5b085a2e8c52a800500022db40138b1900ea1d7c7fd8b9d075a27f418e864318d2206462440278002001404d805702da009c02b80b716b62e8c52a80e31662001439480010e0e2d1c1f0800305b2257c083c93304d502de7798fe3052200040028e350136015c0b687630de634f42dd834f0c761a0c0b68d29004f1d8c71a86f31a7a009c2b18c2720e9026e00080050136002403485a681373bcc00280011c6a1bcc3bb865f0ec634f4708820702a6006a02bc0571de501a63b18a0b20e9015e000800500ae00240344075a2e6287482440698ec6048c2d3938310f5015e7798001000a1d8c3798e3500ae1dda02ec7630de61f14272405782460a9c1e581dd01e6011409b400f87be0cf2002c005001e0912009c12100062d0a007cef3000b0004007814b061a06e42a28139000a0d54009830b005f09440ce4013801e00040dc80050012151447f813906a6002c1aa8001041e1d5c25181b9061a052c383877900ea1a0c31d83390026288450f8a250c0237746ea8c9d131e26ec5f988250fe20ecc242848315aa20342b7938f04ed004e37a81e1005e06a2002c3530a8a0014185801311fe05b400580278ee239cc997850d00ad004e0a58003143e0172002c545000a004c005400586a623fc00587710dea39cc6a0932f0a1a00143bb867f0d06197c058400f8002009c034809b176a03245d18b3d16ce2c9421680310eaa0eb4324864701922d9c4ff89fd17ca281460b8cdb176a2c943aa842d14da1c1c5bc8339156e31b40cb821715aa19b4007409b804e01a404d8b9b1662038c52a8b5b163200c466681948137009c0048069016e000404d816d13fa31a408389fd18d218bc2ff952c820f1ce43d881e103be19fc341846700fe0b5c12c40b780021c1c5938077119a2cfc5208b4b168e2c3c3aa8031075a27fc50289fd0c92191c66d8c1718d20fac4ce8b4d15aa1bd46e98cca815f197c0394069804e00240578b3d16622cd45868b2700d21d5459b925d10361b9c633951e815f3fe40138009015e0ca4071811d014e026c3aa8a05182e01a473b81ca80d301a403a40af8b4e02bc05b8b9b0cd62e7458c881b140a305c26340b78136169c0578a05182e18bc2ff8585098e2dc2057c001094601d43478069173619ac5b68b192536206c19c8c6d140a27f4a3088b3182e31a45f28483090a0ee41c68a4710f209d409588e70426041c5168bc7015d01a600080691442333404dc81b0bfe16143aa8b7080d31a0c37a8c9103c200be1ac84670f62499404f823d178e33cca1f843f0819009e84d80e1000201a40b680270b4e00bc286850b287e1dc46a094fb065e01cc0aa809b0245015ea1f87710dea015c3bb8d412c4e05540768c5c80d3000405b850d0a16048c1e5806903471dc43bb8d412bc901a60ee8068816f0004017c77110f6048a009c3330ee21bd473980131a824cbc28687eb287e4b2c3bb81550136103402784c10535009e00189ff103619ac2ff8b79003e2dc2009c6f5043d0006013800100d601e2000c01300021d2c01381b9005e151405b830a805f00bc013811b029605ac1cc83548027009c000811b07b204e2000c001004e0c2c2a281b90236004c0d183550ed602de005830d0296145c0ce40998fda1b4a046d2651495014e380855e8027009c09c811b037200040178013061615140a5830d07ee068c19c8293033a2a8440f8ab304a602dc11180530b86256c44e89290642479c4af8c9d08662ba2029c65303c9013604c87c91c410006013800b004e1514009802f004e) (ReplayFast.packedGroup 6 0x35044a880ed0a1a4d6c3bb4025885a2be451a8753004a079203acfbd15ed01760008009002a16f42fc8a49103e2d5200acb69002a1d4c89040098ee2002443d86650cd2142c0d14057838222a42b8856d11d60bd42eb401f96ae293458a842d0eaa00c41d689ff13fa28243208cdb18d222dc1f5876f01aa070200acb57149a2b42009c013000600b40028015091600d401f9560802b004c000800500062de438c8b79002a07d49478331003e4ffa009c003005a0014009848b006a10bc01fc69d03b6226408693650daa06fc2dc8185083d00d634e81db1132277c36a91b32c09004e00180050002004c0248151009207d400a928f0662007c093401380060014009842f1132078c27f832b18d622ec20a8d6b228a1d2c012c6350759004e0028899000207d40098015251e00fc198874b103627f4634801f01a61b349dc87b11e52119c14484d0803f22640f1963f18d6135400d966d097d00560fa88991a8e425c2ef801b092214b4195899f03fa388a009c8990ee20934199803f1a8e425c2ef81fd0a5a388a001c02d002a052c18681b90a8a04e447f833b0006108c49e895f143e004c1858e3908da2acc3df84ab05b6045449283fd0641004e00a88ff0372004c01680050002076c44c814b000624f419d81390a8a1a7400f842f26ca043401a86d50b720ccc41c841e803f1a740ed88990272151404a89df0daa19a49478fc30662026c1aa4015802a2ed406480251679005600a8013032600b402e801f03d204c408e8147061e0cec0248753103627fc4fe8cdb12920f5c6348d81028a0dbc23f8e0f03e205245e9401f80ba005401680010e0e007c51e80571669007e02e801500021c1c001895f1fa2007c52e8b5f020e0b6202ec01500ee2c9c5208b3f0152206c6668fd105b100560098097000a000444c8015176a2cf45bc85f90c0a2e24585835d0d3a04343d5935b0bde01b42968d010eee2f1c1368b24802b004c0028015164e435459a81db113200045958753103627f434e8c6917ca277c36a94550cd21bd4add8777161900560098005005a000400a805d026e01a202ec1db1132025404b85c900ba047434e89df0daa19a494783310136029c03a8c19082a072c6a586f50bde2bac29689f7178d026e3b887770dea598a03ac049014e01d4093405d800627fc40d874b08460cec0ed88990d3a1b5431a838901a2054a00ac62b00ee2d2c0ed8899012e0004054881b0d3a27fc36a8c9d0c6a19a494788230662105402e8d4b006617ba009c02d000a1acc009814b061a06e42a2813911fe0cec001842312be287c00a80b9061603742368e4b0ede38e40dd8a9d15664c7c25582db01a2084c0b9831b15821c4c97b82ed0c820a7c5384015800200140dc814b000624f419d81390a8a00d43b88014806b3f0c1aa4015833e002a009c02d000a000400a80350192004c0984075867607a408995bb127a336c4a483d71cde0d8c6f7821702921a04891403fa51e0cc499788051e321afca274013823a01243a98077103627fc4fe8cdb129231a423f8e0f0026051c01f876f14fd004e08e80490ea6206c4ff80750bf2004a03ac11d00921d4c40d89fd17ca281460b8077251e01d420a809b0ee256ec053409b9132067c164832280eb04740248753103627f463489ff12920cec60e80d10bc2054c38b847d03be02f43d88085064d00d600a8635000a000404d8a3d167a2cd45938b2b0ea6206c72b803513fa2ca459b8be51132589c54d80748137005431a809b176a2d4c5bc84230ea60eb204dc0150c6a00b4002800101362334a0283ad141e1d2c0548a5704261c8419d894718d21b7437a82571012184c7e893a4813718d404d833b08460e241d680d10e9602dc0a9c899251e178419888051e321afc9a6409b913218d40008b4b168218ac3a986650cd24a3c40d83ad0662105402e809b0dea06b43bb80d38512136204dc2c90135017644c81e31d861354587846722b2518201ac81b075a28144fe8427182e31a423f899c802b00b40008707006a005451e8b3d02622cd4593805796562ca43a9846d1036395c4fe8a0906a2190402e4015802a2ed4064802596a62de400187532275005601a802d002a07a408e814700ee0c3c024833b0ea6206c4ff89fd129231a41b683871c1e11fc7258613029200944514015806a00540a9401f800627fc00f881a802b233401685df01a245647e88363071224bc63d8c69128e089c306860b274a097c5a58a41002a2cfa01ac02d000a000444c8035167a2cd45938b2b0ea6206c4fe8c691a2e177c2ed90971a8e3404286855f00ae515201ac005113200b40008035176a03245368b532c822de400184230ea624f44e686050bf22c2c5c490971a8e0d742ef852d0abe006c0048f2b01a2015c1778b2503da2eec5f986e7105a19b423d83cc806b00b40028001006a01dc02480d302a317e409040d3809222642ef85db212e351c680850d0abe015c0e580d3024f181409240d3823a002460c80a6806b001444c802d006a18ac001842f13fe287c0f1881b0daa1d2c33f819f03c201667b385f9041500d644c80010bbe176c84b8d4701a23404286801b0abe0cac01a82bb0676000c2118a1f183a1d2c3fe87b1062e078473a867f227a17ba02bd6270f2e0af4a5340359132078c3d580091e561b6c0f582af0fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac44ff8a0513fa281c66689c3193a263c60b8c691376347402f806316962d4c5878b471692383c3d38e770f52020c6318d430c761a0c460817502de011202fd2b1109a27fc4e18d1d13fa2f945028c17193a017c03a8bb51746290c592878d0dbe0d043d38e490f52376c5f9873b0b22279a03ad2b1109a27fc4e18d1d13fa2f946348a05182e01d45d295bb163501d664e87a900ea2e6c20387a71c92477c1a083ff0d0e2b7a03ac7a9000656ec58c405f80024ac442689ff138634744fe8c69140a305c5a58b53161e2d1c5a491fb04a21ea404183ed26c623043d88649075a0cb420a8431230e2cfc8c495a880ab047403b80c9015a038c18a874d103627fc4fe8c6917ca077c8ef8603008100561348015005e31f4000841d09463f4440d8e5713fe27f450483510c6a270c63488b71a3a12ac25686c30ae61cec16e8402802b015402f801518fa018e40d89fd18d2018c5d6901f1731018e40d89ff138634744fe8c69046209845cd8683080d017e0008b5f16ba2d9cad38a450e9a47fc1a0863500c6109c1d6401598fa258c00083bf04621de440d89ff138634744fe8be518d2252402f8ba5173211fc1f691df068202247db847d1152094c21288eb123a005202fc0010ef2206c4fe8be518d217243d4805f082a109c0d98817066e018c5cd84070f4e477c34383ff1cc9018e40d87a913fa2f946348a05182e0ad407e405f903627fc64e87a913fa2f946348a05182e25241d6857300be3924001881d080e27a4343834107fe1f04291405f918a05c46f7405d800203d48ff865f0cb61a5202ac02d167e2d2c5208b53168e2d2436f874d10361e9c4ff8a0513fa281c666898f182e31a44dd87a907de020c4608649075a258c3ce841502ea05bc01f8683008b05ec207403f80020efc0d98333102e3cb48c387eb0aba27dc1af927e807b196c10381ee805f2d2c5208b5300862d22016c357000100a632086430e26277448d8310804b1a4400e81ef02b1008601482bf0485007e24080e4802b0aac01e40138bfa0482008cdf10dea1e54004800f85720072004c08f0402006a000c0210001000e64e8e4923be03f2000c0010102000a000c00113de000a000c00102450016183800e800300240028ef30002000c3e693cb0ec601146b18055012a09fc61a818701d204ca004c123000600140cc806b0022004c0a381cb023a029c19c875504a200c450289fd182e2f940048e98802700440028003033201ac146801327e2431c19c842d2a1a1b9c2158b7d162a18ec3aa83ac80270044089800500060664035828d0b9218bcaac8027284e27fc64e8cdb08660ce462c8a911aae23744ad878b072a434c588401181c2556477980010ee209a40898003000a066403585c910f6143428581a302d201b407990690bbe18d40c2862f0dce0ce4009943f0021004e46681f306b60eb41c483e7127a257c05487530f162d5446f8f65066a24ac16a832080234de483b40099c020e32002c08b00070004001800500120044217869d012a1d8c37981d9021a0b14745872100a207fc09a9171159e063404c86d4802300043b18f070de657dc00d900d060e0004007c76300be1ffa004c7630de65554004869d0bd6492c6979048801337143b18f07245657dcaaa86f3018e032c97b85df0bd61afc6744003805a0014000800903721514001830b00161bd409c830d0296003c0dd85bd103d003e186814b005e07941aa86650cd21dda001c005001204e42a281b9000600b4000800f085e06ec2de8339002212d412a83090dba472427f848b007d00464e6893d041e0ce4008835517e61d5c73b8467061200fc37a91c909fd003e00080050006002401a80d300150026009802d0172002486a8009275e0024009802d000a01a40078027103627fc64e951315960052007c05d085d00260098003000a00040048131166a2cac1fa8753103627f463488bd1e522cdc3d886f51e92499406e40098002004c0048a5d023a2d7ca9c82d9067237746668ab30716206c10980ff0e9605da004c005003e004c0168009004e003c15b881b13fe27f46668cdb18d2383c012842d12062b42012c027103627f45f28c69140a22cc028819316aa2c44636825108e2291c031812b01fe59ac57b4009800a004c0008009082e01d40128605016d007e009802d003e02e65da80c9167a2d9c2168b790ea6206c1d689ff0c6a18fc66d8b890bbe03441cd401f8006007c59a8b2b0ea6345c40d8a05182e2cd4002800101a64cc459b8c710631007e00980b9003e297408e8b5f16e22c747fd8ccd2a720b6200fc0b90026000c01680050002003c00f842f004e206c4fe8c6913fe336c66680d300ea10b41f58903058e556c16c40d3ac4e034c7a480dda5ee4c043eb80ec803f1acc08980dd003e18fca85842d075a17e466440dd8f560b2c06980d5085a02dc3a9881b075a27fc4fe864119b631a448183eb038103565aa8b1116c21d4c1168ffa81a71bd4b1392648173001405c8b711fee000400493ae8173004c0168005000202e40a380490ea6206c4ff89fd1412336c63488b707d61dbc08a88f3124a049c0a382690d66044c00483df02420c1419c8fef03a502e602e842f00ba000403a842d013602de5248473085a087466681e5033a206c31a872d1829026e3b88753075a18d484b85df0bb6) (ReplayFast.packedGroup 6 0xbc044800300622ed45a98b67083a3f441a09461164a34545dd86e708562e246aa8b0b073e2e8c8ab8b7901364c0404b869d006617a2018c02f0112000c7e8803116962d7c20e834100822e0431f8e3108565034507894701ae1e1c11f404180022dc43028b031aaa2c741e18ffa806302247e8802f0006019404a807b083a00c4020881b0196283c4ae8e31196629345c194530d86190c1a08a1f025a5272018c001012a107438387791a2a01540188b15068238c40fc8a0e812b000459f8b57068216f4a30949d162234545b04065800202247e8802f0006025403d80650082206c3a580cb141e32cc31a932f29460b3a032c0010e0e3454013881b00ca28145248a391166347a03dc09500f654545a680a9244101ee0008a41012a02247e8802f0006345403d8b0f004e2d044fe94610e0a26cc634880f10220d0c1a283850f7e1dbc5544095800202247e88003167e0d04a308b111a2a50645108ccd2866206a020c46d13fe27f45048041193a31a445b8cb31c1e22f400f847f0d8615cc330405588da10744ff8a090082327445b8e311966293402a402f812a00bc10a40b188d60712017c02f012a4eba04ec0010dea0cb4a60402f81123f4404e86b3012a02c40638753019625740178a1f0c5617747b38b5516d250341a094d4805f0e5c45e829728321efc751802e819731a45f2839728321cb40ab95148163000404e80891fa2000c37a80b114423334075881a81631a443598397044e0a5c3d887bf065a1e543c989b50aaa156c0c9801b057a0acc00e80b100e5031e04480030e0e206c50289fd182e31a440480c70dce367c45e83ef05fd031ea388b4d16c22984032409d9de602560008003012a00040448003013a2ed45a98ba31fa20d04301946116163554592409d81123f440638001011202743a98b5516822db4075841d1ece1152063c089013a3f440b680030e0e206c4fe8c69117a077c3d887392a2a307c0328b60813b2d2c5af90df1736107435a82e923e5025632991ff012902260448003013a0852061d4950001027605c809c811300040448003053a009e0138b710ebe2c7205fc55d250902ee00092e300e602fc11d800102c20dfa044c0891036294c4fe40b98002455c9808071089a08ec44c8331178e0bb48c38ec72856030c53b8cd92cda1c842ec8d47199e4b3204ec08f024502563488653212e177c2f483490a59022631580890005023e00083c10d9d022600085a722ae4c0411d844d06be0aea032c81b1cae27f4504804118d222dc45e80558d8615cc56a404188da0d42017c18b00c900a6000865b0aaa0eac117837a802b193421388228007005402a80291fa2000c5d28bad16ba2d2452c8b7f18fa023a001c05500523f4400a8003176a2e245a98b670dbe1d3420e83410856206c4ff89fd14120d444a4801717ca22dc3d4879d017a07342818f70800701540148fd1002a00bc0018a5d01122d7a001c055005200bc3a6881b13fe28144fe89c3182e31a45f28d1d0f5201040018094805f3f445a58a41167e1d34017881b0f5209443828a0513fa0d440828c1718d22f9407e81a512e9015600a811d00ee0324056805502421b7c3a686b30682206c4ff89fd04aa16f404a402980521acc04e8ba5175a2d2452c817d13fe27f46348be50082025623e834118d22f9404a90ec813b00a400a809d176a2e245a986df0e9a0d0440d896313fe09542de80b6813b005404e93ae812b0ffc14b8094813b00a400a809d0e9a206c4ff89c31a3a09844b180b7813210ba04ec0150c55026600086911132078c1e082710da9025615a89b4811f055440d4089970231f420e881b1cae27f450483510c9631a445b87a91c9638e40c58da1095501d672b950a808b258cb13880080533bcc00ac029002a047403b80c9014e0c5486c401580524ac440d89ff140a27f44e188b3182e2f9468e8015176a58245a98bad164a1e3425183410dbe09443d48bf303360e346ed825508f6164427080bb148e228c10c88a4802b00a4958881b13fe270c68e89fd17ca31a44a48c9d002a01d41138089011e01040228abb083a18346f74089844e19fc0af407580524ac440d89ff138634744fe8be518d200540d38075003e010458e840707860d0429180891f6e1a2c1ff8019049204044548e3b114101d600081a7094627f46348a05182e22cc9588b4b161e2d2403a86cb013a383c12887a903262bd4523812b1681023e95889ff138634744fe8c69140a305c5a58b49167e1e9c04e87a9038101d65028c1716962c3c263820d169900a600a8029023a032405686df0e9a01dc0f486b3103627fc50289fd182e31a45f2847f07de0d048768089056a0954129834680c7000411a822b251e0df202fc00106661b2c1df828317ae344c2dc8665163e076c6a393b91e8e49fa014cc7d005101165228b5f04c22d72014c01500c6011440d89ff13fa270c64e894917ca347403a8bb5175a0d041eb87a900be043c5b38253083a32cc3ce802880bf017c0004075903627f400a8a5300c5010600f82611c1e4f5c1a0847d011201041eb82f080c700041348b4b14822d4c5a48043167e017e365833300be176c9478963089a06b4145405f80021d3440d89ff13860ccc1df86df09ee1c544b1821324fe42541238ec72aae4d8a022c1a7002b00b402a8015109a)) (q (ReplayFast.packedGroup 6 0x11cc5ab405b8002000c044804501ea12ba02bc02d0c7e16f400183dd13fe27f46668999193a263c63483e31c620bcc3b782df00b5003e016881b13fa31a44ff898f193a266466680450226000c1ee85bd0c7e0f8c71882df001e1dbc179805700b70a5c0608ad50fde15c42b685d705ea02cc06f4057903627fc64e82f313fa31a43b78e3105be16f431f899907c6263c00183dd08ea54e47078056801f00b44ff8c9d1c620b7c2de863f13320f8c4fe8c69131e333400183dd16be039420784711c1e016c34688a912a610da004c00900d200040228009015a01dc06b80a722be27f463489ff13860324180800301ea003c1ef81df0bbe1ec45e292f70cca13dc8e09205042649940488714801f0384004c0e9042a0004074804500ee1404967881b141222dc4fe8c69140a305c4ff80dd0d66000c004800f075a258c20a82df01361bec3e2809f1c3a4644170409ba21a270c68e80452a264ebc3b7809a801f0114089863f0c860ea43208a4d16fe1ea43b788730e2611cc10288f903be074c1e840098002140402292cf0006002400783ac81d3000402280dd000603d4068800106964a3c4b18443277a0ae4ad7961d1122028427988fc81cf000432991fe81cb00b416f800307ba2d5c5af8a790b7a11c4707840f02f205bc34685d703a2080c45440e38f52093c0e0400f92c6105403f800f021500260018001069618d44b1807f0011003e007962481bb3bcc03b80dd000203d400185df178a15fc21091c10a2201b464240dd9de6000400180f501a2000432f865b12c601cc03f874281a347fc000409b886203f203bc00100060d2c03b809b04e601a204dc0e100ef0004001834b00ee09cc10a809b01a231f204dc00100060d2c1398269008a0394a89809b01a30fc44b1409ba21a206c4ff89c3275e347402140779de6000400180450696017a032c0010696571c03f801d0013029400485550c45011602280510002000caa2843b1de6078c44c80c318d6043427f40458002000caa283c108762084779401f800210ec1a581408007000c00f804480731064000401f811600e400f80650002000c967812901c60fc4933896280cb00e400f816d0002000c96780e30252499c2fb805d80021dac6b182a5230e039c02e8303280101763b587fb050e16ea01cc00100060e4c01c8f5f2062014402e809b1132078c068405d874a029a01cc001003e1dac199805d00ee226402780391009017600f80030726031c779804100ca017200fc01f0006011606e92cf0252038c02280e58742544a022c00104e6355407a91ff178a461c97b84e90bd20cbc34e86c10d7e0112071c3a1028d037600183a1025d035e0a383b7014d034e3c987950aaa156c2dd935080bf05fc000401f80be012400f80e100bf000404d889900060e4c02f8f5f2062078c02880d18276043427f832b09b2135c20a92e308ce15f48a2405f8136000c1c980c700464c841d38afa8047000406383331132455c031805f24fe510c189836b0046076c4ef8228818f00046398821018e06f425092e30b72389a065c8990ca6059c6a38d010bb5031e00082c3104103160008a8700da02ea05ec00100a2023c8ff8bc50212196c84a92050cee258a054c001230e157470d409b8006540c03bc0011de6000c1c9812300ba47fc07a8bc505a215fc9718229084213a495385e911aa510c33d401f800217e430281210d960492001c01f000601242ff89ef01c5000e0018093003e01240a88001003e01dc04d8147019202b40248759103627f46348e4b0cfe000c2f485291af6028204dc01f00d2007c04d80010d96031204dc01f01c1025e0009267035e220445340938ec6024c000404782da58c4023409582da011a042c0850179007e0008003003e1d8c049d4a3012501ee71a8763005e01cc020805100f5024e00080410ec61bccb1b91aa80f7000409e80f8803f007c4b1406580021dac1df8bc523fe084407a857f051e0b449028e2d0cf5007e04a806b00ca01ec04985010c56007c5b382cd1711007e03280950126140440d89ff193a01ec3158a09116e27f4634877900061ca400f8cb32a25007e00f863f07522104a56846d1c9612ac2c982f70031024e03d800301263bca03dc003012a1f1403d800100d61f143b5809322aa0a946b1816d0ffa461c077828104fa0dea04ac0030ff21f1403dc0010df635ec3ca89c904821aba018c0010df600c43ca832d1856461ca1580f7185a03ba032c00100ca000a03ac00100cb1f1437d8f2d13921abc6b1855d0ed609045ed4041a4ce0002018c6fb00e2196c0db402f80021bccad540038062105c03280410062000c024802f02a1019601880e080670d047b8838b02061a7a018c001000600c40328033004e22043a580410d360252032c123000200cc3a58031004e08e403d4033800201940208031000601d4440869b012e17a48ab927b00664c0204bc065085d025693d94a300021a6c6438fab0dee21b42f893e52496125a03ac12300cb01940208031000600bc04493af00060a3431580950c7e01d204acb15299e4362044c00104721dc403dc3c50c9e1c82032c0010062000c1468055801a3bca020c08b000500c64148002805f0004440869b178a17a493d8d008007000401780c90112051c08e8003063e345419381cb24421d4c024402f8002) (ReplayFast.packedGroup 6 0x3dc41c8811f012100f6001815d0009009e01e8027000602dc0054025804a002a01ec0cb004f0014013801f12c500ee001800a804f000c1a980270006070a013c003088223fc1a985450272009c1aa802902b6001400880bc8053000c002801302361d44149825108fa0e8c6d58365127a37743de8c9d14421ea43d38e4923be2b7a013c0030a8a002c00181390236083c3a780270212157405496270f961a9c01e855701c253dc0da80d2804f000c00e88ff0236040432d8555014a00fc014813f082a27044a38dee8027000c18640058296000e002800301f2009c00980ad0eb20122013c003000a03e44b180650007010c01d801300060584013403b98fa004e0028061024a004c0308003007600140348057102e018c08e815480c700ec001805b000a01c420d4061800a10bc02b80050252000c01d8069102e053c08e85e302aa18d40574057811601bc02b803b00c2001409440618006001406a8f5e80af00ec00280f900c2172404d881b0076015c10a881b13fa31a403185fd000a2c0c6c58b0480c727f46348a05182e27fc5af8a4516c250643738d9f07de12140b140578b9227fc64e8707000a000c034800f1c6210540aa80fb081a17f49b9846700ae0852007c6f5239201fc012800f05fa081c2ab857901b9018604f809b103627f4634803b000a000c03b816106e201840318071820e4c02030c071008a018203bcb8900ee514a04fc09b013d02be20a83ac8073041c01c810a813f001401d815100060dc434780f7085e042c09180c9007300e40229300813700ec002842f000a02e40914025804a016c04d404d9132011c02c801d0099026e034807f03f6009201dc03b00df001420b403b8076258a032c153000500ee0018069181e00ea010c6fb00b2027c7a4802080ab49940678f49092204f4064808c807720a44b1804300ca000c01d80690136041c347806f0c6a177c2ed804f0e0628b416091c900aa587204dc00300ce019401d800510c621344ff89c31a3a01bc31d864116b62e6c5cc8b1901c62e8a037c03b000a0dc4431800300d20eb420a8159270e587461580e880cf01a4033807f01ba26fc08282fd057202ba01bc0590242122c01b4065800600ec0318035806a0832031c0050245013e0a3807305720fa2026c333009a0e72023c489057e04ca01dc03b00870014217403b92c601ac4b1803b000a013c094403b903627fc4e18d1d13fa31a44b1800301e600ec027804316be2ed42398d431e522e6c3d8928f1e921f5c0a040438006258c40d80f304d20014034806300862c2c032806f01360eb420a8603008e2e8a04dc9630c6a051c2ed90951bd501960028b0b00e6032497b82a08087282445b89fd18d2258c3bc804308e6350c1a886c317322b5408393b680c7000c4b1881b13fa31a45028c17000a01a45b38af716ba383c3d48065118205a432183ad082a180c5ad8047a5ee018c04d800300d2011c0af40658d1a12140d4404f800603cc002806900b2007419980d9020204f40ac81572392141c2a982670a4a124402781451cf20a6a01dc96300060014034806501e6019c03f80dd020201cc20680c90cbe0642004c03b0019001600280030d420022000c29500010586287800082bf060400040cf819e00020acc1b30001055e0eb800082ab0974000400d801a0002050c0a1000102ae055800082a736ec00041519a2a00020a7c6c5000105261698000828f2e2c000414597ae00020a0c2cf000104f61dd800082771b2c00040d981b2000209bcd7b000104d66bb8000826736cc000413188ca0002097c35f000104b614e8000824f09cc00041218a4e000208eca770001043e3588000821732d400040ef81de0002084d1870001041e8ab8000820b589400040f981f20002080c14f000103f633c8000805b00b43b440f7ab66000207ac02d14f103ceae3800081e30c9400040edaa8a0002075d1c1000103a61d7800081cb49cc00040e1a5c6000206fcbc5000103768fb800081b7113c000406180c2000206bcf6100010356762800081a7235400040c981ee0002060c0f5000102ce0788000814f2f74000409b86ee0002048c02d07790226016822480d30d2c000405b8886000202cc43b000101561ba8000808f0dcc00040458476000200ec3bf000100461e0800080130004001834b0012111c77940098006001435080e11052001600280030012016c01d8068800b000c004800516f2016c2fc803b1711003e000816d06961bd403f91c901a62244103878f0aad001600080090112003c3a58027000a0024044800f004e1bcc3a5802f0021003e0008009001e1d8c00e8005808a528c3b186f31a7a0b142f387d10009011600086f30ec656ac07a92f680230114023400f8022000c00480890e0e007401d8045259e206c4fe8be518d2281460b800f16ae293458a8b69170201dc3b7847104a24af45f9880f068a1312007c5f9001d00ee00080f5178a1eac2868e5a803b004400480550001004600080030012022402280110de61d8cad590491c6e011c11980e7003a50b4085837901b6063a008c0030012022402292cf103627f4634805b01ce00ec0ef87b10022016201dc6b3259e206c4fe8c69140a305c00184672a720244aad838101aa54b4336803a812300041a5807f2306009202dc045001205b402d8ef280ef))) (q (q (ReplayFast.packedGroup 6 0x2e41a9868304a20e8c00687b12c4e078401b8a21178e2454916400d80d21e4c067924509224e6406b808c800f000c002800f002e23fc00381bb0c7e0034185803b1966054450a83551bba0ff2006c003002e04b41aa800f000e06ec47f854502720034107805100060944173801d800a226400881e3018603fc086923d09fe24f41958c9d1f5e1362006c003048a001e00188ff0a8a001c00e830b1c7228846ee803b00060c2c00b815107fa0d52003c0030a8a001c00e830b002e05441aa86f50f6223fc007800d00e201145e38109222e03a2006c00500060d4c006868327a6056a00ec00311fe005c05c808f08820d4c012815a802b05b439c400f8006005c00a801d001e002a00ec003001600140018545002a0c2c47f846d083a005c09c86f502a20d541b3844107fa09441b2893d0f62252404240158006007c001800b0006001400988ff003a06ec00b812d06aa1c1c2a281390ef21bd4220825108fa00a42918365143e0e4c1d18c9d1292056c00a842501322b542b380bb004e01b4059810901ca02fa014c0170f620272013c0110189007600180170196023c1a9801d02b500960018017025a0d541d1813904a2128c2a2847d1ee20d944a08ddd0f7a1efc4598a2123be021c107892d0eae01f200ec003003a007e00f800a803b00140018017025a0d541d1813904a2128c2a288ff088211f47b88365127a25046ee87bd0f7e25244598a21084a477c523820f0eae04aa00dc0c101a24a3c3329265057200a4078401780060014009801b061604e408d86df0a8a005c0ad802500660d543a887a9049e0ed400e81bb0b7a18fc3d3802708e60944016873b0e2622a408a81032751009e70787bd1442287c6ea898f03061cd200ec0030236151400d830b027200cc1aa8027002e00740348a2f0f62001c7a4802b026203bc38092648067000c0138017003a10bc00580f3005500b60028431006500ae94781070bb601cc2bb8deb009d009601280278246005e0018013000a007400d830b0272046c2a28027002e0d543d4824f005606ec3d3802d0b7a18fc1b383f704a228bc3d880070f7a100401a868d11521cec1798431142a0a8c1fc4035800600142a282051442287c6ee8429071e03fc131402d804e0096012801c8057000c1aa80690616046c2a2813901ce030406892f70cca016c0758a2f18561ec40038d05112200a63cb919100a5005e0018027003a01a400d830b0272046c2a28269024e009400b868d0d16000c0dd811b0dbe083c3a78293114622a44838013000a1ea401582f30862285421589c50686022461e4017800a000c0dd85bd04d21b7c1028a21143e1ea43d389c504f2327400b834305e600b427d820f0e9e1c52012c0030049009e001801d00d2006c01382450182034406f805f0afe0374210915d01d5009e001801d00360c2c08d8545004e091400183550272019c0038a2e804f000c00e80690036017c122401d80060014013835500360c2c014815b076a046c2a28139049e007435988ff08da10741fe826f127a377464e894912c228846598def0162183c1f940298006009c00e86b311fe006c08d854502260014001830b02720d54127846d083a0d9c1fe8a2f127a37743de894912c2337c6f740278006001401381bb003a1acc00d830b11fe107409c811b0dbe1514220842b0d22083c3a782930052053431a83d519661ef450789b5128e06846f740298006001418588ff083a089c8f98a1f0c6a252408840278006004c002802700360c2c47f803b003a008c0ad854508da107409c811b0252083c3a7829300521a3434588a90056190c019c1c907f100a600180130272046c3a78545061623fc23686df044e0f1c1548a210b8a170c6ee8032804f069c00e40238182049c06892f7021217842768134803b000c009800500360c2c47f803b0a8a11b420e813902360d4c122801d06aa1ea4127802302b6430c9e981cf076a257c1fc8c9d0ae627e2011c00311fe000c002835501a20ff431a905e803b000c2a283530236007400180050026056c18588ff08da1104094903b298a25844ae85730f5219246ee8c690e760cd40a1401d8006034406f8635015642541ea88151981006e001802300360074005842f00b202d4023889900224d942db839c8047006c00e8023000600d4005402380060134005401d800600741aa8027004606ec2de88ff003604e408d86df0a8a110423e825104aa0f4c49e83a3247a056c07f805101850076011801b003a031c21740238006006c09d815b11fe226409c811b0dbe1514220847d00460d543a882511b5625044598c171bb61ec4107811911ae04aa011c01d0045006e00280130006009c251811b0a8a04e41a9863b0d0600f401483dd00d2016400d81bb0b7a17cc1758997141e26dc3d38e310f5203d40ba817902de1af42eb82ad0e1e263c1498a1f0106104200dc00306a61a0c08d86df007e0d543a880430f62006a021cdd703c1006e01f8059008e01543808159021e00dc615801b02921e5a01fc059003a056402a96270916029c0d580d280530e0c00188ff0a8a009c1a98139007e0d54220802902b6037c06880db0afe108201fc0050026000c47f811b004e0d4c2a28683094604e41348441078e11f487685c50b86288450f8ddd193a1e9c72487a900561c4c4a2889d04a6) (ReplayFast.packedGroup 4 0x25c004800700021d8c0178e3500820252004c00100f6001e0008007026e028437e81e6800f000c04080030016002400680e7000e00043e2801a8013000c00480070a8a0c2c47f844106ce001423680d1158e0a12006c0050012001c0b682f90001002600180090046002a004c003000e00040b68009014601e2004c003000a001c1a9830b000223fc20e8009143e32744b18c6300e90026001854502da000402e87b1072d001e003806b0075001e001800501da23fc09d8353002203040008545000e03f4004863b0d0643b450f8c9d29b2258c20a87c517aa04ba004c00701da000c00080790f8a00c2003c00300021fe4005400180060204001800b0006004c00680010012001c00b854502721bd40a891c906aa09941fb836701ee09441078757001e1e4c3d8962706ca077c0c9880f068a28846ea82fa801f2baca16842f2cda17bc086818920b10036001800904890006001800b000e01640048069002e0e0c44c80012c4e076c06684a50db1000644c80470dea0164034879324ca033c7108491098612f42db854f00010026001800b000604e4003801702c20d541078757001a0c2c007854500121a3c1b880f700720d4c00a86830fea1ec44078042801b000c0058003000e005c0b0835501da056c37a820f009604e43ab800f0a8a)) (q (ReplayFast.packedGroup 2 0xf546598019142a377477f400f800600140dd82050852287a006c007085e00140018079000200240b587c5004223fc028806b0a8a1bec00580070376030c00e810d048e1aa4a4f93228017001c2178003001200040b383b10a5614a408690591e6e002a004c003048a001e00380010ec600bc0388001000e) (q (ReplayFast.packedGroup 1 0x342a28007000210bc004830b0016046c03c879d0df61f141f88367001e19fc345868d022e000c002800d0616001c0dd800b0c7e000439488ff0882) (ReplayFast.packedGroup 0 0x10126000c0408003000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h54 h58 h59 h64 h91 h100 h105 h107 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 (R Z2909 u118 118) 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1465,(R u44 Z2241 44)⟩,⟨⟨(R u7 Z295 7),(R u120 Z3298 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z3947,Z982,Z982⟩,Z1550,Z2384⟩,⟨⟨(R u27 Z477 27),Z3483,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1129 7),Z4025,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1327 27),Z4117,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R Z1952 u118 118),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3100 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3883,Z860,Z860⟩,Z1487,Z2304⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3967,Z1013,Z1013⟩,(R Z1586 u91 91),Z2418⟩,⟨⟨Z538,Z3522,Z538,Z538⟩,⟨(R Z1186 u56 56),Z4045,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1758,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3725,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1382 27),Z4145,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1999 71),(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u54 Z3178 54),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3911,Z895,Z895⟩,Z1511,Z2337⟩,⟨⟨Z391,Z3373,Z391,Z391⟩,⟨Z1048,Z3987,Z1048,Z1048⟩,Z1620,Z2464⟩,⟨⟨Z583,Z3577,Z583,Z583⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4078 u100 100),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1864,(R Z2641 u123 123)⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,⟨Z1413,Z4167,Z1413,Z1413⟩,(R u57 Z2074 57),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3245,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z945 u91 91),Z3929,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1531,Z2363⟩,⟨⟨Z443,Z3418,Z443,Z443⟩,⟨(R u70 Z1086 70),Z4005,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1655 1),(R u57 Z2493 57)⟩,⟨⟨Z625,Z3616,Z625,Z625⟩,⟨(R Z1291 u58 58),Z4097,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),(R Z2673 u56 56)⟩,⟨⟨Z781,Z3817,Z781,Z781⟩,Z1433,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2924 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z832 65),Z3864,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1475,Z2276⟩,⟨⟨(R u71 Z301 71),Z3302,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z991,Z3953,Z991,Z991⟩,Z1562,Z2392⟩,⟨⟨Z501,Z3495,Z501,Z501⟩,⟨(R u71 Z1144 71),Z4030,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2545⟩,⟨⟨(R u70 Z674 70),Z3690,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4122,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1968 7),Z2726⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3896,Z872,Z872⟩,Z1492,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3325,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z3973,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1601,Z2422⟩,⟨⟨Z556,Z3547,Z556,Z556⟩,⟨(R u120 Z1196 120),Z4050,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u107 Z1786 107),Z2594⟩,⟨⟨Z709,Z3739,Z709,Z709⟩,⟨Z1386,Z4150,Z1386,Z1386⟩,(R u71 Z2004 71),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),(R Z3915 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1516,Z2345⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),(R Z3991 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1624,Z2471⟩,⟨⟨Z599,Z3591,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4083,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),(R Z2646 u123 123)⟩,⟨⟨Z751,Z3783,Z751,Z751⟩,Z1417,Z2117,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3258 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3935,Z951,Z951⟩,(R u27 Z1535 27),Z2368⟩,⟨⟨Z451,Z3441,Z451,Z451⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),(R u57 Z2502 57)⟩,⟨⟨Z633,Z3625,Z633,Z633⟩,⟨(R Z1295 u58 58),(R Z4102 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1909 6),(R u120 Z2678 120)⟩,⟨⟨Z789,Z3824,Z789,Z789⟩,Z1449,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2928 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3874,Z840,Z840⟩,(R Z1479 u125 125),Z2285⟩,⟨⟨(R u71 Z309 71),Z3306,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z997,Z3957,Z997,Z997⟩,Z1570,(R u107 Z2409 107)⟩,⟨⟨(R Z521 u91 91),Z3508,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1152 71),Z4035,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1742 u100 100),(R u54 Z2554 54)⟩,⟨⟨Z682,Z3701,Z682,Z682⟩,⟨(R (R u27 Z1348 27) u59 59),Z4135,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1977 7),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3116 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3901,Z878,Z878⟩,Z1497,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3333,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3977,Z1032,Z1032⟩,(R Z1612 u64 64),Z2432⟩,⟨⟨Z565,Z3564,Z565,Z565⟩,⟨(R u120 Z1204 120),Z4055,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1803,Z2610⟩,⟨⟨(R u71 Z721 71),Z3752,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1390,Z4155,Z1390,Z1390⟩,(R Z2034 u56 56),Z2806⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z3210 u118 118) u122 122),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z907 27),Z3921,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1520,Z2355⟩,⟨⟨Z421,Z3386,Z421,Z421⟩,⟨(R u6 Z1065 6),Z3997,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1635,(R Z2482 u108 108)⟩,⟨⟨Z609,Z3598,Z609,Z609⟩,⟨(R u121 Z1260 121),Z4088,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1883,Z2651⟩,⟨⟨Z760,Z3789,Z760,Z760⟩,Z1421,Z2126,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3263 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z964,Z3939,Z964,Z964⟩,(R u27 Z1540 27),Z2374⟩,⟨⟨Z459,Z3467,Z459,Z459⟩,⟨(R u7 Z1113 7),Z4015,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1682 65),Z2511⟩,⟨⟨(R u6 Z642 6),Z3641,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1307,(R Z4107 u100 100),Z1307,Z1307⟩,(R u54 (R u6 Z1924 6) 54),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1453,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3879,Z849,Z849⟩,Z1483,Z2299⟩,⟨⟨(R u71 Z313 71),(R u120 Z3310 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z3963,Z1001,Z1001⟩,(R Z1582 u91 91),(R u107 Z2413 107)⟩,⟨⟨(R u44 Z531 44),Z3515,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1158,Z4040,Z1158,Z1158⟩,Z1746,Z2571⟩,⟨⟨(R u7 Z694 7),Z3708,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1378 27),Z4140,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z1991 71),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨Z88,(R u57 Z3123 57),Z88,Z88⟩,⟨Z886,Z3905,Z886,Z886⟩,Z1505,Z2331⟩,⟨⟨(R u1 Z379 1),Z3341,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3981,Z1039,Z1039⟩,Z1616,(R u44 Z2442 44)⟩,⟨⟨(R Z577 u108 108),Z3570,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4060,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1822,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1394,Z4160,Z1394,Z1394⟩,(R u120 Z2051 120),Z2820⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3233 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z3925,Z925,Z925⟩,Z1526,Z2359⟩,⟨⟨Z433,Z3412,Z433,Z433⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4001,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1639,(R Z2486 u108 108)⟩,⟨⟨Z616,Z3611,Z616,Z616⟩,⟨Z1274,Z4093,Z1274,Z1274⟩,Z1890,Z2661⟩,⟨⟨Z772,Z3806,Z772,Z772⟩,(R Z1425 u91 91),Z2161,Z2844⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3294,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z976,Z3943,Z976,Z976⟩,(R u27 Z1545 27),Z2379⟩,⟨⟨Z468,Z3472,Z468,Z468⟩,⟨(R u7 Z1122 7),(R Z4020 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1696,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z650 6),Z3656,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1318 u122 122),(R Z4112 u100 100),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1940 70),Z2700⟩,⟨⟨(R u1 Z808 1),Z3841,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1457,(R u44 Z2237 44),(R u120 Z2905 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2910 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z826 65),Z3861,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1466,(R u44 Z2242 44)⟩,⟨⟨(R u7 Z296 7),(R u120 Z3299 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3948,Z986,Z986⟩,(R u27 Z1552 27),Z2385⟩,⟨⟨(R u27 Z480 27),Z3488,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1130 7),Z4026,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1715,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z667 70),Z3680,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1333 27),Z4118,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z1958,(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3884,Z863,Z863⟩,Z1488,Z2306⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1017,Z3968,Z1017,Z1017⟩,Z1587,(R u107 Z2419 107)⟩,⟨⟨(R u44 Z540 44),Z3524,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1187 u56 56),Z4046,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R Z1768 u43 43),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3733,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1383 27),Z4146,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z2000 71),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3181 u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3912,Z896,Z896⟩,Z1512,Z2339⟩,⟨⟨(R u65 Z396 65),Z3375,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1621,Z2465⟩,⟨⟨Z584,Z3579,Z584,Z584⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4079,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1866,(R Z2642 u123 123)⟩,⟨⟨Z742,Z3776,Z742,Z742⟩,Z1414,(R u57 Z2081 57),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3246,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z948 u91 91),Z3930,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1532,Z2365⟩,⟨⟨Z447,Z3424,Z447,Z447⟩,⟨(R u70 Z1089 70),Z4006,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1658 1),(R u57 Z2496 57)⟩,⟨⟨(R Z627 u69 69),Z3619,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),Z4099,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1902 u69 69),(R u120 Z2674 120)⟩,⟨⟨Z784,Z3818,Z784,Z784⟩,Z1434,(R (R Z2168 u105 105) u122 122),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2925 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),Z3866,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),Z2277⟩,⟨⟨(R u71 Z302 71),Z3303,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3954,Z992,Z992⟩,Z1563,Z2396⟩,⟨⟨(R u107 Z504 107),Z3498,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1146 71),Z4031,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,(R u54 Z2547 54)⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4132,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1971 7),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3110 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3897,Z873,Z873⟩,Z1493,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3327,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),Z3974,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1609 u64 64),Z2424⟩,⟨⟨Z559,Z3548,Z559,Z559⟩,⟨(R u120 Z1198 120),(R Z4051 u100 100),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u107 Z1789 107),Z2598⟩,⟨⟨(R u71 Z714 71),Z3742,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1387,Z4151,Z1387,Z1387⟩,Z2005,(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨Z161,(R (R Z3207 u122 122) u125 125),Z161,Z161⟩,⟨Z902,(R Z3916 u100 100),Z902,Z902⟩,Z1517,Z2346⟩,⟨⟨(R u65 Z408 65),Z3382,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,(R Z3992 u100 100),Z1057,Z1057⟩,Z1626,Z2475⟩,⟨⟨(R Z601 u5 5),Z3593,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1249 121),Z4084,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1876 u5 5),Z2647⟩,⟨⟨Z752,Z3784,Z752,Z752⟩,Z1418,(R u44 Z2118 44),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3259 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3936,Z952,Z952⟩,Z1537,Z2369⟩,⟨⟨Z453,Z3443,Z453,Z453⟩,⟨(R u70 Z1100 70),Z4012,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3629,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1296,(R Z4104 u100 100),Z1296,Z1296⟩,(R u6 Z1912 6),(R u120 Z2680 120)⟩,⟨⟨Z790,Z3825,Z790,Z790⟩,Z1450,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3875,Z845,Z845⟩,(R Z1480 u125 125),Z2289⟩,⟨⟨(R u71 Z310 71),(R u120 Z3307 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z3958,Z998,Z998⟩,Z1575,Z2410⟩,⟨⟨Z527,Z3509,Z527,Z527⟩,⟨(R u71 Z1153 71),(R Z4036 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1743 u100 100),(R u54 Z2560 54)⟩,⟨⟨Z686,Z3703,Z686,Z686⟩,⟨Z1375,Z4137,Z1375,Z1375⟩,(R u7 Z1978 7),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3902,Z880,Z880⟩,Z1499,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3335,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z3978,Z1034,Z1034⟩,(R Z1613 u64 64),Z2435⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,⟨(R u120 Z1207 120),Z4056,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u44 Z1804 44),Z2613⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1391,Z4156,Z1391,Z1391⟩,(R Z2035 u56 56),Z2817⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3211,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z913 27),Z3922,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1522,Z2356⟩,⟨⟨Z424,Z3388,Z424,Z424⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3998,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1636,(R Z2483 u108 108)⟩,⟨⟨Z610,Z3599,Z610,Z610⟩,⟨(R u121 Z1261 121),Z4089,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1884,Z2655⟩,⟨⟨Z761,Z3792,Z761,Z761⟩,(R Z1422 u91 91),(R u44 Z2130 44),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3291,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3940,Z972,Z972⟩,(R u27 Z1541 27),Z2376⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4016,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1685 65),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1309,(R Z4108 u100 100),Z1309,Z1309⟩,(R u54 (R u6 Z1925 6) 54),Z2688⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1454,(R u44 Z2234 44),(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3880,Z854,Z854⟩,Z1484,Z2300⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3313,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z3964,Z1002,Z1002⟩,(R Z1583 u91 91),(R u107 Z2414 107)⟩,⟨⟨(R u44 Z534 44),Z3517,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1163,Z4041,Z1163,Z1163⟩,Z1747,Z2577⟩,⟨⟨(R u7 Z695 7),Z3710,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1379 27),Z4141,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z1993 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3906,Z889,Z889⟩,Z1508,Z2332⟩,⟨⟨(R u1 Z383 1),Z3352,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z3982,Z1041,Z1041⟩,Z1617,(R u44 Z2448 44)⟩,⟨⟨(R Z578 u108 108),Z3572,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1223 57),Z4061,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3762,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1395,Z4161,Z1395,Z1395⟩,(R Z2059 u100 100),Z2821⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3234 u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z928,Z3926,Z928,Z928⟩,Z1528,Z2360⟩,⟨⟨Z437,Z3413,Z437,Z437⟩,⟨(R u6 Z1074 6),Z4002,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,(R Z2487 u108 108)⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨Z1275,Z4094,Z1275,Z1275⟩,Z1892,Z2662⟩,⟨⟨Z775,Z3810,Z775,Z775⟩,(R Z1426 u91 91),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2845⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u120 Z3295 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z977,Z3944,Z977,Z977⟩,(R u27 Z1546 27),Z2380⟩,⟨⟨Z469,Z3477,Z469,Z469⟩,⟨(R u7 Z1124 7),Z4021,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1701,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1319 u122 122),Z4114,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1944 70),(R u54 Z2701 54)⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1459,(R u44 Z2238 44),(R u120 (R Z2906 u118 118) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 (R Z2911 u118 118) 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z828 65),Z3862,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1468,(R u44 Z2243 44)⟩,⟨⟨(R u7 Z297 7),Z3300,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z3951,Z988,Z988⟩,(R u27 Z1553 27),Z2386⟩,⟨⟨(R u27 Z486 27),Z3489,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1139 71),Z4027,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1716,Z2537⟩,⟨⟨(R u70 Z668 70),Z3686,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1336 27),Z4120,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1962 7),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3885,Z866,Z866⟩,Z1490,Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1019,Z3969,Z1019,Z1019⟩,Z1589,(R u107 Z2420 107)⟩,⟨⟨(R u44 Z543 44),Z3545,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1191,Z4047,Z1191,Z1191⟩,(R u107 Z1783 107),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3735,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u27 Z1384 27),Z4147,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z2002 71),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3913,Z897,Z897⟩,Z1513,Z2341⟩,⟨⟨(R u65 Z399 65),Z3376,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3989,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1622,Z2469⟩,⟨⟨Z590,Z3582,Z590,Z590⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4081,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1869,(R Z2644 u123 123)⟩,⟨⟨Z745,Z3778,Z745,Z745⟩,Z1415,(R u57 Z2083 57),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3247,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z949 u91 91),Z3933,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1533,Z2366⟩,⟨⟨Z448,Z3425,Z448,Z448⟩,⟨(R u70 Z1091 70),Z4009,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1659 1),(R u57 Z2497 57)⟩,⟨⟨(R Z628 u69 69),Z3620,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z4100,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1903 u69 69),Z2675⟩,⟨⟨Z786,Z3820,Z786,Z786⟩,Z1436,(R (R Z2169 u108 108) u122 122),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2926 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3868,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),Z2280⟩,⟨⟨(R u71 Z303 71),(R u120 Z3304 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z993,(R Z3955 u100 100),Z993,Z993⟩,Z1564,Z2398⟩,⟨⟨(R u107 Z507 107),Z3500,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1148 71),Z4032,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1736,(R u54 Z2548 54)⟩,⟨⟨(R u70 Z677 70),Z3697,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4133,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1974 7),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3898,Z875,Z875⟩,Z1494,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3328,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1028 u5 5),Z3975,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1610 u64 64),(R u107 Z2425 107)⟩,⟨⟨Z561,Z3550,Z561,Z561⟩,⟨Z1200,Z4052,Z1200,Z1200⟩,(R Z1795 u100 100),Z2601⟩,⟨⟨(R u71 Z717 71),Z3746,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1388,Z4152,Z1388,Z1388⟩,Z2011,(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨Z162,(R (R Z3208 u118 118) u125 125),Z162,Z162⟩,⟨(R u27 Z903 27),Z3917,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1518,Z2348⟩,⟨⟨(R u65 Z411 65),Z3384,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z3993,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1627,Z2476⟩,⟨⟨(R Z602 u5 5),Z3595,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1251 121),Z4085,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1880,Z2649⟩,⟨⟨Z755,Z3786,Z755,Z755⟩,Z1419,(R u44 Z2121 44),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3260 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z953,Z3937,Z953,Z953⟩,Z1538,Z2371⟩,⟨⟨Z454,Z3445,Z454,Z454⟩,⟨(R Z1105 u118 118),Z4013,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u65 Z1676 65),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1297,(R Z4105 u100 100),Z1297,Z1297⟩,(R u54 (R u6 Z1915 6) 54),Z2682⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,Z1451,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2943 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z846,Z3876,Z846,Z846⟩,Z1481,Z2294⟩,⟨⟨(R u71 Z311 71),(R u120 Z3308 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z3961,Z999,Z999⟩,Z1576,Z2411⟩,⟨⟨Z528,Z3510,Z528,Z528⟩,⟨(R u71 Z1155 71),Z4037,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1744,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3706,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1376 27),Z4138,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z1979,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3903,Z882,Z882⟩,Z1500,Z2329⟩,⟨⟨(R u1 Z376 1),Z3337,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3979,Z1035,Z1035⟩,Z1614,(R u44 Z2436 44)⟩,⟨⟨(R Z575 u108 108),Z3568,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1210,Z4057,Z1210,Z1210⟩,(R u44 Z1810 44),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,Z4157,Z1392,Z1392⟩,(R u120 Z2040 120),Z2818⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3231,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z916 27),Z3923,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1523,Z2357⟩,⟨⟨Z427,Z3390,Z427,Z427⟩,⟨(R u6 Z1069 6),Z3999,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,(R Z2484 u108 108)⟩,⟨⟨Z612,Z3602,Z612,Z612⟩,⟨(R Z1263 u91 91),(R Z4090 u100 100),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1886,Z2656⟩,⟨⟨Z769,Z3795,Z769,Z769⟩,(R Z1423 u91 91),Z2135,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z3292 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z973,Z3941,Z973,Z973⟩,Z1543,Z2377⟩,⟨⟨Z463,Z3470,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4018,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1687 u105 105),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z647 6),Z3652,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1312,(R Z4110 u100 100),Z1312,Z1312⟩,(R u70 Z1935 70),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1455,(R u44 Z2235 44),(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3881,Z856,Z856⟩,Z1485,Z2301⟩,⟨⟨Z315,Z3317,Z315,Z315⟩,⟨Z1003,Z3965,Z1003,Z1003⟩,Z1584,(R u107 Z2415 107)⟩,⟨⟨(R u44 Z536 44),Z3519,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1168,Z4042,Z1168,Z1168⟩,Z1749,Z2583⟩,⟨⟨(R u7 Z697 7),Z3712,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1380 27),Z4142,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z1994 71),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3158,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3907,Z892,Z892⟩,Z1509,Z2333⟩,⟨⟨(R u1 Z385 1),Z3353,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3983,Z1043,Z1043⟩,Z1618,(R Z2459 u64 64)⟩,⟨⟨(R Z579 u108 108),Z3574,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1225 57),Z4062,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1401,Z4165,Z1401,Z1401⟩,(R u57 Z2070 57),Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3236 u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z931,Z3927,Z931,Z931⟩,Z1529,Z2361⟩,⟨⟨Z440,Z3415,Z440,Z440⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4003,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u1 Z1647 1),Z2488⟩,⟨⟨Z619,Z3614,Z619,Z619⟩,⟨Z1277,Z4095,Z1277,Z1277⟩,Z1895,Z2663⟩,⟨⟨Z777,Z3811,Z777,Z777⟩,Z1428,(R (R Z2165 u105 105) u108 108),Z2846⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3296,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z3945,Z978,Z978⟩,(R u27 Z1547 27),Z2381⟩,⟨⟨Z472,Z3479,Z472,Z472⟩,⟨(R u7 Z1126 7),Z4023,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1705,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z653 6),Z3663,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1320 u122 122),Z4115,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1946 70),(R u54 Z2703 54)⟩,⟨⟨Z814,Z3858,Z814,Z814⟩,Z1460,(R u44 Z2239 44),(R u120 (R Z2907 u118 118) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2923 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3863,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1471,(R u44 (R Z2247 u43 43) 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z3301 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z3952,Z990,Z990⟩,Z1558,Z2390⟩,⟨⟨(R Z496 u43 43),Z3491,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1142 71),Z4029,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2541⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1343 27),Z4121,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u7 Z1967 7),Z2713⟩⟩,⟨⟨⟨Z35,(R (R Z3104 u108 108) u122 122),Z35,Z35⟩,⟨Z868,Z3886,Z868,Z868⟩,Z1491,Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1022,Z3970,Z1022,Z1022⟩,Z1590,(R u107 Z2421 107)⟩,⟨⟨Z554,Z3546,Z554,Z554⟩,⟨(R u120 Z1193 120),Z4049,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1784,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3737,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u27 Z1385 27),Z4148,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z2003 71),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3914,Z898,Z898⟩,Z1514,Z2343⟩,⟨⟨(R u65 Z402 65),Z3378,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z3990,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1623,Z2470⟩,⟨⟨Z596,Z3589,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4082,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),(R Z2645 u123 123)⟩,⟨⟨Z749,Z3780,Z749,Z749⟩,Z1416,(R Z2086 u43 43),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3257,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z950 u91 91),Z3934,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1534,Z2367⟩,⟨⟨Z450,Z3427,Z450,Z450⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1661,(R u57 Z2499 57)⟩,⟨⟨(R Z631 u69 69),Z3623,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1294 u58 58),Z4101,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,Z2677⟩,⟨⟨Z787,Z3823,Z787,Z787⟩,Z1445,(R u107 Z2214 107),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2927 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z837 65),Z3873,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),Z2283⟩,⟨⟨(R u71 Z308 71),(R u120 Z3305 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,(R Z3956 u100 100),Z995,Z995⟩,Z1569,(R Z2404 u43 43)⟩,⟨⟨(R u107 Z513 107),Z3505,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1150 71),Z4034,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1741 u100 100),(R u54 Z2553 54)⟩,⟨⟨(R u70 Z679 70),Z3699,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4134,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1976 7),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3900,Z876,Z876⟩,Z1496,(R Z2326 u125 125)⟩,⟨⟨Z368,Z3331,Z368,Z368⟩,⟨Z1031,Z3976,Z1031,Z1031⟩,(R Z1611 u64 64),(R u107 Z2427 107)⟩,⟨⟨Z564,Z3563,Z564,Z564⟩,⟨(R u120 Z1202 120),Z4054,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u44 Z1801 44),Z2607⟩,⟨⟨(R u71 Z720 71),Z3749,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z4153,Z1389,Z1389⟩,Z2016,(R (R u54 Z2779 54) u56 56)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z3209 u118 118) u122 122) u125 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z905,Z3918,Z905,Z905⟩,Z1519,Z2351⟩,⟨⟨(R Z417 u105 105),Z3385,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2477⟩,⟨⟨Z607,Z3596,Z607,Z607⟩,⟨(R u121 Z1252 121),Z4087,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1881,Z2650⟩,⟨⟨Z758,Z3787,Z758,Z758⟩,Z1420,Z2124,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3262 u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z958,Z3938,Z958,Z958⟩,(R u27 Z1539 27),Z2372⟩,⟨⟨Z457,Z3446,Z457,Z457⟩,⟨Z1110,Z4014,Z1110,Z1110⟩,(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z641 6),Z3635,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1306,(R Z4106 u100 100),Z1306,Z1306⟩,(R u54 (R u6 Z1921 6) 54),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1452,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3878,Z847,Z847⟩,Z1482,Z2297⟩,⟨⟨(R u71 Z312 71),Z3309,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z3962,Z1000,Z1000⟩,(R Z1581 u91 91),Z2412⟩,⟨⟨Z529,Z3512,Z529,Z529⟩,⟨(R u71 Z1156 71),Z4039,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1745 u100 100),Z2570⟩,⟨⟨(R u7 Z691 7),Z3707,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1377 27),Z4139,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z1988 71),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3122 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3904,Z884,Z884⟩,Z1502,Z2330⟩,⟨⟨(R u1 Z377 1),Z3339,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3980,Z1037,Z1037⟩,Z1615,Z2439⟩,⟨⟨(R Z576 u108 108),Z3569,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1216,Z4058,Z1216,Z1216⟩,(R u44 Z1816 44),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1393,Z4159,Z1393,Z1393⟩,(R u120 Z2045 120),Z2819⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3232 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3924,Z921,Z921⟩,Z1525,Z2358⟩,⟨⟨Z431,Z3410,Z431,Z431⟩,⟨(R u6 Z1071 6),Z4000,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1638,Z2485⟩,⟨⟨Z613,Z3606,Z613,Z613⟩,⟨Z1269,Z4091,Z1269,Z1269⟩,Z1889,Z2657⟩,⟨⟨Z771,Z3803,Z771,Z771⟩,(R Z1424 u91 91),(R Z2142 u58 58),Z2843⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3293,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z975,Z3942,Z975,Z975⟩,Z1544,Z2378⟩,⟨⟨Z466,Z3471,Z466,Z466⟩,⟨(R u7 Z1120 7),Z4019,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1693,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z648 6),Z3654,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1317 u122 122),(R Z4111 u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1938 70),(R Z2697 u100 100)⟩,⟨⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1456,(R u44 Z2236 44),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3882,Z858,Z858⟩,Z1486,Z2302⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z3966,Z1004,Z1004⟩,(R Z1585 u91 91),Z2416⟩,⟨⟨(R u44 Z537 44),Z3521,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1174,Z4043,Z1174,Z1174⟩,Z1752,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3713,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1381 27),Z4144,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1997 71),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u54 Z3167 54),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3908,Z894,Z894⟩,Z1510,Z2335⟩,⟨⟨(R u1 Z386 1),Z3372,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3984,Z1045,Z1045⟩,Z1619,Z2463⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4077,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1863,Z2623⟩,⟨⟨Z735,Z3771,Z735,Z735⟩,⟨Z1412,Z4166,Z1412,Z1412⟩,(R u57 Z2072 57),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3237 u59 59),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3928,Z937,Z937⟩,Z1530,Z2362⟩,⟨⟨Z442,Z3417,Z442,Z442⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4004,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u1 Z1649 1),(R u57 Z2490 57)⟩,⟨⟨Z622,Z3615,Z622,Z622⟩,⟨Z1286,Z4096,Z1286,Z1286⟩,(R Z1900 u69 69),Z2667⟩,⟨⟨Z778,Z3816,Z778,Z778⟩,Z1431,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2847⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3297,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z981,Z3946,Z981,Z981⟩,Z1549,Z2382⟩,⟨⟨Z474,Z3481,Z474,Z474⟩,⟨(R u7 Z1127 7),Z4024,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1707,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z661 70),Z3666,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),Z4116,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),(R u54 Z2704 54)⟩,⟨⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1462,(R u44 Z2240 44),(R u120 (R Z2908 u118 118) 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
