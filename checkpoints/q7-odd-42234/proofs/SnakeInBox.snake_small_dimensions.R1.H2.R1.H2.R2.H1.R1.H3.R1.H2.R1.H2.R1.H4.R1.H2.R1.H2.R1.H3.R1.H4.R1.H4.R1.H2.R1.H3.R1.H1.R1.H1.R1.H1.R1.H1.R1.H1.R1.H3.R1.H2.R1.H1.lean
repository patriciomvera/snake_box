import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 17314627602) (lf 16980091053) (lf 1941613) (lf 128657893703776)) (node (lf 10805813397) (lf 1477224663142154308) (lf 1153060608667254972) (lf 10805813397)) (node (lf 128104984289417) (lf 123709085573321) (lf 3506485) (lf 128104984289417)) (node (lf 103366442524820) (lf 141302345441441) (lf 3506553) (lf 103366442524820))) (node (node (lf 1695919) (lf 1144019321196232862) (lf 1067481769849749676) (lf 1917034)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 141304358969569) (lf 12819095707)) (node (lf 15772115115) (lf 136354476007624) (lf 3490121) (lf 15772115115)) (node (lf 8120639513) (lf 1603340847750594596) (lf 102264782405656) (lf 8120639513))) (node (node (lf 204823) (lf 1153025970829394080) (lf 140203773452463) (lf 204823)) (node (lf 1368229) (lf 14832738507) (lf 3482023) (lf 1368229)) (node (lf 1433647) (lf 8389369933) (lf 3318163) (lf 1433647)) (node (lf 11584834534455804051482) (lf 131407277777063) (lf 136350717116456) (lf 11584834534455804051482))) (node (node (lf 1269787) (lf 15302459589) (lf 140754200363224) (lf 1269787)) (node (lf 125905692598437) (lf 14027448519) (lf 3293455) (lf 125905692598437)) (node (lf 1450033) (lf 8523603999) (lf 3309933) (lf 1450033)) (node (lf 68723570860061) (lf 136904835670185) (lf 126456320278586) (lf 68723570860061)))) (node (node (node (lf 110512261243017) (lf 8523341883) (lf 68726792429645) (lf 139653010145376)) (node (lf 1302559) (lf 128106595147973) (lf 210015244632158) (lf 1302559)) (node (lf 8560118009301034123400) (lf 22817767492) (lf 3424567) (lf 8560118009301034123400)) (node (lf 3825623063) (lf 9445746397716005126304) (lf 3391869) (lf 3825623063))) (node (node (lf 3422724115) (lf 12819308705) (lf 69826438324327) (lf 2031736)) (node (lf 8191210140627843104918) (lf 13893214411) (lf 17249050873) (lf 8191210140627843104918)) (node (lf 4094009381) (lf 1810635) (lf 3342673) (lf 4094009381)) (node (lf 12416622761) (lf 130307766132901) (lf 128653061865496) (lf 12416622761))) (node (node (lf 1294487) (lf 6644342851) (lf 1144045712696787118) (lf 1294487)) (node (lf 1351717) (lf 15906513101) (lf 3178761) (lf 1351717)) (node (lf 7449600047) (lf 15101304989) (lf 3490145) (lf 7449600047)) (node (lf 103916399583387) (lf 130857454854310) (lf 109963242962996) (lf 103916399583387))) (node (node (lf 12550660251) (lf 4899528771) (lf 1153058409375531192) (lf 12550660251)) (node (lf 1368103) (lf 14966972619) (lf 3522841) (lf 1368103)) (node (lf 97318457409704) (lf 140202833862815) (lf 3359091) (lf 97318457409704)) (node (lf 11658900734477227884572) (lf 1925227) (lf 138550948364346) (lf 11658900734477227884572)))) (node (node (node (lf 147339658756124) (lf 8523341855) (lf 130307900350669) (lf 136354743648356)) (node (lf 2080595991) (lf 119311039013061) (lf 140754603065566) (lf 2080595991)) (node (lf 102816082665643) (lf 22952001606) (lf 3440955) (lf 102816082665643)) (node (lf 1396149973103820822) (lf 7181475939) (lf 3506557) (lf 1396149973103820822))) (node (node (lf 3556974613) (lf 12685090977) (lf 69826438291503) (lf 139654620758136)) (node (lf 10805829789) (lf 1679437) (lf 3162371) (lf 10805829789)) (node (lf 12684992683) (lf 1826971) (lf 3473749) (lf 12684992683)) (node (lf 136901614280873) (lf 127558718357668) (lf 139648178307096) (lf 136901614280873))) (node (node (lf 119307817394325) (lf 55530236715075) (lf 2039929) (lf 119307817394325)) (node (lf 1315079681447624741) (lf 8707854109071898132676) (lf 3244301) (lf 1315079681447624741)) (node (lf 16040468655) (lf 139103322218653) (lf 3424613) (lf 16040468655)) (node (lf 855787295844155546) (lf 128108608659657) (lf 128654940913716) (lf 855787295844155546))) (node (node (lf 6241361947) (lf 6912860231) (lf 208915598770268) (lf 6241361947)) (node (lf 15503532199) (lf 16040845519) (lf 3277089) (lf 15503532199)) (node (lf 417811) (lf 1843297) (lf 3506547) (lf 417811)) (node (lf 16980091067) (lf 13355938164705535475754) (lf 126457259802696) (lf 16980091067)))) (node (node (node (lf 13691617436) (lf 17114325167) (lf 139104127590605) (lf 1884262)) (node (lf 10805829787) (lf 128107668971721) (lf 140203706269886) (lf 10805829787)) (node (lf 129205167038635) (lf 136904298930377) (lf 3547567) (lf 129205167038635)) (node (lf 3825639449) (lf 7181459523) (lf 3441023) (lf 3825639449))) (node (node (lf 10470228117) (lf 17248526497) (lf 131407411994799) (lf 10470228117)) (node (lf 10805813401) (lf 6241755205) (lf 3227907) (lf 10805813401)) (node (lf 12684992677) (lf 6510321741) (lf 3408215) (lf 12684992677)) (node (lf 16711622809) (lf 1612349146651181126) (lf 125355600674856) (lf 16711622809))) (node (node (lf 7969822190145161576596) (lf 6778626117) (lf 25233924152) (lf 7969822190145161576596)) (node (lf 12148121765) (lf 7449747535) (lf 3162383) (lf 12148121765)) (node (lf 12819226791) (lf 6510338079) (lf 3408231) (lf 12819226791)) (node (lf 33539064504365) (lf 128108608430249) (lf 139650057355316) (lf 33539064504365))) (node (node (lf 10805813403) (lf 15436677319) (lf 139104127525053) (lf 10805813403)) (node (lf 10920724719606218145800) (lf 1513254010252525640) (lf 3375413) (lf 10920724719606218145800)) (node (lf 11363464596172608782372) (lf 123710025212065) (lf 3408249) (lf 11363464596172608782372)) (node (lf 139100906021021) (lf 130857723322570) (lf 138551887888456) (lf 139100906021021))))) (node (node (node (node (lf 1122313) (lf 16980091037) (lf 68726792478821) (lf 1835104)) (node (lf 14832378013) (lf 1477220814650114056) (lf 139104060407996) (lf 14832378013)) (node (lf 6789194545579406164104) (lf 123709085556937) (lf 3522869) (lf 6789194545579406164104)) (node (lf 101167217803412) (lf 9445746397716005191888) (lf 3187075) (lf 101167217803412))) (node (node (lf 13825851550) (lf 12819341497) (lf 1135037413930401964) (lf 136355146301546)) (node (lf 12819095703) (lf 8560262142083443769480) (lf 17249067257) (lf 12819095703)) (node (lf 1053944579064430763) (lf 123159866572952) (lf 3162443) (lf 1053944579064430763)) (node (lf 31339638497305) (lf 1603336999258325028) (lf 123155503644696) (lf 31339638497305))) (node (node (lf 188435) (lf 1153025970560958624) (lf 1144045712696983758) (lf 188435)) (node (lf 1400997) (lf 15906480331) (lf 3514795) (lf 1400997)) (node (lf 7449468971) (lf 8389369885) (lf 3375457) (lf 7449468971)) (node (lf 11584825526706189451290) (lf 128108608413863) (lf 138549740404776) (lf 11584825526706189451290))) (node (node (lf 1270031589472165906) (lf 15302492357) (lf 140754200363192) (lf 1270031589472165906)) (node (lf 125906229469349) (lf 14966989007) (lf 3326223) (lf 125906229469349)) (node (lf 11879702701) (lf 15101321423) (lf 3285391) (lf 11879702701)) (node (lf 68723570810925) (lf 1117020816129425576) (lf 128655343566906) (lf 68723570810925)))) (node (node (node (lf 11275534473) (lf 69823216705583) (lf 68726792429613) (lf 126459138850916)) (node (lf 2214846487) (lf 110514274869385) (lf 210015244632126) (lf 2214846487)) (node (lf 8560118009301034107016) (lf 22817767444) (lf 3506487) (lf 8560118009301034107016)) (node (lf 4228276247) (lf 9445746397715736690848) (lf 3416479) (lf 4228276247))) (node (node (lf 1812127763) (lf 17248542905) (lf 69826438324303) (lf 2064508)) (node (lf 1318945) (lf 15772262603) (lf 17249050849) (lf 1318945)) (node (lf 7315234853) (lf 1810587) (lf 3375445) (lf 7315234853)) (node (lf 12416622745) (lf 128108474179749) (lf 1245208) (lf 12416622745))) (node (node (lf 1253401) (lf 6644359235) (lf 1144045712428351662) (lf 1253401)) (node (lf 29140078370853) (lf 14832738501) (lf 3211529) (lf 29140078370853)) (node (lf 11879702699) (lf 16980353229) (lf 3514795) (lf 11879702699)) (node (lf 105015911211163) (lf 127558852591782) (lf 123157382692916) (lf 105015911211163))) (node (node (lf 102265185861787) (lf 56629748359235) (lf 1153058409375531192) (lf 102265185861787)) (node (lf 6912548903) (lf 16040714443) (lf 3195163) (lf 6912548903)) (node (lf 434227) (lf 17114587343) (lf 3391859) (lf 434227)) (node (lf 12685107381) (lf 61030211084387) (lf 139650460008506) (lf 12685107381)))) (node (node (node (lf 1417373) (lf 12819325103) (lf 130307900350637) (lf 138553766936676)) (node (lf 6375596059) (lf 128107132035269) (lf 140754603065534) (lf 6375596059)) (node (lf 129204361732267) (lf 22952001558) (lf 3506491) (lf 129204361732267)) (node (lf 1396146674166186006) (lf 6778806339) (lf 3359103) (lf 1396146674166186006))) (node (node (lf 3557007381) (lf 17248526521) (lf 13503516619794991923246) (lf 139654889193596)) (node (lf 123705863954589) (lf 5436448837) (lf 3187075) (lf 123705863954589)) (node (lf 15906218155) (lf 1663131) (lf 3490133) (lf 15906218155)) (node (lf 136901614280857) (lf 129757741613220) (lf 98967321215016) (lf 136901614280857))) (node (node (lf 119307817394313) (lf 6778560579) (lf 3080313) (lf 119307817394313)) (node (lf 11611218085) (lf 1695823) (lf 3260685) (lf 11611218085)) (node (lf 11745452199) (lf 1135030266232406172) (lf 3457381) (lf 11745452199)) (node (lf 103366643761306) (lf 128108608659625) (lf 1474612) (lf 103366643761306))) (node (node (lf 4093911069) (lf 12027736546106405347394) (lf 208915598770236) (lf 4093911069)) (node (lf 15503581351) (lf 8781650092566125297862) (lf 3227941) (lf 15503581351)) (node (lf 1482805) (lf 1585320401457348688) (lf 3539315) (lf 1482805)) (node (lf 103916399665325) (lf 13355938164705535279146) (lf 128656283091016) (lf 103916399665325)))) (node (node (node (lf 148439304618014) (lf 17114325151) (lf 139104127590573) (lf 136354877866086)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 141304359002361) (lf 12819112095)) (node (lf 12550791339) (lf 123709622395033) (lf 3178821) (lf 12550791339)) (node (lf 8120639541) (lf 1876069) (lf 3506559) (lf 8120639541))) (node (node (lf 12080840853) (lf 855787295642878112) (lf 140203773485263) (lf 12080840853)) (node (lf 15100813469) (lf 7315497029) (lf 3350935) (lf 15100813469)) (node (lf 15906218149) (lf 8389402717) (lf 3424599) (lf 15906218149)) (node (lf 136901614182553) (lf 1612349146651181094) (lf 126455112319016) (lf 136901614182553))) (node (node (lf 7969822186296669536392) (lf 11953940561512800755778) (lf 25233924152) (lf 7969822186296669536392)) (node (lf 15369347237) (lf 6375989319) (lf 3211535) (lf 15369347237)) (node (lf 16040452263) (lf 69825498701903) (lf 3424615) (lf 16040452263)) (node (lf 33539064504349) (lf 136904835899593) (lf 109963645616186) (lf 33539064504349))) (node (node (lf 10537361557) (lf 15436726471) (lf 140754468831452) (lf 10537361557)) (node (lf 128105521160359) (lf 1513262256791076940) (lf 3391797) (lf 128105521160359)) (node (lf 11363464596172608782356) (lf 123710025179297) (lf 3424633) (lf 11363464596172608782356)) (node (lf 12685058221) (lf 130857723322538) (lf 139651399532616) (lf 12685058221))))) (node (node (node (node (lf 40134926082057) (lf 9298010295745849426076) (lf 68726792478797) (lf 136354475212896)) (node (lf 12684861589) (lf 1477224663142154248) (lf 2089087) (lf 12684861589)) (node (lf 8560118009301034123428) (lf 114912791199944) (lf 3359031) (lf 8560118009301034123428)) (node (lf 103366241058964) (lf 8302034753247350751392) (lf 3219847) (lf 103366241058964))) (node (node (lf 1543675923) (lf 17248542909) (lf 1135037413527748780) (lf 138554169589866)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 17249067233) (lf 14966579351)) (node (lf 1417261) (lf 136354006106264) (lf 3178833) (lf 1417261)) (node (lf 66524279119913) (lf 1603340847750348836) (lf 125354526933016) (lf 66524279119913))) (node (node (lf 253975) (lf 1153024871049330848) (lf 1144045712696983726) (lf 253975)) (node (lf 1400999) (lf 14027432133) (lf 3547567) (lf 1400999)) (node (lf 4228243495) (lf 15101305037) (lf 3408225) (lf 4228243495)) (node (lf 11584834533905444192282) (lf 131407143297191) (lf 139649252048936) (lf 11584834533905444192282))) (node (node (lf 10671595675) (lf 125358017413317) (lf 140754200232120) (lf 10671595675)) (node (lf 125906229502117) (lf 16040730831) (lf 3178773) (lf 125906229502117)) (node (lf 11879702697) (lf 17114603743) (lf 3309935) (lf 11879702697)) (node (lf 68723570810909) (lf 1049465172316979368) (lf 1523770) (lf 68723570810909)))) (node (node (node (lf 13423149193) (lf 69823216705567) (lf 13429720636300764741676) (lf 128658162139236)) (node (lf 4228128799) (lf 114912455614601) (lf 210015244501054) (lf 4228128799)) (node (lf 1400875) (lf 22817570836) (lf 3359035) (lf 1400875)) (node (lf 4228177943) (lf 9445746396616225063072) (lf 3441021) (lf 4228177943))) (node (node (lf 1220629) (lf 17248542897) (lf 69826438324271) (lf 2080894)) (node (lf 1297054836638056472) (lf 15772278987) (lf 17249018081) (lf 1297054836638056472)) (node (lf 7315365933) (lf 14832722075) (lf 3391829) (lf 7315365933)) (node (lf 16711622837) (lf 129757943210180) (lf 136349643374616) (lf 16711622837))) (node (node (lf 18143619768341) (lf 6644392003) (lf 811059) (lf 18143619768341)) (node (lf 55528357437477) (lf 15906480325) (lf 3178765) (lf 55528357437477)) (node (lf 11879702695) (lf 16980353181) (lf 3375461) (lf 11879702695)) (node (lf 104466222637226) (lf 130857387475110) (lf 125356405981236) (lf 104466222637226))) (node (node (lf 1286173) (lf 6912811079) (lf 2072701) (lf 1286173)) (node (lf 6912598055) (lf 14966972615) (lf 3277083) (lf 6912598055)) (node (lf 3959857203) (lf 17114587295) (lf 3424627) (lf 3959857203)) (node (lf 12685107373) (lf 61030211084331) (lf 123158724870216) (lf 12685107373)))) (node (node (node (lf 1679517) (lf 12819325087) (lf 139104127639757) (lf 139653278580836)) (node (lf 4228112407) (lf 128107668906181) (lf 140754602934462) (lf 4228112407)) (node (lf 12550774955) (lf 22951804950) (lf 3277117) (lf 12550774955)) (node (lf 1515577) (lf 7181492323) (lf 3383707) (lf 1515577))) (node (node (lf 10182836931263069331474) (lf 12685025441) (lf 140203773485287) (lf 10182836931263069331474)) (node (lf 10805829785) (lf 6241787981) (lf 3195139) (lf 10805829785)) (node (lf 11879686309) (lf 122060556288154) (lf 3539285) (lf 11879686309)) (node (lf 12416524441) (lf 1062977070777794724) (lf 102265856147496) (lf 12416524441))) (node (node (lf 6789122479188201341064) (lf 5167980613) (lf 25233924152) (lf 6789122479188201341064)) (node (lf 12148088997) (lf 5436465223) (lf 3293453) (lf 12148088997)) (node (lf 12819226795) (lf 1826911) (lf 3506533) (lf 12819226795)) (node (lf 104466155389082) (lf 136904835915977) (lf 136351522422836) (lf 104466155389082))) (node (node (lf 4093878293) (lf 127007486189767) (lf 208915598639164) (lf 4093878293)) (node (lf 126455515512999) (lf 1712209) (lf 3457321) (lf 126455515512999)) (node (lf 33538661834773) (lf 1585320401457348640) (lf 3252619) (lf 33538661834773)) (node (lf 103916399665309) (lf 131407546245323) (lf 1638472) (lf 103916399665309)))) (node (node (node (lf 1433759) (lf 140200551866543) (lf 1135037413930598604) (lf 138553901154406)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 141304359002337) (lf 14966595743)) (node (lf 15772016811) (lf 136904298930329) (lf 3342663) (lf 15772016811)) (node (lf 3825541145) (lf 55531981545509) (lf 92369177608216) (lf 3825541145))) (node (node (lf 12080873621) (lf 1153025970829459632) (lf 140203773485231) (lf 12080873621)) (node (lf 15100813465) (lf 7315628109) (lf 3416479) (lf 15100813465)) (node (lf 15906349229) (lf 6510321693) (lf 3473751) (lf 15906349229)) (node (lf 1531963) (lf 1612345298024710182) (lf 128654135607336) (lf 1531963))) (node (node (lf 7969822190145161576584) (lf 125907840344261) (lf 141303956185305) (lf 7969822190145161576584)) (node (lf 15369412773) (lf 7449731143) (lf 3244303) (lf 15369412773)) (node (lf 16040583343) (lf 69825498701855) (lf 3457383) (lf 16040583343)) (node (lf 68723570860085) (lf 136904835899561) (lf 123157785346106) (lf 68723570860085))) (node (node (lf 12684861595) (lf 1646665) (lf 140754468831420) (lf 12684861595)) (node (lf 128104447402121) (lf 114912858317001) (lf 3424565) (lf 128104447402121)) (node (lf 11363446580124630417428) (lf 123710025113761) (lf 3449251) (lf 11363446580124630417428)) (node (lf 12685058205) (lf 129758144315562) (lf 125359358771296) (lf 12685058205))))) (node (node (node (node (lf 145138219417609) (lf 1564735) (lf 68726792478765) (lf 138553498501216)) (node (lf 8117414157133615939732) (lf 1477224663142137864) (lf 69826438225983) (lf 8117414157133615939732)) (node (lf 8560118005452542083208) (lf 123159329751240) (lf 3408183) (lf 8560118005452542083208)) (node (lf 846777897163456660) (lf 9445746397716005191840) (lf 3375485) (lf 846777897163456660))) (node (node (lf 1812111379) (lf 12819308721) (lf 1957999) (lf 139653681234026)) (node (lf 14966841503) (lf 1486230763086635074) (lf 141304224751841) (lf 14966841503)) (node (lf 7315234859) (lf 14967087259) (lf 3211601) (lf 7315234859)) (node (lf 66524279119897) (lf 130307766132933) (lf 126454038577176) (lf 66524279119897))) (node (node (lf 1245335) (lf 4765294659) (lf 1076488969238724782) (lf 1245335)) (node (lf 11409866916) (lf 14832771277) (lf 3383707) (lf 11409866916)) (node (lf 7449468967) (lf 16980386013) (lf 3440993) (lf 7449468967)) (node (lf 105016045559963) (lf 130857454854342) (lf 102266661453876) (lf 105016045559963))) (node (node (lf 12550643867) (lf 1630279) (lf 136904768684216) (lf 12550643867)) (node (lf 1026919682631073957) (lf 13893198023) (lf 3490073) (lf 1026919682631073957)) (node (lf 11879686313) (lf 15101321375) (lf 3482023) (lf 11879686313)) (node (lf 11658617006051033448476) (lf 1117020816129196200) (lf 136351925076026) (lf 11658617006051033448476)))) (node (node (node (lf 630813) (lf 8523341871) (lf 139104127639781) (lf 1867876)) (node (lf 6375612447) (lf 128107668906183) (lf 1720444884026638398) (lf 6375612447)) (node (lf 1342130966160048171) (lf 186923151294484) (lf 3391803) (lf 1342130966160048171)) (node (lf 1396149973103820838) (lf 6913040483) (lf 3473789) (lf 1396149973103820838))) (node (node (lf 3556941843) (lf 17248542881) (lf 69826438291535) (lf 138555109113976)) (node (lf 1297089471455674396) (lf 128656686547147) (lf 1157564759124410592) (lf 1297089471455674396)) (node (lf 11879686315) (lf 1827019) (lf 3424597) (lf 11879686315)) (node (lf 101716973658265) (lf 129757943210148) (lf 138548666662936) (lf 101716973658265))) (node (node (lf 10330428900450345598996) (lf 1613893) (lf 24831082546) (lf 10330428900450345598996)) (node (lf 55528894308389) (lf 15906611405) (lf 3195149) (lf 55528894308389)) (node (lf 12819243183) (lf 139103322218701) (lf 3391845) (lf 12819243183)) (node (lf 104466222637210) (lf 136904835916005) (lf 126455917625396) (lf 104466222637210))) (node (node (lf 4093878299) (lf 6912794691) (lf 68726792364093) (lf 4093878299)) (node (lf 11745435815) (lf 16040714439) (lf 3178785) (lf 11745435815)) (node (lf 483379) (lf 1144037465621381278) (lf 3473779) (lf 483379)) (node (lf 12685107357) (lf 61030076801067) (lf 125357748158536) (lf 12685107357)))) (node (node (node (lf 1679533) (lf 17114325179) (lf 139104127639725) (lf 128658296356966)) (node (lf 6375596055) (lf 128106595131529) (lf 1153061708313116862) (lf 6375596055)) (node (lf 15772000427) (lf 188022797156374) (lf 3350935) (lf 15772000427)) (node (lf 3825639465) (lf 6913024067) (lf 3408255) (lf 3825639465))) (node (node (lf 99516339658901) (lf 17248526513) (lf 131407411994831) (lf 99516339658901)) (node (lf 15100813471) (lf 7315529805) (lf 3219847) (lf 15100813471)) (node (lf 15906250925) (lf 1810525) (lf 3359063) (lf 15906250925)) (node (lf 16711622825) (lf 1892455) (lf 123156577386536) (lf 16711622825))) (node (node (lf 7969714099905612644488) (lf 6778593349) (lf 25233924152) (lf 7969714099905612644488)) (node (lf 15369314469) (lf 6376005711) (lf 3326221) (lf 15369314469)) (node (lf 16040452267) (lf 8523620447) (lf 3359079) (lf 16040452267)) (node (lf 1548349) (lf 136904835915945) (lf 138550545711156) (lf 1548349))) (node (node (lf 6241624093) (lf 13826064583) (lf 141304224653533) (lf 6241624093)) (node (lf 1384489) (lf 53331750395977) (lf 3309867) (lf 1384489)) (node (lf 29140480991253) (lf 1585320401457250336) (lf 3375481) (lf 29140480991253)) (node (lf 139100906021037) (lf 131407411765419) (lf 136352864600136) (lf 139100906021037)))) (node (node (node (lf 1695903) (lf 140200551866527) (lf 1135037413930598572) (lf 139653412798566)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 17249067261) (lf 10671579287)) (node (lf 129205167055019) (lf 136903761928345) (lf 3457353) (lf 129205167055019)) (node (lf 8120639529) (lf 1603340847750594628) (lf 98966247473176) (lf 8120639529))) (node (node (lf 1237015) (lf 1153025970829459616) (lf 140203773452495) (lf 1237015)) (node (lf 1008894837821505688) (lf 13758980293) (lf 3449251) (lf 1008894837821505688)) (node (lf 8707709976289488486564) (lf 68725987057693) (lf 3490135) (lf 8707709976289488486564)) (node (lf 11584834534455804051498) (lf 1612349146650951718) (lf 1376296) (lf 11584834534455804051498))) (node (node (lf 7969822190145161560200) (lf 13691846853) (lf 136904835801273) (lf 7969822190145161560200)) (node (lf 99517413531813) (lf 7449862223) (lf 3260687) (lf 99517413531813)) (node (lf 8781505959783715651750) (lf 8523604047) (lf 3391851) (lf 8781505959783715651750)) (node (lf 68723570860077) (lf 128108474212521) (lf 125356808634426) (lf 68723570860077))) (node (node (lf 14832345243) (lf 44535120453701) (lf 140754468700348) (lf 14832345243)) (node (lf 128104984289445) (lf 123709085573325) (lf 3473717) (lf 128104984289445)) (node (lf 103366442524836) (lf 123709890961569) (lf 3473785) (lf 103366442524836)) (node (lf 16980091061) (lf 130857655943338) (lf 126458870415456) (lf 16980091061))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137e2b8844e89af15bc227401b89c2006a269c4df0035004626b801089a3134400844b989a60042000c4b900010bfe1c782fe8d030e3c3404469837611a234fc3dd0d3d1d2e0dd874a8ea312a43a84773835a138a3b8c2bf055d1dbe004805c8edb0ab41fe476b83e21c1a3b4c2e1078d1d9e1c48383017a0c923b2c2ad07f11d8e156843707f11d8608c83fc8ebf066432b45898b12115a3aec20f091515f6004805e89fb15f427e455f8b16157a18bc357062d16262c485788eb7105423e44d989b2006a3acc36509291d5e19f81e508e9051e0a48147031d1d56108835d09191c7606181cc89ab00442a084d4862f05ac020819903261c7418b456d8afa15b422747538af215ae2c5856a896b12d4000475183e211f2234c3e1063e11a23a7c00900a91d3606281cc8e97002418f805c8b13162c2c484728e9310d424c474782420732054c0b700d202a23a2c3dd08c5136e1f08468883f07540e6807d09b5107620e8017083d1d0e0b7820903811d0600a801308411cbe2c68547067e1cbc23a473f84220d84246434f869e0d4400c468188aa1a041de473d830605fc04280388ad715ac227472184fe0dca2c2c0eb0e42161239dc2af06691c5e1c783910c2d160e2c287170e19140e136844f0a060ee226cc58309b10bfe1dc82ff073d1ce6227871706211cde10b84988e6b05b40bc4733809a0c2a2c8c0310b2114be2be852e8aa315f42a8473189461192397c07306e91cb61ca84290dfd1cae21383fa8e2b0c441dc86c58aba14f2358c71f0911116e38a845a8d17114c36283088a6714cc345817a8a9309b435840ed832203b40c744dd89ba006a2a1c54306e914de2a58548898f14dc263858708e91ca60ee84748d4f065435346bb8d7612222bdc57b08a91c9e34e85448ccb033c3324725806205f2391c44f0e430eec281c5030ad514262be85088e3f16642adc57d0ab513fe067817909fe19ba38ec53f0a96142a38dc585031e15ac2c585068e3315dc0b586908e2f14e42c5856a8ca309b412b83110ca20c22372c6e508ad1c3e018870f06151c562ab85768e1f1c3c29547118e2205ea389c33707111c462ab84f88e1f131c29b870d80820c4a366c6cd0cdd1c2e36683a08e13116c33183a08c6b113c31a84588e0f0d1c23f47058a9a0e82381c42907711c061ab84888dff03ac1dd46fd84da0ef2134c42907750946128826905051bee07583bc8b0b05bc22744b58b0a12d2267c4cf00351be602083148def00c418644cd899a004237ac35507111bce0cd84568c731a9c23a457b8c7215ea378c03106151bbe366839e8ddb069c22b44b38d1e0e7a258c4b309611bae13683108dd318e429746e788a600c4372c6e50b0116462c886e589860c2a353c6a70b191b8e018817a8acb11c425ec4bd0b11154e2a983088867006c21984e10a821592291c5830a451b8615f82628dbf161c2c9c4c70b2618fa34bc2030d2d1b7624884950436199a36dc2cb04bd1b66165826288371b5420c841b0c9e006436bc20308fd1b5623d847d0402193e1a6864e8da706d405e805c8da307fc0c046cf84ea0f1a366c66308a514b6186852d097b12f4365c57908a5159e2cc84bf08a5147e2b3851e8d9310041d646c784121aba362c6890af11b0e09c80188d8306cc23246bf8366118a35ec4710d771a142c3467586ae1abc2cac675062114ee2be853a8aaf165429b42ff8aae153216cc2ff05a10b5e16b82d889c707ac0bf44bb803612ec27146b983fe11fa35bc42f09111ad6342854c8d671a3c33746378c6e13f2358c38f07711abe1ab848c8d5b10fc24845438d0a150a355c15900450b6616c84888d5306b423244fb8b1613ea33dc67b0911153e2c5854e89cf152c27344bf897e15ea353c4bf0af6115216fc48d05be122a275c58509d50b7618882dd09111a961b182ad066913d62bf855d0775130626084f48ad3113c27c85950ad11a8e20d80188d430f5c34fc1b708c51a762c585888d3706b42314503897a1562262c4c50a051a6629684bd0af2115a34bc2010031130e26185328d2b12a423246938a9a1a462638569089d1a3e18685538aa6159c298468d861a05f4299868b8a961402344c58b0a5913fe32c84fe8d0f122c2bb86858b2a164a341c1a903d6038c0bf46818aae15da33fc38f074519ee33d85928cfb06fc286c4c70a1919ee263857708b119e624f847a8a43130c290467784e20c4416f83b88ceb14ec2be85988ce71164330c66109f519c60b681dd02f1155e2ca85568cdf095c1d14665871e0e82160c2c10cc919b61d883af059a097a333c2ef0ccd19ae09083fe8cd303c41eb83ca8ccf057401145a3862601042d14665858611ea088c11103a1198e2a786618b1615e232fc4550c0903b6022804301d919762d180310b9515762b3855c81db03b431ec63d0001196e016830a8cb313042a94657808206422f6c26d0b460c7c2f646518ca214da32ac2cf07f1194e13685ec8ca3131c295464f8696006226dc3fb07fe04f41618018899f136c25bc011096e133a326c4b3005e12c625880008c9700cc324c001002212c42c184cc8c8f11640c786458aee14162ca85048c87126c24844178aee114a20ac417082a0062320c1eb039d18fe104848a8c7b006c25a858509b518ee26d801a8c7311c431bc4bf0b1918d62b485950aed) (q (ReplayFast.packedGroup 6 0xe1a3d5c0450625079e25c851503cd0da610d84a506d2125227ac0eb033e13d422a44178d22105a0d3c15102d1050e0d381428f2312ac3834789893a124215ac2b3056a0c223adc07700ea0c2a2c4c1dd0b1112f625e84728e4b083c0a3848a823f047c1fd4709834a033c1c887088e2312b43544481819e1202376c38908ba0e122a5c54b02f51a8e26f84e10df11a4e01887110e191a362c5829c8cc30f5413b464d842e128c24a463d867611d22b0c6910b0d14ce1ca87148827104c2088018832703ac1cb8193008600021dec3150d8a0ef2137c26f04e218f2286c58d08e513e601885330619138e0e7813103a9135607183ae82f311340bc445b8d260e7a206c0e307df104c208817f0306021400c43ed83c6102c239435d8356138a139c191028a064a0edc0bd00bd009e01385be828700c4376866102f5032e13983148127116c189402783b6009c104819703ba05b41ae858d0b0e13f4286868502f6032c0df81c109160b7c01780930286137400d800109ee1ec21aec1dd02da1ca4239834106860d7426a84b70ac20fb4206853f09f2143434281bf0382122c16f8093028618ea1f6c16d00e213f43d7817b005e0fba038c5110b320fb2013c1dd02da082424685990b2e1a74287872908e6049c0e0819700e20af426a856109a213f40ee816d0a7e05ec20680270c990fb60df83ed0915076e0ed85be89ff130c26f41db83b6018c27f862a8ce718ec3de86908c9b19f42b644ff895a05b41a786210c9a0c7418c85ab0bea068c1a3841b08fe183c0eb839109fd1936256834f0c42065c326860f019e0e44256816d08ca06e42d5856902da1c92326c4ad0835120612b868c86a30c643da41db83b616fa1a7c78906a20d3a1c9c4190d45076e3d581db00c50d3e3c4875b04020d3a0edc6290c5606940b683470836183c06786730f22075c2bc84810a9e13ec2b5840107261e9c12c81da8023004429441db82da032c0ed817d0c9a13323d5c063095618aa19fc33f0f37078423a406380c6174a095c12b08e51cd60ef847280c7018c316467d87320002031c0630c05146618f851880c719f40314733875e0ecc1ed825e8c6f18dc39446e383461b8a393c63702f5191e394872706e5018e32380630e0b12a4315446783720c7c233467d83ba05b4104833b0e52161c2868685038206fc245848d02861eaa323c35b09e3159c31440ad815a134c278435b8d8e180a031c35b0e0a018c2ec412783be11cc09381be8b670834105863a833b05bc3cd409181d6191a031c5b3012206742e5833b0cfa16642cb859b0a5e14ec34e853708ea11c40ef81e106ae018a33ec6c70b9502462e582090122161c34286ae8123172c104833b012219f424685990b3614bc284853706ea05bc39981908cfb0d5c2e54091867611d40f081df08e208241ab86af0b32166c297853b0a6e018e184831306ea0aec25c84f1011602b2015c0910056018a1aec16d06b90096012831289d710a430d43ef819619221adc70506b618242e2819706761ca42c684bf09fa14bc0b681dd08ae1cd40ed80cb02f614fc31880c9005e1854184856d049e09241d884b107b6133412a85fa86b71c14104835b0c050d7606581270cfa13e2087c3ef021d0d6e19d87290b0e1a14246835b06ba122c0ee816d0a1a06fc0a184eb03811eae1ad835d06761ca4275c58d0a5e18ec27587c30f56018a3e1c02f06151f062ae84d685bb0d7c16e459586be165435b47b386b61eca382c7050ba51ef61c984b48f030d5c18947058f02181c2db816d083617f406786d50f0e100438286008f0318ac3c0816d0f791efe299830a8f7b171420d86d70daa18542008415019e189c382c3910d221c123ddc2490ad51ee601786e48f670b5c1b947b18f5e043a3c0c5bf032e16fc3d983570f62158c3c085968f6f095c1d24501806205ec28084c30de11ed61ed84608daf0d3436b47b3819e1ec620d860e8f5f0e642b647ad822e0fea3d5c0330615076e0b681db006605ea3d4c413076519ce06786730e691e9e06783a48f0f1e241a5834d0f0d032e0b680ca8f4b0e542b541d9867207622c9c5930aed0bde214863e83b30bdc1b940cb83b2032c0bc45238a4613323d1c3cf0c31092e2cc859b0a5e14ec125856c8f430304336479f84da1c523cec1b908d51e6e10481908f330e54214856b0b2e12223cbc2ef04ed1e5622b85770d0a158a3c9c20d0416133a3c8c1a508a91e3e0b787848f1b0f542304787882a1a5c23e424b8a6e0c441b9824b06160c24017827f05661e1a3c5c1b908c91e2623d847f040610523c3c25b0962146a3c2c56b0b2d1e0e200847a8f0305b434484fb0ad605f439a8393006600bc0ec84b1099a0ce412c83088eff166425f877d88aa1dee0cf819b0b65063e0b7818e85c70b8c17682a2883f048420f459d8342067c2ce4779813a02fa3bbc15702b6031a3bac0f30799162e176827a84d30e5413445758aea189c20186148aeb189c2b886148ae71c5c201839e8ae30e441cf456f8c42100c307456384121232097c169026e04bc1fd454b8c6e11ca2a0c3f90a2e109229fc0cf0ce1119e1ea84668a330f6c233451787f204cc1ff40118a2e004200dc5410035134e2b184d28973158c25c40018aea0002279c57509e5143e2c5850e89d3146427444e18a9614fa227c573089d) (ReplayFast.packedGroup 6 0x72c010801f049e22141d5888905520ab417582e90e66097c14a829707a20f7c4488220912712941c1489181ea224232ec65d06192246063812302621244115822f0ffa05fc314888f88a615e4344888d8ba61bdc2d548898396008400f88890441222e34b8482911322141d581cb0042007c1b5887d00d60054009825f05120a4c1e883df05e610ec443c1230ebd22160e58021003e098c370801500d621f41104883873e21ac238487d86d60cd22b9c6230c22186c31787d90d6a15ca275c71710fa220433184eb0c45220630684290c1521fe24685990a5e12fc22987c70c0921d6318863310ea182243ec48b0b32154425f83a310f7114c30846e78c3a17fc30d86e70b9d20a62b7862d0c321884307886f105115d61ab85fe8a6318b41ab8602839715d410b853107b6097c0e582bf0fea0d541ed83cf0a6718b430c862110de10a429948798c5a1864134862090df186413685f48a6315d410b824f04c61b8413082c50fea0a241ea83e107860d8c29887510c5514c638b83550a611c5e38b860d072a182a298c56f040e14c443c848d0b3215442ad839f0c1a182c39685b88ebf03d40634575849e15d41b1887310ed13c6278848c8aeb15d4127875f03960a54149886f10ef21dc31548798f8e182243bc6290c0621d619d868a87871fd422182f283970eac10b825f07860afc3fa83350886072c1e080c690e30d5c30247098c4216fc30786290e12174a2bac217049e1b843fa857506aa0d8c438887383e2120a438c62b040e14c418488678676180a2bac24f042e1b843fa833510ce072c22183c1018e03242ba486f870608bc1c2486d86ae17f2435c33b0bf921a60bf8185035e00e22bac6210c1e18a41c886628a6314ac29886850cb212342ba475f8ebe0aa4425475f866a071c24143c38756097c15f82c5066a0bcc0e582790786031a283c5070af2114c3af85ac90cf098c13082c505120bca432c36701360e12148c291058a097a431c12d099d21860f9882c90bf027c024485d8722116a3e6c26d0502148426f4205802a005c102410781aa041a3e2c3d3079105960b2810289e713cc268428785061f341434135826a05a21c0c00d0642016a042c0e5010a0eca041c00d00b601541c0832080ff0b3c254807f0482020c00c86bf8266073203fc2cf026e006403f81ce885b10b43e2450983fa07ec00c40ed8a1215b41cb80ec8d631afc360831f07c909a621486b104d1216e06a817e8f2f0f243cb83ca90b312b4232485781ba0eca42ac00b0539047608e802290a7031409180210eee0f341e483d104ed21462208492909f07bc0f68018909b0f4429a484b890621260fc81f70031211e21f849905da0f32422c26d0e71210e24582df0865210608a81cc907f06540c1877a907b04b40f347ff87221ffa41dc36d0045135607184d507620b340424839870e0e2c16383048eaf04f409d81868dcf114c2c085370aee1a142bc869d06ae0cec380875706ea1b9c3d9848d011a0524056429b87aa0a7c14d831f001520de2548786906b035c3bb483388821262418c09f00d520be1e883c8905b019c0e9482b84361d4e10c80228b3705bc3a9401186760d5c32885990b2e166c297853b0d3a14dc184830b062211c423a87e304b201d4138840b0021041e078810685ff095c17f482988520bfa413c36300450ef602083bc904b095c13682fe904705bc2e348218ac211c21a9c01306a50a361c7839e85170a2c14682d0903f10ec24846f5887a124a285c15d088d13860b580410062066432b85070a161a2427384e106160cdc37a481d84f60a8415182c504c5206e20083f90add042e004810a9033056c0114027890a009a349c16b0d2515ce1f48572888b01ec00c444388860084222402782e6009a349c1990d251c0e1ca87028d9f10d41e645358d9e008a274c33b0c71013e02784e90a69205e0f8847e831f08240c7481581ba1cf2409c4a908f505ee0cd817a901f109c407454b83ba152a408c031033205ea407c4a3092120360ee84728de7038c0d4817e8777163425f86f2828b10c4245814507751d7e0b5875e87770e3c1dd480b891a025418946fb868611d212ac34104aa0c222acc5590df520261e7846285bb155c34282dc900f03740c248058b32165c297869d0d920c22401c039030920060d184f88cc7114c33183a28fff100c1d0401180220be2364c24f0d9211c23fec04900b91fee1e984248ff317ac39685e28feb04841fe4085830605fc04287f483eb05fc0f9c1f303ea00623fbc18302fe0ebc1d88085059a1fd609e80188fe70c8c005829e8fe3086c24a47ef893e1fb6220821909251fae03e806a8fd304ec0bf47e7872218d23f2c083017d1f8e1ab83728fc3127423d47df862a0b6c18946f586261bd4027434f89560d3a3eec0cd0c911f6e020804e8f1b0c643c646718062120231bc6370ce1047e21c811e8d1f10d4249448184ae1a3c240466f86be1ada240c0cf0902113433747d98852122a3ebc2d705f5132626480068f070cdc3c147d58946118a3e9c2f107f1023e21d836b09310236046808f09191f4605b83848f9f05c42b547cd85aa0bea37ac0ab0de91f2e16d83b88f93055c0ea47838f060e7a3e3c33b06111f1621584d8832308440c8809709191ed615c847083b70c740ed47b18306088c0c247af8452))) (q (q (ReplayFast.packedGroup 6 0xcd404c83888163009427481a5004a015c1d581cb07be097428984af016213c401082ad03861db41fc83fd11b60cd40b4846e8163007c00e844b025e090405887ad0031144e149829507ee015c1d584f1055a0d8c137c26f0669070e15687d2834b009402b81cb034a0f441e98763038612bc12787d904be017c1fc8017040a109c0d388750a260cd41aa809d0912090c2cc8195035614bc25f86450f8e197a289c875095e0264121819503561914289887f0bcd144e298867a83871d8c0eb824f0fb2097c02f83fd002a0b141b380b707ee043419a8389064a01844188233010600b429685e702de070c18684c30a25069601281a509d1049e09385dc89d31f6412f83f907fa236400a88db003e112a0d2c02500ae0a5414981a507ee0eac3f586a509e106960eb83df04ba142403186310c3616d42ee85c7034a13a2278c11d07f6206406343f786ce1f42012c0571156009208bc499119e0cd2012c057039600941b684f10e92125424c84a5003a015c1d5867907be09743af83f7022e0cd403280188cf3015c1d5824f07ce1f641fe8335021a0184315862908a615e4344850f0cf2188c27988cb0f8e177233cc8df005a14b2279c7c70b9513c61b6801d003e0eac24c844707a20f0412f80c7002e214a237c079048100960e5802506ca105e252849484df01ac00a807904be0a541498384804b015c0e58025011e008c21e8822804b0eac127841706aa0dac14480230eee1dd431484530aee155c2bc8689028218ac296831306221f1c012804504de17fa20bc3ab0932233c19a806b002a004c12f83d107be1ddc443405f8fb22364011405780ae1b6423d848304c6098413286e103ae005414a829711ce007c00e846f082e0fe4472844b03fe08cc11c83d9007a017c31180630286171a068c4f301a1105e02b86d904ca1b84131801504c20a54473846f0cf2120c0ff88d507b21c5c311862d09e2105c43848e78dc21b64131801500d60cd41aa84f111cb015c36c867891c71dd401148dd808609ba278c62d09e208242f248d5890618460ff888480af093c30886d904c6098413286e1002a0a5414b83f907fa236446d805708df0d9c46a4057803e030c08688dd07c6112c314836d066a018404c809f00ae00f401c81a900b9015e22985790d12015c46f86231106114c2bc869d116211bc435838f11c30cec2ff48df8352060a46ec427086a21d446e85e70c5e21fe438820910fd237622985770d0a14c424448db80d60474178833491b30fe40ab83fc91af158c2f24113822603bc063417b82f6174a441c5d70dee16ba237c4530af2143c2a7887b10d60e7c2f2846f038521ee22985790d3a22c2308c24f09d61b64131826104ca1b844448015052a18441ec8717110623541aa836510f5235619a8385013201aa308c3e311aa0d54456836506ce0d8c01187750c5a109c2448599097e114c30848ad89d622b246ac4eb066a01ac04c8385115b18a445684530af2153c315886b0ae21882469c0df02fd234640685ca90f718b421484890b32154425f839f10f5233e1758770919b17ac31985d9119707740e14823823a0fea35ac6fd0309188e0b588228c23179c30886230c5e100c2b186b50ae1232610485e88c8b17a431785af02de0824229859d0c8a195a3a1c29505260e0a17bc16f0ad507862f4861d05ee1892093c16f04121d0c31f8191024e0b7c0f08147099d231e308886b0d1510a630c84290c4123160d6818091870d8c17948c182aa04641fd83fd055a112a45fc64f03ee22f608a81d29177006408c832907f922e608b83fc916f10ec4154091833e024245ac4a908351b8e2e285d90dc616c2459c349003122c62f287290ba522a634586308f631ec42848039035605fa110c01f0441072e45483ab1162072a1c5c22904560e2a458c2cb0e6622be19b824f115b1a2c31448ab893e106a34cc69906111db608b876d0045141e34e85070ba922a636c81ca8443008411048a782de18d2452c1f30309228e450862c8e5b189430e872d0b8522862e980270bc9227e3be86308ff317843fc85b48f5f08ac3d747d9857e097a318c5e70c62009c2ea44ff89fe0c2230dc5e90c66009c2eb45f78c62188c2fb861b0fb209b438f870285130a2413b454b8bca152c2e944f189e218b2441c62908a615e42a7869d0c5615bc441489d8ade11ca132c293058a0992444c28904c113ae2b7862a8397072c27588890756225444e802300d2029c19a87710556048412f83fb07a2112a44ec1591133046c0634895843a087c011488989d6072c3708889014e2192444c33500d2219610980228c1b16e4305860d0fb21c7c39644eb839622541498295049e13ac1d583d107be09741ed88890ee20554011886502aa008c050809b040e226422583fb022e006444588751136166429784bf113a018c3be85e6913b1424043802d0619226e298848c913305543a9c21b0045050e2f381430b4105560ae815507f513ae0e5889505120a5412782630dc2224400a8889002e008c035815d066a0fe43a9877506de13ac1f0871101cd13ae2758573895611ea275c0c9040e1c5c2b9866309d515ce2b9863089d713ac30a489782de116a44ac26104be0eac15f88899112224605380a10669222601186ab02aa031a442c0630bc91bf603d806a85d3187c37e85fa8397) (ReplayFast.packedGroup 6 0x5c1f080e711121b841328025039604c403481cf066a075c1aa862d08e610a435d41318e2e04c40eb84730b1a14bc2b6816b09e5045e0278041005e050c130844311121b841328025039609bc4618023023612b40ea83310e85013e017804104c20f8413180170286017c0e580e7009d0106017802507b61f643fa802f07561ccc162814307b609e43ec83dd004a017c0e5824f022e110c0208621034a01a40d38334834b186431681a5034f0d5429941a587860784074853104d104c60e7874d06620f0c0f0404184de230c01181e1023603a43a681d503ae0cc42568389017a01042e485cf0ba2167c13683950779010609885bd0b52065c020413182d604c426f84c3111904c60b583950b7620042d341178756013e251849509260dac3bb8446805f0094439802e808305ac27c402f808200bc130829511121b8413280250396093c1f1804f0fea110c456826f1186008c119811b01de03fc0af404f8dc21fd412781170e2e013c119836b092a18a427584a50dde0a5a027c0c9040a0afa020c02510e600bc02f826107b21b8401287f509d61c22017c04f004a010414a87d9064209bc12f82b105220eac02f81cb049e1fd40d381b30c52188422982d3005e0dc421388c304ce15dc2ab83150622025c316857f0a3e15dc342842d0bea14943eb8280805f114c2bb86850ba618b4041848b005e05ac39f820f0d2219f426e404f804a0eac020829505221f64190826f0fb2009413c81cb07ce08cc1b184170785010602f8131034a0f4412f82c50fb20f4c012824f10ee09bc0d98363070a02ac05e888f0b8217542d681970dee00c4020804e834f045c0d3874d108e07820d3c1c903aa031c19883c1093104c61d58131034e1f64012826f04be0b1413c83e704660d8c1c184a50785069e0d2824f10ed069643980248263009412e884b004a072c12e81a7049e0e0409887f5034904c619981cf03aa04c40f7801887030e0419783310fea073c0e481d487031cdc1fc833500ce0064149c1ed1081069e12e802503960a4c1b18367034d0a4e149802503960e141c1823901760e021fcc8cf07ef0ccc1d1c12103a90e064208018822f01a41b6811680bf017c1318015004a072c0f581cd0186049a192c7010c010afe14b83a30cc6154c317833b0c090a5e463861285130514267426f80d20d9c19a423383c203bc011420586ca224a02fc02507561dcc02f41c98392046c08b887d1075017e1d5802500be0f4412f8203802a049a0d9c3ab051206ca0f0c899004506ce47187770045069e01181838236053619881d4824f07ac1ae880280bf00940e5805f0d060f9a058c3f911b2112a041c52d0c51017e1d5825d03e607340e788a5022a1112012c025024e017c36c881280bf020c012812704c20f8402f88a281070094093826107aa0f8414b82950db2017c12786e1035a18b4041817f01860ff42f2871709d6225c104860c8107075c04184eb016210a4239858d0b0e156c1924083835a0ff406180830e79049e01283db079e0eac02f81cb0e661b6c2748017002a0f6c36d812707b61f641ee800d075606b402a81830072020c22e8051048605a40a5814d018d020e0d686c104721ff4041805c830b0c743884127879e0f6c1ee88a1013d017e012812700be050e1e783d504c1049e012849b08f611f416586d90c9e04e439940cf819e18da02fc1cb004a00f402f826304c2005400b829507c2128c3548495092608141b681a7047a09040dc80be80bf00940e583ab07b6128c24a849306da0dac3bb805f088d03f6433862a80af238430e4055830a05fc0d98038807b12843ac40258c52009419b824f0d15009602b802500aa120c01e83d30c2215cc02a403d8c52009401e80990c5900f6093876300ae0f4c012805508f6120c07e81d70ae6222c0ff820304660afc02f80630c46020c2e3803d0702050a093c057004a015424184e901fb097434b40b18e5a1c7c0f0409f8bd6189c30f85c502de03ac1ca80fd09ad01ae035833480ab0154058802500ae0fdc23783f704be0ac43ec83ab049e18a4316826f013e114c2bc85770d3a143c342850511ae0d5419a80610dfa06140c1883f03ae049a137c62d04de0d542b388d684df0fdc3ec826e88df0f4c316809908dd0fde31483d107be18b421484530afe15dc2ae83258d0a18fc3fc42e9804e174a04fc61b1152018c04f40fd8aba0ba207dc5e9013f0cec2ee40558162009402b81cb00a9026621484530aee1a140e14083814a026202ac01f0ee200741d5824f01060f4c1ef825f002e0b14091887706ce02dc1fb8335013e031c19280fb01fa0154016862d0a5a11be2f382090bed026604f83348107007c3b8824f08de097c16280830c5a12bc00e801702d218a422985790aee1a7428786850a0a026419a8355013a12342b18241119217740eb863c813312bc00e801702d20ac403080990482090c0eb8205032a049e0d586450c7a049a041c36707ee04bc19a809f064a18a431688a10a5a06ac016808288df093c14a829307a20fdc0d2c62908a621d42bb84290d0a1c0430140b1804a015c0e581a501620f441e987630fb2097c02f83f907fa22e41628427034e043423784af0482027404c833488df0fdc1b380b7064a0cd411d80610356188c44f85790aee143c34288cd038718fc2f2412f86ce)) (q (ReplayFast.packedGroup 6 0x5e03e8017115606220d3c49d068e1e2406d8707092a1fac147850a83130f8c0d3801700fa127c36b8491092a036c0c4850b05d601aa147c2eb066906260c485e508a615dc38b83530ba5069e00b807d01c3127c3c3406585720aea00bc62b07ee110c032823300fa111406d8017094a114c2bc869d034e1254070850a834f0cdc206829081c30bac19a80dd034d005e00b80650bca0f043be40178c56019422280db07ee0f7c221823300fa03840718017034e1ddc19a82eb088d038641a84a5088e0b943b38337081e0eec2e940db803e00742234017866e0a4420786a7002d02ce25287f080cb01f4222843d08860fdc07083e7051e08cc01180b308260fd41a4806481670ecc06180db07fa0aac00c80b3094a0a5a222c07d088a110a147c43b055a0fec148828e85e710ec3b240e180fa110c1fb823301c20a4422e82f3087a008c06b83b308260fd4032c06506690bce03e844305e6117621d8445894a1242221c3f708a615e4315869d046603f423884010766037445840e181c21ea220bc5e508a60f061e08618881f11c420083b301c622c21e0c3c10c41103623884010766039445843fb855a145a1dcc3b908a501e603c806a87f30ab42a043f788a615e430c85e50c1e0fce1c782f687e30aac32a42f390561262147c301003e0bcc43e806b051e01e41c243ef802a0b3c03543c38c3a17a4312845307830e542cd43bd87f6030c1d943b98b3617a21d5c3ab0bdd07860f0862487571bac30543a986ca0d2405d838886ef087420f415584360db424b407d80fa0554307429383fe1e420aac1550c510596327847702ce08f20aac61902aa05942e94283882a120a0aac15500fa0f8c0d481ff10b506260d481ff11a6193a0aac1550c5905961c78085833602120aac07d0c1e055430c40ef81de05920aac62b0c52055422985790aee1a142ab848d071e0c4c14981890ad5055631484530c5215e42bf85770d121a74146855d0d0a051414185770d0a15e434e838f09160ddc0aa4283871e10bc1bb8282874f06842d5439f8242031a1c3c34506060e0a1bdc37b017a21521c0c84f042609021bbc40b0e1604a4239428788161cd2003c4cb0a4e001c143435382da1a42192c86100310bee1fb87f485f3213c15942b7840e0aca12cc37506e6023426c852505f2096415b839e85b71adc3c9848c858b13641bb82bf8a4a0be215ec3430f350ace0e781cd00ce0aca15dc2bd073d0ace08c8018851b1a742a784090f6a0a320aac38f0af2153c0aa85770d0a15fc2ae81450d3a1a2424383b905b60a0a158c2bb08e10a660f286fa85270c4c0c5863485070d8431d84b702bf0d0c3ad847482ab0964204839e810b1c6422a4017802e021203ec62d0466057c03e840f0766103c06183fd05560554445407d80fa18a213cc27908a902660ca82990b3901f603e809883f3007c1b3873a80fb057c03e839303f2019c20786290ace064c10381ce82bf18b4314815f05060f7c2f2829308a50a9e1d483ee853300dc0c342938aee1a142c988d7090e05bc2df80910c310a160cf85be85070a0c0af823307ce026407183b303521032141c28302be0a1431184530412174c31585790d3a12fc0ee880d021b1004086428582be1792141c15f013109e62148592849b12ec294824c821b14442cc81bf09160434395424d85060a1415982fa84670e9c012415f80fa057c102c4130822019c42782038242074a0afc15f00fa0ea410282030845081600b80130f6208ca0c9c4290915057e03e820507be1004316815f0466108c158862b0c5210a43bd877d0cf615e42bb82990d3a157c282847303ae01dc1af81cd021a174c0f1824d0c2e16f426884f502d6064a126c3f307e2093429182a6846707b435f4205846618a4102862c84670f9c221807d07520a4c21182c3059e0b2419a806904f20bcc119429380fa07b40998293039a081c2fb42938c5a10a42298687040e0a4a14cc5790afe1a742ae84710e590a5615587f482ab036c327407d80fa00941d980db0c9e21ca03ec07d0fea048413282ab055a0fec06d80190896019c0aa83a284cb1fd409080c7055a0fec0ad844a80fb01f431642378d7a122a03ec07d004a215a102c355040901f603e80d7057d01f603e835504c901f60af802500fa01a41d980c303a9057e21482950c5101f615f82c5018607340ea807d003218a40eb80c101860f9c22182990046057c11b8235052e18ac22985790d3a03f423a429785220a5a14cc02505310b160618429027218a414a81cc857f00941d9402f83da1d340174239870608e41c2429988520bf415482d107860a4413386e708a615fc2bb855d0d0a1c0c192429787120a641c34295840e1dfc2454291868a22ca140c01706a509a62c685510392183a131c4eb0ac9009601282cb04c60eac01282cb0e6609a2137c32b09c509a6457802480ab07cc02a42658b7e1864075887884bf213c0e841f789521b52088c1f7022108162b3811683c30cec30041cb8d2616aa0d9c1eb035a06ca0e4c1c90ae217420e4c5710f4e16f20d9c1cd029608f20d3c7eb0d6906962e980fd0e1e16aa098c6ff0b71045e214848880bf01a40ea404f85da0bc41e6404183c203cc011402f822a031a012c02500821b843fa802f004a1d44127802f0082098402781170c56050c275805f04c6) (ReplayFast.packedGroup 6 0x5941aa817302da0b8c05288370ada15ac2cc85390dd60d540318117013a17ea052c35502e6018c04e80a485c705b42b58539044105960b285e484831ba4378416586d60d5412081b90946059445a8731063e106a0b2c6030372128c0b2882b0e62124c18f84270e2a09b42fc424189460db41b5835502e60b8c36b8779004622d42518219092605441218241036e0804073877685c70b8c2c185ae85c705b42b5853902ca168a052c16d06fa103a04ec31f00120f84171836f014a02743a5441b8c1e17d412b86eb0ca214e42a78782881f21142fc437d82da0594329873886f70cdc148830b0f8604943254377807a18a21acc485113501fe03f875084e309c42ca432386fa0dea03fc47900fd06ce10981b2813302643bd42ff887a0dda14fc4ab083509ee1ac87aa82cb05b419d82fe821706d4085403d807a20dc01e84a902c908862d585310e19059601e840d007a059445a803d002e1184231847b08fe04f43a0842105820b34164806b003e09ec0dc81b70fe5059601e81b1053e00f400b88a30c9e07dc09b813b06961a5c0db81650442041214fc03d106e00f400b849b08c2118c24a8643034e142c20d81b703721b7411182e500160c8c23f86d9053d014e256869a807b005c029803d07cf06b41bfc0dd0fed0ba60b68729100a163444d866f0a5e15b42d987c3072e12d215dc0570b4e033e2c88728807b014c15d862b0bca00f431684ad0d3e0ba201ec01705ea12b401e849108c2118c34f82290632065445b8427019e188c28585d305ca1c4c1bf40cf819e17821bfc1dd06fd0aee31580530576005c1efc62d0767180c19d8357100a235a15dc053002e128c24a849108c2118c34f86dd043206e419188b70372002c31184470ba60b9414f824f05760ca60ee85e4857706e40ca84f90b550a860dc846284371f1c32e40538c56183c2f282a100a6086c2f88257002e0aec17ac4ad063a1e7215dc4ad002e169c15d869b0b9d0aee0b781dd033213e210dc4ad002e0c6410d846b0c3e06b40db88a085430e3c02984ad002e0a8415d846b03720f7a15dc38f063a0f7a150c38f00a612b400b831908d606540d681b70c46086c17a844f098a14fc2df421b895a0c6423581b9036e002c01e86dd0f5e1b6415041a3834619c2029c62b00a606b40dc80fd05761792029c21b0946014a17fc5610e51086e10d86188577188c2e985ab116207740cc80310e4d086e31585e502070ecc316407b80f600e204fc65b0301014e2318017802e0ca4455809e802f005c04f83290936014c1a383e70fc1014e00b821b06520f8415d809f09361254321842703ee06dc3c3862308ca1c5c285832305d60bfc19b864f08f2059c09d824500a6040c07487230c1617c412b84fe84370f94194809f002e126c24a864303ee1b7436b87870436142c17582e505fe193c23c8137081e117c0dc800b0db20a72207c465048a0c7c05f42ff8936125423d874105fd0ca604f8017116a005c04f8329094e10361a3847b07cf1c1c1a386d70d2e0b04164812f00d50886122822101361aaa194c2bb0c46005c19483e10c32183c1c783e686530ca430c43fd80c617821fac0270c290f9e29883e390de1ce2194c2bb013e005c2f2860f0ba616fc1c7816d0d221534332840103ed0bfe448806a8577005c04f81b183ee12a40d681ff0d721fa4327409f813e1862067c1b10bb5027e00b80cf013e0fd415d409f813e005c06783dd11450bd62e382e90bb1044e256831d017a06e441c801f0ff9034e1ca8502819f033c069860f002e0f841c785e5101e0ff2069c60f019e005c04f84a30922109c1c785e50bea174c2a4816d0f81033e00b80d307c2033c08942978bea21bc17f4113813e005c14b862302250a3e12b845a8227183c2fa838f04ae0f7c3e680bd05ea1bb2067c09f066e033c27586230c561c5c41040d3813e228a067c017019e06dc06783e3002e0a44147832901a622e40898137027a112c11084ad04790f8e00b83e1052d0ea61678424852f0f9c31640cf852e065404f83371142033c2ec437f8a0216aa067c8a10c6617ac30a80cf0b890a5e04f8885002e0f9418c8858816706b4398409f813e02cc14b82bb802e128c00b83dd0922109c15d409f852e005c05983dd07b6027c21482bb8bca18841ca83fc852f005c059823310ae06b415341b18b6a168413680eb0df21b141df410d835a205206dc5e50bea180c10483ba816718ac14b80b3083a009406d810d0c1d036e00b803d0942124406d850b0cce0aec17282eb07c606c4232850907520064035816706fe09121f1c3e50d620c6442a410d8166005c20683e10bea095c41440b38c1e0a5c00b810d0942124421e843b01650f7e2f2886f07c616aa059c0b3004504362f28017081a06c41f0838f0c5a17d412b83df041205bc0eb810c881b005c14b83e507e30c6438842978c5617941f884eb0e2e0a5a1fec5850b7d0a5e14b860287e30fc400b862d07eb128c24a88b709210fc61d985e487cf183c24280fd0bea14c432843b38c1e121430185310765043622d856d02190f8e0b786a2814702f418e805d0ffa028c11f43df84ae06040bf802d01921aca1ddc26d0ce90ece008856286a7220430a42bb803e00541a282a900d5055606d8154802f005c314429782de0622147c32907e215020c4c33b1041)))) (q (q (ReplayFast.packedGroup 6 0x174c37b816b006206642b5817d073a183a069c4ad05ea06e405e831d0ffa0f9408082428077004425680ff007603940d980d281cb0d9c41340cf85ea06e405e831d0ffa0f7400640a38396174a040c1b9019d00ee00884ad052a213c01d8773035a1a0c0d980e5026a060400c8081048900ee00884ad052a213c07f869f001a028c1978295109e0d8c058803b0662104c05d8086814712b40dc80a281ff0044076810d01fe18b4256811707ca1a6c08941178022043407680ff0c5a044c06a877282271c5c27581130c16173c2f8816b051d044e21484eb052e183a086c011095a1a7c00680ff02260434069c62d0c3210a42e9816b0c42034c2fa40ff802203b408b81770c560cdc1a28291034a08541098023040e23041fc8401084e08dc07f41a584de0a420bbc01101da045c2568177040e08541098023055a1fd419a866b0802071c21382e5071202f4114807b0b56060427085c90b9a20942e74177802218ac17c82fb0e8e0b2420081d703d608e418e85ab0a1a13f42e9813982d6204208bc011022e04e4156829505f2055610a886482731fd41328334822f0a541a48291082604644608761065a097a07fc61f0bf6209430a40ed894e1daa06bc217092902fe167842280ff12a403f40ab88ea11cc0f0840310d5015e09c80e680ab07443b0401188a20294008877303d606b402a84a3042e1f540d9823d01fe04d202ac0570022180c0d68451014a07ac0c0802d02e606f402a833b061614bc2c6860f08e21024298858d067611d4238872f1079015600881b10c55004602b8451014a004402a84a3042e12540aa849306d6111c0a880ab0c0613ac2518217092a0d5438b80bf0b9e09fc30e40bf817e06e40d240bf89d6128c10b8493084e1c5c398823d048607bc05f879f0c560c7c13f85c88157085c251807f80fe205a02ac05700221c5c02a84eb0c0618ac0c480ed067611c42c685870aa21a1406b85d90c2a05dc1d040558c06114405284a9102e07dc3278137002218b42548817015601fc10381b900aa166429d8220815712a440b833703e208f4122820701560d5c2a1805480231144052827100ae20dc301862b0c5a186419d860f0022174a02bc05708a2029406e877281db0cec185852b0d0a18b406bc357022d015e30c88b500ae035c2518451014a085c24a83550c420e542e981a502d60b6c1f140d78c3222d402b86030c5a0e6c2148357091216642cb852f0d3a035c19d863d0ba60c2c0ba824a81af0d5c2eb862502d61e6202bc451014a09c422880a5052a213c45a839b01ae17fc2e7861f00ae15d40b5824b056e0d6206bc451014a0a5442782b30c5a11440528213042a081c06b82e306b2172c2db80230b3205ac0cb82d301d90b8e1718451014a0ba410382fb060b09941d142e986760d641dd880507b617d2132c0670825035e22880a50242035c14a82e904c90a56208829485d3104c427882c85c722d431542db8372146215dc171000101561ab8429091d004e1d783b1059a0154009842283eb03741cf41f383e607d40c080e5006e00620e8c32d03a10a8617f808f0532008a138c271112a0a6417f8022853301a41d14271855a10ec335425985020ea2008c0110d5e0d5c3288271071e05ac2b68691041e151c2a6825884ff0cec0b5882084630c641ed846a820700f41b283550c32040c11881648467011446e410387e218542fd838f04fd0296052862881b70cec344869d0d921f1a059c1a909a9029630c80a501660b8c31580a50166174c119838f0206036c2ef41038466040c06dc29901b618b214cc1ad07b60dfa119c395071e0b8c01e836b06da128c119882b05321892119c03d035a1f5425183550c1e1d141ed82330c060cec31085bf0bea21bc07586eb0a7214f434e855d08e20efc200842707790a6637a8022816718642e985e50166180c316816f0f0a1b1a059c1b1007a0d542f281ad0faa02cc25182990e8a0f6c17b85bf10de156214cc29902de160c2f68738853318ac19d860f0ca2160c2fa831f0b5509fe0b7884482cb1e3c2b140a58c5202761bb809d014a17941b2836306ce0d5430c82e302ca08c431581dd004e0f7417a81ca84630e3c307416d836e136a0b2c2e3072e0e541c784ad0c66008c30a862703ba0d442fd86eb0a721a2427d825506f605942088413060a02ec1c6831d0d2616c20b2c4ad06a211340b988d905561f6439983ad01920f740bc800d0dc60654067c0bd063a1ff2052c6190bca0ddc04e8355014a0d1c253847b08fe22d434b82c908360c641c6823108c902961bb809d0c560d941aa84ad014a05b4067816508d20f6c1fa40cf819e0f840b2416d895a0d5417a80cf036e11ac18c816582da0f8a067c1dd02da05cc01385690dc502960b686910ad6161c2cb872905320fb41a082db0c5902761bb80a505c6033c2ff85e106aa05cc02b861d02ca0ff415d86470e5202742c685f10a5e14ec3e3827f0621059630e836b06da128c0118219092610f438b82bb0f460a82067c2e30bca05941c7817300c60d54067809d06fa0f741ef862a819f05cc03180cf07ba0ba430483b30c0d0ba60b98063019e0f74315862d06760ba21bec61310d60eac0ee84c6819f184c43580cf0b4905961b5836d02c90b8e45a88370e2d0596251839500460864249843d0c41029630c83770bca) (q (ReplayFast.packedGroup 6 0x179407083c0809b011c10e849f0929011e1b5836d0046011c026800b00aa128c347405580160db41b5815900aa1984367404d808e0bfc04580a501c20d540768141017e114c19d85790aee160425f86890aae14dc397830b06220c4c1b9837505aa013205fc0bf0c3903b602382ff011602940a083550bfe02fe22985770aae0c441198312811718a422980470aee155c21e83550622099c3ba4047808e002c25187ec808f18a4023814106aa022c301862101fa18ac30c839508a615e42bf85770b0212fc344855d0aae14dc397830b0cee0c4c02683748117011c455871708a615e4086849f043207c4076847e808f18a4088808b08a60db41b583550af215dc34e85570622099c02387ef07a213ac05f847103c203ec081886a817f02fc1dc408b8fde0d540458452822308640c1408b8b0214dc2bb85570af21a24301862b067603fc3e3404d81160134056410d85ee1792081c4530af20e4417b40ff8bea1c8418840ed8c9e0c9c08840e78432126206cc5af0b121682069c1b50edd033e31583290ba502fe31283910c2502ae10c843d092d02a60d784d4814f086441940a391a21772040c36b0d5901fe251836d0fe1017e2ed85df0bc6095c42e404f88720ffa01dc01300760db4326403b8026002c25182170c9a21441b58022804b008c13b84410ee9004e009802500d2029c1d18013004a029c005801d003e1124051866100bd0096009800b004a00ec055836e80770cc4005836300750096009802502320c9c45f40258026002c01283d7079e0f54198803b009e0d8c06280ff03a50096009800b0082008c02a80250299010617682f1078d00ee011811b03aa01540ae83d5005f09dc3ba402582a6055c1e440138016004c01280ab003e03b425686a1005e0f3c1ea8143083a0034040803b015201043b980c301b20c92020c0410ba500ee1a282910656213c45e402f895a002c01d846308c2030406283190cda098420e802f0446089c09f81d3052201fa017c03b018200f40178291019d02a615482d880ff019c19982d90031010630785ab0b7e068c2fa40258026002c03f84ad0d4202a41e783d504ee028c01180410366015c01240a3803a085422480a281530404230831904ed009606080c3079a00940e6409d8ffe045a03fc00b00fe0f5413b80d300160854054407f801602a410a8054802701fc00982070016027405580e707ae0f3c1ea8143083a03fc05f877301b2030406181d3064a0ccc195815081cf002c0558021003e00ec07880c10ee6040c05f82750a6a109c172829b049e119c07340bf81fa02fa081c00b0cda0ec442682db049e109c073c62d09161664297821b110502ae15680aa817f13ac315860f01ce11c2055c4370cd5027608c832b117d01fe0aa801280ab011c3558667079100960ae84488027002c03f8013004a027402a80ab00760f5c1ea80ff0656073a055c6d900fe1d34078884f058e03fc13a829a813b0a041e7803b022602fc06083ae804b004c005807f0502009405f809d01560f5c1ea827701fe028c0e68157089102ae086800a813b0f3c1d783ad0596213c38e40258026002c03f802504b2040a012c3050205004e00581190026044c012841d013a0cd4033811507aa09d401d80cf0cd203043a6824f0ee6075c275862b0c1e02ac2c685510391045608c841d04c2033c1eb80ff0e9a073408a801902a30b4417282e1079903fe315860f09d6075c0f580ab01cf09a412b85f4819f00ec3a6884f05a20b943b4409d85d60aa4173884f0e9a0f32012c00b079e00ec060874d0f420ec412e884e8027046400581630026107401283d50202017c1e2844902a21ddc0ab80cf039a0ccc0f5884f03da0a2c07381b70211009608c816300261074183827701fd004e005816302320f3c012801300be0b6c2248157039a075c04e4163801602a614c80a8823312a440b40558ec6015412c41178f6e17ca089c437083d043602f832b0f921122081c299023e008a080c3cb078e056c22440ff801609840518449019e046c3bb80670666073416886c2815302a420f40d391c602a621c802280bf0f2407980c500be008a051c3cd11c6031402f405586962124327834d082a046402a409d8a62028a03dc61510da0c42023c3cb10320f1a009c3cf01ba004a012c277004a19b201ec2eb05ce0f1a01dc3c905de0f2a012c0c10795002e005801106ca193401e400b8022114401d800b013a174c25681ad0462034a005c011095a00ec18c816d00161dcc0f581ad036604d41228181018602f403d81d280170044256803b0632002c10a821300460d8c180838b08c9002e0808011008e0d9c256803b063205b403f83630046043420e846108ca00940dc800b0b160c8c14e8303109e0e040a581cc808f004401d8319095a0e1c427807f0202043427585d308ca06e40818047066e02a41c1830101fe008a086c011095a00ec18c816d021a0bec23281b900160be418182cd0d190436008803b063212b41c382f8820718ac12085aa820300442568351007503fe08d81cc819f046c0ea403b8022114401d809d0ba6033c069c1030bc9033e0088451013a174c0d6803d06ce033c40a403b802203fc1b18367095a00ec1bc83450522008c0b183808077004407f836306ce12b41aa803b0046084c0d980d30b561c3429c868909f6) (ReplayFast.packedGroup 6 0x8fa026c36706c60cbc011811d009d012600b8530808302b4162403d829e04d2006c00d0015004e00b862c801b005c01e85310c06004c34485450a5614bc006862d00961c142ab87810d0a1cbc19d86af00fa0b741ba8095015900f6256800c80270034254862b095a180c3e380130c1e095c23385f48027003425484ad01fa005c29886030c560b6c1e780db0a72151407f400d802e18b402581b91012183c01780130bea095c01e831d0e220bd42e983d70b7e00340cb81db005a120201ec62b0c0603f43e383570a561a24297868505ba1514397873f00fa016a017c8370021004e18f83d508d500460088347005e12a41a586970c9e07dc09b803d032a04ec09988b5002e004c31680c701d218842f2860f0722024201ec245047a026c3f2402f80220d2c1a3864f0016005c009802f037222d40fb84a90d2a1a5c2008137009209140288757007900460088041094e0c743c540418022002c020802f0099010600b8011005e004c45a81f70952100435c803c804318842988020805f119c00540118016005c00988b503ee12a4350840108fe1ae402b801107aa00bc01ec62300c6017a017c40d01ca0d8c3bb802e8023002c0088017002622d40fb84a908fe1a5c16482010d421ae402b808b0246031c07480410202008c133812f00c600f2020c01f00820fba008c1f700160b0c00883cf084204f4254847e809306ec02440a182b203d2048c209012102661a98130812305bc38d408f8862082c245408b81e61ddc1e44083838618b2026c3d7009902060d4885a80ff12d4123830c80fb12240a4848c80f3067c075818e80b702b41ba405582de17a2026c0f10f2d01261eb8462807b17ac2ee85c7062e1682008c03d055d002602a800900b60132004c009063e0174008802d01aa01240da874f030e08d4085405b809206d401b80b90e9d0046004831b063e18a422985790d1203f41854009809200240da80d3016a01f403f8009036a012402d802d00f21b4c008805d0102059c00c82fd054a093c041408180fe012400486d3036a004402e80c1021101fe03c800907b209d415182fd0032037c0b3810a80fb0354077802280f306d401b80b90af9012602a804907c2017600b807c809b03540ff88688093015402681b50012012400f837f103901561ec81b50012041a026c017007e0c7c18d862908a615dc2ab8531062500a601480750c91011e1cc856a804b044c2e940218722059200bc01700420d94250800b0102011c03f8022802f005c0108365004a207c00b802500420d94055808a802f18a4310804d004a023c02e80810c3200841b280170122065402a809900420d9403c8490813311b419b837f04c502461ca8457021a15e203cc2e505d6007c010836510fa01e41c4405d80420174045c36900450136012808b009a0f0c047c02500420d9406b404d80420d94026408b80420d94047808b034d023e0478021068e0d94040808b0e0e1fac19a82c10e75023e0108365092a0d1c0508891058207e2045c02106ca02fa02ec02500420d9410c849480ab188c3d286ca808f11042484025894a0086012807f00aa00940058021008e1ab401140558946009602380250116015430280a50e9210d42488207011e007c156876307f60ffc20083ef018a0f241e682750642038431784250ff60cec115822f0092003423882a700ba141a047c0250116011c02a80a50042039a02ac047004a022c054805508761244047822d0456026400b82ad0122029c17983ff0802030c062810506fe1dec22b83b10af2093c344869d0f8e028a053c025011602a402a8047013210ec0478491045608b404882ad08a615e434e8619014e0cec40d84708123011c00b843b011e081c156861d0bd205bc04885c307fe030c06281048133011c012808b01520154156843b003e1d243b18081040e0fec1ff840107de08ac112822f018603141fc8019079220bc3e280990642003402482a708ae017431185770a0a195c06c859e80ab009404580a901da18ac02380210c06039c00b805481db03b404583f681db0094010804701cf1d4c3a440a981c20092045c2170542009631480a9008e03b400b808b00490306060810a804b17941e1861901ce03f43018621072a05bc08a8025104213fc2008103050903b6045862b0c060cec10b81150c82019c13180dd024d02a6088808b01da046407e86030c4217940b7811b004a067c0d085bf015216aa012c16f08ae18d42bc857707321a74282855708ea11c419f827b03be1014012411b8c4213ac3078391031102a61e980a88233180c19d887a81db044402380210e6e10fc08c81eb01da008a08cc603022b188408a81178336174a08ac33b08ae1b942bc869d0ba611c40b587b90066101420386350cfa1342089c39101090446045862a804b13442668001004a010c1394103849e038c1da40ed80d2087c0e7408b808e022c45580bf014a039e38b810d0d9502fe24f80d68117011c24f804d892a1ab4415402589b212c402187de8043011c026800b106605640058441003a00841e483d50049013631480470116013202ac0db0d95013602a804d082d029e2ee83f30bf9022e21e80e6809b013402a82ff0c42114c2bc869d0c321a240de862b01fa1e9423a830b08e21d6c0ba84051079015602380a6809b1fbc02680a508a6))) (q (q (ReplayFast.packedGroup 6 0x5606681e6801f005c3168051001e00bc00f8345002a0072017c00b0bca003c01785090de500be22a85770a0a186403c85be803f09e42f2401d8556007420980b0803b007c1b1806a801f0074007802f007200ca00ec60f003a187c2f58039871e229a00ec01d0bc201140b7820908ae18d42bb83910099007622a85770d0a15fc2ae81450af2153c1c7869d00561a2400e402182e6002e0028017004a00e42e9862d02d6115401085790aee0214022869d09f61a1428280a30e4a002a00ec15f0039010e1b0820d09190106266803b885a1d7426c400f801e1872019c00f0c2500be00785e88057102c2398129074100a61048191008d0096007862a804307941a180330f7d007622b85770aae1a14046800a80331c5c00c400f800a005c316802500aa003c02784530aee1a1401581ab03e61064020400f80aa012c012804f0072180c2e984570af215dc2c084fb0d0a141429b8755003a00a401d8337005e09f402487b306e60dd4010800f015900be0128055009e180c2e9803908ae15e42bb86850eaa13ec2c085370a0a0074014803b066e193c3d984d9024a17d402485d302d607641ba84cd006601cc017403b8c061d54025887300760e4c3d9806d015a01241ba403b8ba605ac301803908da06f40f88873072602e40338087005a00bc021817c804b013c02b80550c1e00ec3108391004a00041ae85f501921b32012c60f00760094310405788a615dc342802a80a7014c22b40438252010a02ac04f08a6014e2bb8557044100ee02981f100760a0a029c34d0696105445d405180921e542f2404f853e0a4c01c860f0ba605ac3f3834f0c4101363428505008f1c94421404586c20114049402383d61d8c08f81550045010e19e833903d212e428a4041869621ca01ec3a50252034201dc067040500e608b8004804701a401140378072201a00ec19b003900be0bd80058c5200bc002862a804f09b426c84c9049900760b58724800f12dc0034013871e022c028400d80ea079a005c4570aee0b7426c805709990016013800d035a12b4009860f004e003400b862d0016001401b400b895a002c350803b030a06b400e817f007a02ec01c88c4803b07ec28481fd05220aac026806b003a224404a40378076179401381ad006e005c316856f0082154404e80c902fe075c36f8472808300ec2f280170c5a166431f4027801a12b401386a10015009e00b862d0ba6009c04d403780b60032018c0f50142056c20f400d802e003401840358bca0d6c316400d8b3214ec0068220806318b401d802b86b61792014c6c70bc9008616b84d9057d006e21b83fe8033026430540118ade11c2001c0dd06b9000600b8003005206ac13e862d0032115c2bc85770d12004400d81e10042011c34285050e4a1cfc2ab863505ba0e5425d84dd0a3a00ac00040218aae1a1416e80310042181a018c3570d5e062c189402182e21cfc02581730686226c107818b09b218ec18a84e5006a01fa00dc4570af21a7400d816f0042075c0f584750bd1004622b85790d3a09f400881d70a1207ac155803108ea015400d403188ae15e4287833701f605bc104879503820d5403083348023008402f845108ae15dc16e86850e7e15e4344855704fa0c3412782b9006205bc07d8091008200dc0088205075901060a0820f0046122c156803f884e19aa01bc17109ba18ec15d807f04a601ea018c4570aee0b74342873f0af2155c28287250c6a1eec26c84bb0c76146c28e825b0f7a0e3c015c0430195008622b85790d12027a00dc4570aee141434285790d3a1a240c887250036181c16e805708ea11c40af88628037115c2bb86850a0a1c940c885810a6e1ecc26c851b0af21a2431a87e306120d5c12482b50042096a00cc029000611542c085370aee1a14316804b04fa006444d820f0422180c29882dd06720cf40204019805206ac372802d0da1000e18d80bd000600c401484550aee1a1400d80190e7e18b200dc0bd00060c6c00d802900621424015802306020e1419b84550af21a240d5865b030e0164061885f03a500ae28480890122006622a85770af2179428286850a1e06ac0b7862d033a1c9410480190c7d006e0018029017a0c6c018862d03561424027814108aa15dc28286850af2143c2f2816f033a082431f8191003300fc16f805909a6006c01b84ed09ee1a4400c8125021e06fc0e2806f0055000e0d5836306ce008c18d80bd0ffa000c1aa8029001218b422a85770d0a158c246805303d61792029c20708aa15fc260804f047616d40b08093031a03e2027c213039a052c11d4029833e00a2018c303068a0e12014c0090b7d00862ab831300861a1416e848d00fa062c33940139012002a008c3d100b9001600285d30c4200ec027819902d600c423685e5019e152c052820909fa01c2002c00507ce183c002803b090a17940298020800b004404d8621009e029c2fa801307ae16fc00283cf0c1e18ac275839104ae12cc2b8845b0aaa196426185210b1e09541288473050e00a2053c3d5002710a400940a583ba04e2051c1e3025605e204dc03b0bc9025605b823f048607ec0b44091842a01a603481ce811b0d84405408b8d6e10bc3e54063811a02ba02fc02d0301016e00584ad0f19015e22b85790d3a0d04158869880a30a34144404f801a16aa01ec245007a) (ReplayFast.packedGroup 4 0x560fa800a802700840f3400f8d06002a004c6410015000e0f5800a8003002c0008003000d0006012860f0016003400084530af217d401086890a9e095412b869d000e06f40048343001e15bc44e809d002a00f2007c00b00421a242a78255000e06f42df8285001e18640118401097a00543db400f84ae153c075838f0cfe1a043e7826b0fb900261428008801b001c00581eb0101002631c857b025a001c0de840904ae0032003c017000e0a140074007801e0e9c005801300520dc407b804b0012007c01285e508a615e4344857f0a3e1a742fa860f04ae095414382bd000d004e00783a70096003c0148013005e0dc407b862d0c32114c2bf85770d0a155c2f2851f011e17d4041842f011a009a017c00b01c60654000873c8027179401284530afe15742bc869d0d1215dc0af862d0d0a1a7402186190026183a014c02f08a5004e1438012801f009400b800e803f002c1e980b2801f11542bb85050d0a15e434e800f08e611c403b80290bca077c31686210106007c46b83410856025c020400f801e11542bb85050d0a0edc31685e511ae18fc0b7873f114e0d7c0a383eb0865003601084550af21a2431c800d061d00a622a857707d2003c1db85e50c5a14143428028805f15dc3428034805305bc014401f833a18b200ec0370015)) (q (ReplayFast.packedGroup 3 0xc004801106e2000422a858109ce15dc34285790d3a1a2400686210b561cfc16e815f007613bc03187db005a002a008c00100a5002600884550aee1a140068001000e004c3168193040e000c00480670039004e0068007002a003c01840118036001a006c02508a615e4006869d0022227403b8007037a0d0400980190c1d0036003800d0037000c09082030e8e0ccc00d81548033114c2bc869d113a04a42a787ff0c41003600b801f001a00042ce84590afe157400c84590af2153c34e87170ade001c0de857b097a00ac03280770025007e3168453000e000c2bb86850e8e080c1038333007e122a005c8070015) (ReplayFast.packedGroup 0 0x1400b8025000600340038001001e1672001c62d000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h56 h58 h59 h61 h64 h91 h105 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u96 := (R (R (R Z4098 u32 32) u56 56) u120 120)
  have u109 := (R (R (R Z4136 u45 45) u56 56) u120 120)
  have u106 := (R u121 (R u109 (R u105 Z2096 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2102 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2107 105) 109) 121)
  have u73 := (R u121 (R u109 (R u105 Z2109 105) 109) 121)
  have u42 := (R (R (R Z4119 u56 56) u106 106) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R u96 Z1522 96),Z2753,Z4142⟩,⟨(R u70 Z670 70),(R (R Z1820 u44 44) u52 52),(R Z3208 u125 125),(R u70 Z670 70)⟩,⟨Z996,Z2042,Z3569,Z996⟩,⟨(R (R Z1318 u89 89) u122 122),Z2480,Z3863,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1586 u91 91),(R Z2802 u120 120),(R (R Z4158 u56 56) u120 120)⟩,⟨(R u71 Z726 71),Z1849,Z3296,(R u71 Z726 71)⟩,⟨(R u81 Z1048 81),(R (R Z2270 u106 106) u107 107),Z3658,(R u81 Z1048 81)⟩,⟨(R u27 Z1385 27),(R (R Z2563 u52 52) u58 58),Z4018,(R u27 Z1385 27)⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R u96 Z1637 96),Z2850,(R u43 (R u27 Z484 27) 43)⟩,⟨(R u81 (R u65 Z821 65) 81),(R u70 Z1940 70),Z3335,(R u81 (R u65 Z821 65) 81)⟩,⟨Z1110,(R u42 Z2346 42),Z3756,Z1110⟩,⟨(R Z1451 u61 61),Z2627,Z4045,(R Z1451 u61 61)⟩⟩,⟨⟨Z580,(R (R (R Z1743 u66 66) u97 97) u106 106),(R (R Z3099 u122 122) u123 123),Z580⟩,⟨Z884,(R u71 Z1991 71),Z3388,Z884⟩,⟨Z1163,(R u43 Z2401 43),Z3816,Z1163⟩,⟨Z1491,Z2693,Z4084,Z1491⟩⟩⟩,⟨⟨⟨Z187,(R u27 Z1547 27),Z2770,Z4146⟩,⟨Z686,Z1828,(R (R (R Z3232 u59 59) u61 61) u64 64),Z686⟩,⟨Z1002,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3575,Z1002⟩,⟨(R u27 Z1325 27),Z2485,Z3874,(R u27 Z1325 27)⟩⟩,⟨⟨(R u1 Z376 1),(R u96 Z1619 96),Z2817,(R (R Z4162 u56 56) u120 120)⟩,⟨Z735,(R u109 Z1880 109),(R u96 Z3303 96),Z735⟩,⟨(R u6 Z1074 6),(R u109 (R u105 Z2307 105) 109),Z3696,(R u6 Z1074 6)⟩,⟨(R u96 Z1412 96),Z2580,Z4027,(R u96 Z1412 96)⟩⟩,⟨⟨(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107),(R u1 Z1650 1),(R Z2856 u120 120),(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107)⟩,⟨Z845,(R u70 Z1947 70),Z3351,Z845⟩,⟨(R u7 Z1130 7),(R u109 Z2359 109),Z3762,(R u7 Z1130 7)⟩,⟨Z1462,(R (R Z2642 u113 113) u123 123),Z4051,Z1462⟩⟩,⟨⟨(R u109 Z622 109),(R u43 Z1748 43),(R Z3103 u123 123),(R u109 Z622 109)⟩,⟨Z898,(R u71 Z1999 71),Z3439,Z898⟩,⟨(R (R Z1212 u72 72) u120 120),Z2418,Z3833,(R (R Z1212 u72 72) u120 120)⟩,⟨(R Z1505 u32 32),Z2700,Z4088,(R Z1505 u32 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u27 Z1553 27),Z2785,Z4150⟩,⟨(R u7 Z697 7),Z1836,(R (R Z3258 u123 123) u125 125),(R u7 Z697 7)⟩,⟨Z1032,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3593,Z1032⟩,⟨(R (R u27 Z1345 27) u59 59),(R u57 Z2493 57),Z3878,(R (R u27 Z1345 27) u59 59)⟩⟩,⟨⟨(R u42 Z437 42),(R u96 Z1625 96),Z2824,Z4166⟩,⟨(R u96 Z768 96),Z1905,Z3317,(R u96 Z768 96)⟩,⟨(R u70 Z1091 70),(R u109 (R u105 Z2315 105) 109),Z3712,(R u70 Z1091 70)⟩,⟨Z1416,(R (R Z2591 u113 113) u122 122),Z4031,Z1416⟩⟩,⟨⟨Z566,Z1696,Z3052,Z566⟩,⟨(R (R Z866 u2 2) u17 17),Z1952,Z3375,(R (R Z866 u2 2) u17 17)⟩,⟨(R u71 Z1146 71),Z2371,Z3778,(R u71 Z1146 71)⟩,⟨(R Z1478 u125 125),Z2676,Z4058,(R Z1478 u125 125)⟩⟩,⟨⟨(R u6 Z642 6),(R u43 Z1763 43),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z642 6)⟩,⟨(R u81 Z928 81),(R u71 Z2004 71),Z3472,(R u81 Z928 81)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2435,Z3840,(R u57 (R u27 Z1232 27) 57)⟩,⟨(R u96 Z1511 96),(R Z2722 u61 61),Z4107,(R u96 Z1511 96)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z1569 96),Z2796,(R (R Z4154 u56 56) u120 120)⟩,⟨(R u71 Z714 71),Z1842,(R (R Z3263 u123 123) u125 125),(R u71 Z714 71)⟩,⟨Z1039,Z2266,Z3620,Z1039⟩,⟨(R u27 Z1378 27),(R u57 Z2505 57),Z3883,(R u27 Z1378 27)⟩⟩,⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),(R u96 Z1629 96),Z2845,(R (R (R Z469 u66 66) u73 73) u106 106)⟩,⟨(R u96 Z777 96),(R u6 Z1923 6),Z3321,(R u96 Z777 96)⟩,⟨(R u70 Z1100 70),(R u42 Z2340 42),Z3718,(R u70 Z1100 70)⟩,⟨(R u96 Z1420 96),(R (R Z2615 u52 52) u59 59),Z4041,(R u96 Z1420 96)⟩⟩,⟨⟨Z576,(R u42 Z1710 42),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z576⟩,⟨(R u81 Z876 81),(R u7 Z1968 7),Z3382,(R u81 Z876 81)⟩,⟨(R u71 Z1153 71),(R u43 Z2389 43),Z3786,(R u71 Z1153 71)⟩,⟨Z1486,Z2683,Z4062,Z1486⟩⟩,⟨⟨(R u70 Z661 70),(R (R (R Z1796 u67 67) u97 97) u107 107),Z3204,(R u70 Z661 70)⟩,⟨(R Z976 u52 52),(R (R Z2034 u8 8) u56 56),Z3563,(R Z976 u52 52)⟩,⟨(R Z1291 u58 58),Z2465,Z3859,(R Z1291 u58 58)⟩,⟨Z1517,(R (R Z2747 u113 113) u125 125),Z4111,Z1517⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u96 Z1523 96),Z2758,(R (R Z4143 u56 56) u120 120)⟩,⟨(R u70 Z674 70),(R (R Z1823 u44 44) u52 52),(R (R Z3209 u122 122) u125 125),(R u70 Z674 70)⟩,⟨Z998,Z2048,Z3570,Z998⟩,⟨(R (R Z1319 u89 89) u122 122),Z2482,Z3866,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u96 Z1614 96),(R Z2803 u120 120),Z4159⟩,⟨(R u71 Z729 71),Z1850,(R u96 Z3297 96),(R u71 Z729 71)⟩,⟨(R Z1054 u69 69),(R (R Z2271 u106 106) u107 107),Z3661,(R Z1054 u69 69)⟩,⟨Z1389,(R (R Z2565 u52 52) u58 58),Z4024,Z1389⟩⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R u96 Z1638 96),(R Z2853 u120 120),(R u43 (R u27 Z490 27) 43)⟩,⟨(R u81 (R u65 Z824 65) 81),(R u70 Z1941 70),Z3337,(R u81 (R u65 Z824 65) 81)⟩,⟨(R u7 Z1126 7),(R u42 Z2348 42),Z3758,(R u7 Z1126 7)⟩,⟨(R Z1453 u61 61),Z2630,Z4046,(R Z1453 u61 61)⟩⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R (R (R Z1744 u66 66) u97 97) u106 106),(R (R Z3100 u122 122) u123 123),(R (R Z602 u5 5) u45 45)⟩,⟨Z886,(R u71 Z1993 71),Z3390,Z886⟩,⟨(R u96 Z1191 96),(R u109 Z2410 109),Z3823,(R u96 Z1191 96)⟩,⟨Z1499,(R Z2695 u120 120),Z4085,Z1499⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1549,Z2771,Z4147⟩,⟨(R u7 Z691 7),Z1829,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z691 7)⟩,⟨Z1003,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3578,Z1003⟩,⟨(R u27 Z1334 27),Z2486,Z3875,(R u27 Z1334 27)⟩⟩,⟨⟨(R u1 Z379 1),(R u96 Z1620 96),Z2820,(R (R Z4163 u56 56) u120 120)⟩,⟨Z739,(R u109 Z1886 109),(R u96 Z3306 96),Z739⟩,⟨(R u6 Z1076 6),(R u109 (R u105 Z2309 105) 109),Z3707,(R u6 Z1076 6)⟩,⟨(R u96 Z1413 96),Z2583,(R (R Z4028 u56 56) u120 120),(R u96 Z1413 96)⟩⟩,⟨⟨Z527,(R u1 Z1656 1),(R Z2857 u120 120),Z527⟩,⟨Z856,(R u70 Z1949 70),Z3352,Z856⟩,⟨(R u71 Z1139 71),(R u109 Z2363 109),Z3763,(R u71 Z1139 71)⟩,⟨Z1468,(R (R Z2644 u113 113) u123 123),Z4055,Z1468⟩⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z1749,(R Z3104 u122 122),(R (R Z627 u69 69) u73 73)⟩,⟨(R u27 Z907 27),(R u71 Z2000 71),Z3443,(R u27 Z907 27)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u109 Z2422 109),Z3835,(R u57 (R u27 Z1220 27) 57)⟩,⟨(R u96 Z1508 96),Z2701,Z4089,(R u96 Z1508 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1562 96),Z2786,Z4151⟩,⟨(R u7 Z701 7),Z1837,(R (R Z3259 u123 123) u125 125),(R u7 Z701 7)⟩,⟨Z1034,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3595,Z1034⟩,⟨(R (R u27 Z1346 27) u59 59),(R u57 Z2496 57),Z3880,(R (R u27 Z1346 27) u59 59)⟩⟩,⟨⟨(R u42 Z440 42),(R u96 Z1626 96),(R Z2829 u56 56),Z4167⟩,⟨Z769,(R u6 Z1918 6),Z3318,Z769⟩,⟨(R u70 Z1093 70),(R u109 (R u105 Z2320 105) 109),Z3713,(R u70 Z1093 70)⟩,⟨Z1417,(R (R Z2592 u113 113) u122 122),Z4032,Z1417⟩⟩,⟨⟨Z571,(R u42 Z1701 42),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z571⟩,⟨(R u81 Z872 81),Z1958,Z3376,(R u81 Z872 81)⟩,⟨(R u71 Z1148 71),(R Z2381 u106 106),Z3780,(R u71 Z1148 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2677,(R (R Z4059 u56 56) u120 120),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u6 Z647 6),(R Z1769 u3 3),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z647 6)⟩,⟨(R u81 Z937 81),Z2005,Z3491,(R u81 Z937 81)⟩,⟨Z1269,(R (R Z2456 u44 44) u64 64),Z3841,Z1269⟩,⟨Z1512,(R Z2724 u61 61),Z4108,Z1512⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1570 96),Z2797,Z4155⟩,⟨(R u71 Z720 71),Z1846,Z3291,(R u71 Z720 71)⟩,⟨(R u81 Z1041 81),Z2267,Z3632,(R u81 Z1041 81)⟩,⟨(R u27 Z1379 27),Z2541,Z3885,(R u27 Z1379 27)⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u106 106),(R u96 Z1634 96),Z2846,(R (R (R Z471 u66 66) u73 73) u106 106)⟩,⟨(R u96 Z781 96),(R u6 Z1924 6),Z3328,(R u96 Z781 96)⟩,⟨(R u70 Z1102 70),(R u42 Z2341 42),Z3719,(R u70 Z1102 70)⟩,⟨Z1421,(R (R Z2616 u52 52) u59 59),Z4042,Z1421⟩⟩,⟨⟨Z577,(R Z1716 u2 2),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z577⟩,⟨(R u81 Z878 81),(R u7 Z1976 7),Z3384,(R u81 Z878 81)⟩,⟨(R u71 Z1155 71),Z2390,Z3787,(R u71 Z1155 71)⟩,⟨Z1487,Z2687,Z4078,Z1487⟩⟩,⟨⟨(R u70 Z664 70),(R (R (R Z1798 u67 67) u97 97) u107 107),(R (R Z3205 u122 122) u125 125),(R u70 Z664 70)⟩,⟨Z986,(R (R Z2035 u8 8) u56 56),Z3564,Z986⟩,⟨(R Z1292 u58 58),Z2468,Z3860,(R Z1292 u58 58)⟩,⟨(R u96 Z1518 96),(R (R Z2748 u113 113) u125 125),Z4112,(R u96 Z1518 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1532,Z2761,Z4144⟩,⟨(R u70 Z676 70),(R (R Z1824 u44 44) u52 52),Z3211,(R u70 Z676 70)⟩,⟨Z999,(R (R Z2060 u72 72) u120 120),Z3572,Z999⟩,⟨(R (R Z1320 u89 89) u122 122),Z2483,Z3868,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z370 1),(R u96 Z1617 96),(R Z2805 u120 120),Z4160⟩,⟨(R u71 Z730 71),Z1851,(R u96 Z3300 96),(R u71 Z730 71)⟩,⟨Z1057,(R (R Z2273 u106 106) u107 107),Z3689,Z1057⟩,⟨Z1390,(R (R Z2567 u52 52) u58 58),Z4025,Z1390⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R u96 Z1639 96),(R Z2854 u120 120),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u81 (R u65 Z830 65) 81),(R u70 Z1944 70),Z3339,(R u81 (R u65 Z830 65) 81)⟩,⟨(R u7 Z1127 7),(R u109 Z2357 109),Z3759,(R u7 Z1127 7)⟩,⟨(R Z1454 u61 61),Z2639,Z4047,(R Z1454 u61 61)⟩⟩,⟨⟨(R u109 Z610 109),(R (R Z1745 u66 66) u106 106),(R (R Z3101 u122 122) u123 123),(R u109 Z610 109)⟩,⟨Z889,(R u71 Z1994 71),Z3412,Z889⟩,⟨(R u96 Z1194 96),(R u109 Z2411 109),Z3824,(R u96 Z1194 96)⟩,⟨Z1500,(R Z2696 u120 120),(R (R Z4086 u56 56) u120 120),Z1500⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1550,(R Z2776 u56 56),Z4148⟩,⟨(R u7 Z694 7),Z1832,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z694 7)⟩,⟨Z1004,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3589,Z1004⟩,⟨(R u27 Z1339 27),Z2487,Z3876,(R u27 Z1339 27)⟩⟩,⟨⟨Z421,(R u96 Z1622 96),Z2821,(R (R Z4164 u56 56) u120 120)⟩,⟨(R (R Z760 u8 8) u32 32),(R u109 Z1892 109),(R u96 Z3309 96),(R (R Z760 u8 8) u32 32)⟩,⟨(R u6 Z1077 6),(R u109 Z2311 109),Z3708,(R u6 Z1077 6)⟩,⟨(R u96 Z1414 96),(R (R Z2588 u113 113) u122 122),Z4029,(R u96 Z1414 96)⟩⟩,⟨⟨Z528,(R u1 Z1659 1),(R u57 Z2927 57),Z528⟩,⟨Z858,(R u70 Z1950 70),Z3372,Z858⟩,⟨(R u71 Z1142 71),(R u109 Z2365 109),Z3775,(R u71 Z1142 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z4056,(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z633,(R u43 Z1754 43),Z3158,Z633⟩,⟨(R u27 Z916 27),(R u71 Z2002 71),Z3446,(R u27 Z916 27)⟩,⟨(R u57 Z1223 57),(R u109 Z2424 109),Z3837,(R u57 Z1223 57)⟩,⟨(R u96 Z1509 96),Z2704,Z4105,(R u96 Z1509 96)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1563 96),Z2787,Z4152⟩,⟨(R u7 Z703 7),Z1839,(R (R Z3260 u123 123) u125 125),(R u7 Z703 7)⟩,⟨(R u81 Z1035 81),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3602,(R u81 Z1035 81)⟩,⟨Z1375,(R u57 Z2499 57),Z3881,Z1375⟩⟩,⟨⟨(R Z442 u2 2),(R u96 Z1627 96),Z2843,(R Z442 u2 2)⟩,⟨(R u96 Z771 96),(R u6 Z1920 6),Z3319,(R u96 Z771 96)⟩,⟨(R u70 Z1095 70),(R (R u109 Z2326 109) u125 125),Z3715,(R u70 Z1095 70)⟩,⟨(R u96 Z1418 96),(R Z2593 u122 122),Z4034,(R u96 Z1418 96)⟩⟩,⟨⟨Z574,(R u42 Z1704 42),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z574⟩,⟨(R u81 Z873 81),(R u7 Z1965 7),Z3378,(R u81 Z873 81)⟩,⟨(R u71 Z1150 71),Z2382,Z3782,(R u71 Z1150 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2681,Z4060,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u6 Z650 6),Z1778,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z650 6)⟩,⟨(R (R Z949 u67 67) u91 91),Z2011,Z3512,(R (R Z949 u67 67) u91 91)⟩,⟨Z1275,(R (R Z2458 u44 44) u64 64),Z3854,Z1275⟩,⟨Z1513,Z2729,(R (R Z4109 u56 56) u120 120),Z1513⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1575,(R Z2800 u120 120),Z4156⟩,⟨(R u71 Z721 71),Z1847,Z3293,(R u71 Z721 71)⟩,⟨(R u81 Z1043 81),Z2268,Z3651,(R u81 Z1043 81)⟩,⟨(R u27 Z1383 27),Z2551,Z4015,(R u27 Z1383 27)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),(R u96 Z1635 96),Z2847,(R (R (R Z472 u66 66) u73 73) u106 106)⟩,⟨(R u96 Z784 96),(R u6 Z1925 6),Z3331,(R u96 Z784 96)⟩,⟨(R u70 Z1103 70),(R u42 Z2342 42),Z3721,(R u70 Z1103 70)⟩,⟨Z1428,(R (R Z2618 u52 52) u59 59),Z4043,Z1428⟩⟩,⟨⟨Z578,Z1731,Z3095,Z578⟩,⟨(R u81 Z880 81),(R u7 Z1977 7),Z3385,(R u81 Z880 81)⟩,⟨(R u71 Z1156 71),Z2392,Z3789,(R u71 Z1156 71)⟩,⟨Z1488,Z2688,Z4082,Z1488⟩⟩,⟨⟨(R u70 Z667 70),Z1799,(R (R Z3206 u122 122) u125 125),(R u70 Z667 70)⟩,⟨Z987,Z2038,Z3566,Z987⟩,⟨(R Z1293 u58 58),Z2470,Z3861,(R Z1293 u58 58)⟩,⟨(R u96 Z1519 96),(R (R Z2751 u113 113) u125 125),Z4140,(R u96 Z1519 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1534,Z2762,Z4145⟩,⟨Z682,(R (R Z1825 u44 44) u52 52),Z3231,Z682⟩,⟨Z1001,(R (R Z2062 u72 72) u120 120),Z3574,Z1001⟩,⟨(R Z1321 u122 122),Z2484,Z3873,(R Z1321 u122 122)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1618 96),Z2806,Z4161⟩,⟨(R u71 Z732 71),(R (R Z1874 u5 5) u45 45),Z3302,(R u71 Z732 71)⟩,⟨(R u6 Z1067 6),(R u109 Z2306 109),Z3690,(R u6 Z1067 6)⟩,⟨Z1391,Z2579,Z4026,Z1391⟩⟩,⟨⟨(R (R (R (R Z524 u67 67) u73 73) u91 91) u107 107),(R u1 Z1644 1),(R Z2855 u120 120),(R (R (R (R Z524 u67 67) u73 73) u91 91) u107 107)⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),(R u70 Z1946 70),Z3341,(R (R (R u81 Z840 81) u89 89) u113 113)⟩,⟨(R u7 Z1129 7),(R u109 Z2358 109),Z3760,(R u7 Z1129 7)⟩,⟨Z1457,(R (R Z2641 u113 113) u123 123),Z4049,Z1457⟩⟩,⟨⟨(R u109 Z616 109),Z1746,(R (R Z3102 u122 122) u123 123),(R u109 Z616 109)⟩,⟨(R Z897 u66 66),(R u71 Z1997 71),Z3437,(R Z897 u66 66)⟩,⟨(R u96 Z1200 96),(R u109 Z2412 109),Z3830,(R u96 Z1200 96)⟩,⟨(R Z1502 u32 32),(R Z2698 u120 120),Z4087,(R Z1502 u32 32)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u27 Z1552 27),Z2784,(R (R Z4149 u56 56) u120 120)⟩,⟨(R u7 Z695 7),Z1833,(R (R Z3236 u59 59) u64 64),(R u7 Z695 7)⟩,⟨(R (R Z1027 u5 5) u17 17),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3591,(R (R Z1027 u5 5) u17 17)⟩,⟨(R (R u27 Z1344 27) u59 59),(R u57 Z2490 57),Z3877,(R (R u27 Z1344 27) u59 59)⟩⟩,⟨⟨(R u42 Z431 42),(R u96 Z1623 96),Z2823,Z4165⟩,⟨(R (R Z763 u8 8) u32 32),(R (R Z1901 u69 69) u97 97),(R Z3311 u120 120),(R (R Z763 u8 8) u32 32)⟩,⟨(R u70 Z1086 70),(R u109 (R u105 Z2313 105) 109),Z3710,(R u70 Z1086 70)⟩,⟨Z1415,(R (R Z2589 u113 113) u122 122),Z4030,Z1415⟩⟩,⟨⟨(R Z550 u44 44),Z1693,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R Z550 u44 44)⟩,⟨Z860,(R u70 Z1951 70),Z3373,Z860⟩,⟨(R u71 Z1144 71),Z2369,Z3776,(R u71 Z1144 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2675,Z4057,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u6 Z641 6),(R u43 Z1760 43),Z3178,(R u6 Z641 6)⟩,⟨(R u81 Z925 81),(R u71 Z2003 71),Z3469,(R u81 Z925 81)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z2433 u107 107),Z3839,(R u57 (R u27 Z1229 27) 57)⟩,⟨(R u96 Z1510 96),Z2713,Z4106,(R u96 Z1510 96)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z1564 96),Z2788,Z4153⟩,⟨(R u7 Z704 7),Z1841,(R Z3261 u125 125),(R u7 Z704 7)⟩,⟨(R u81 Z1037 81),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3613,(R u81 Z1037 81)⟩,⟨(R u27 Z1377 27),(R u57 Z2502 57),Z3882,(R u27 Z1377 27)⟩⟩,⟨⟨Z459,(R u96 Z1628 96),Z2844,Z459⟩,⟨(R u96 Z775 96),(R u6 Z1921 6),Z3320,(R u96 Z775 96)⟩,⟨(R u70 Z1099 70),Z2329,Z3716,(R u70 Z1099 70)⟩,⟨(R u96 Z1419 96),Z2594,Z4040,(R u96 Z1419 96)⟩⟩,⟨⟨Z575,(R u42 Z1707 42),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z575⟩,⟨(R u81 Z875 81),(R u7 Z1967 7),Z3380,(R u81 Z875 81)⟩,⟨(R u71 Z1152 71),(R u43 Z2388 43),Z3784,(R u71 Z1152 71)⟩,⟨Z1481,Z2682,Z4061,Z1481⟩⟩,⟨⟨(R u6 Z653 6),(R (R (R Z1794 u67 67) u97 97) u107 107),Z3198,(R u6 Z653 6)⟩,⟨Z951,Z2022,Z3524,Z951⟩,⟨Z1277,(R (R Z2460 u44 44) u64 64),Z3858,Z1277⟩,⟨Z1516,Z2742,Z4110,Z1516⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1576,(R Z2801 u120 120),Z4157⟩,⟨(R u71 Z723 71),Z1848,(R u96 Z3294 96),(R u71 Z723 71)⟩,⟨Z1045,Z2269,Z3656,Z1045⟩,⟨(R u27 Z1384 27),(R (R Z2562 u52 52) u58 58),Z4016,(R u27 Z1384 27)⟩⟩,⟨⟨Z474,(R u96 Z1636 96),Z2849,Z474⟩,⟨(R Z787 u72 72),(R u70 Z1938 70),Z3333,(R Z787 u72 72)⟩,⟨Z1105,Z2345,Z3722,Z1105⟩,⟨(R Z1450 u61 61),(R (R Z2619 u52 52) u59 59),(R (R Z4044 u56 56) u120 120),(R Z1450 u61 61)⟩⟩,⟨⟨Z579,(R (R (R Z1741 u66 66) u97 97) u106 106),Z3098,Z579⟩,⟨Z882,(R u7 Z1978 7),Z3386,Z882⟩,⟨Z1158,(R u43 Z2399 43),Z3803,Z1158⟩,⟨Z1490,Z2689,Z4083,Z1490⟩⟩,⟨⟨(R u70 Z668 70),Z1800,(R (R Z3207 u122 122) u125 125),(R u70 Z668 70)⟩,⟨Z990,Z2039,Z3568,Z990⟩,⟨(R (R Z1317 u89 89) u122 122),Z2474,Z3862,(R (R Z1317 u89 89) u122 122)⟩,⟨(R u96 Z1520 96),(R (R Z2752 u113 113) u125 125),Z4141,(R u96 Z1520 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
