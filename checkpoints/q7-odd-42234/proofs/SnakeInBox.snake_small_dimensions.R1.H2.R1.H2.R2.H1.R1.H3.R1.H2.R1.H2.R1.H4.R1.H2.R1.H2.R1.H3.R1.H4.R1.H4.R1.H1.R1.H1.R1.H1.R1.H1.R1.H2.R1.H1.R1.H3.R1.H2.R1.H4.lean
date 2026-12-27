import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2458691 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900137643) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 3162443) (lf 3422855203) (lf 3422855203)) (lf 11584834534455804051482) (lf 119311307530389)) (node (node (lf 385031) (lf 140753462198504) (lf 385031) (lf 385031)) (node (lf 26940786663433) (lf 3473779) (lf 26940786663433) (lf 26940786663433)) (lf 532543) (lf 52232909905995)) (node (node (lf 1677910035) (lf 7382745150) (lf 1677910035) (lf 1677910035)) (node (lf 8707709976289488486564) (lf 12482723847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 14967087321)) (node (node (lf 1286173) (lf 3522847) (lf 1286173) (lf 1286173)) (node (lf 103915996995733) (lf 125355600674856) (lf 103915996995733) (lf 103915996995733)) (lf 6241755211) (lf 61029808365639))) (node (node (node (lf 873787397950718084) (lf 68726792429645) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 3490135) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9224218816401005428890) (lf 52232641372183)) (node (node (lf 139273) (lf 2056371) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 3441021) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 9224371956933029609626)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 16643981319) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 10805813397) (lf 3522857) (lf 10805813397) (lf 10805813397)) (node (lf 3422871575) (lf 116560715481146) (lf 3422871575) (lf 3422871575)) (lf 6375989319) (lf 9076870068535266394310))) (node (node (node (lf 1237127) (lf 16980484301) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 3342687) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311901) (lf 9076798001593970114710)) (node (node (lf 82814444134824463330082835) (lf 141303956185305) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204227498147) (lf 11275378728) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 16980353243)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 14362001425) (lf 106114751766697) (lf 106114751766697)) (lf 15638143173) (lf 15772442819)) (node (node (lf 6375596055) (lf 3359031) (lf 6375596055) (lf 6375596055)) (node (lf 8120639529) (lf 117661971955796) (lf 8120639529) (lf 8120639529)) (lf 5839151171) (lf 1908967))) (node (node (node (lf 630829) (lf 16040943791) (lf 630829) (lf 630829)) (node (lf 6912532515) (lf 3441003) (lf 6912532515) (lf 6912532515)) (lf 106115557138589) (lf 14564384921)) (node (node (lf 83417800140907063963435012) (lf 68726792364093) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 15436128358) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 10404368998033204142098) (lf 3178773) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170915) (lf 102264782405656) (lf 12148170915) (lf 12148170915)) (lf 12175328519692063703115) (lf 13134568224772871192612)) (node (node (lf 35736342732825) (lf 3375425) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614280873) (lf 136354072559706) (lf 136901614280873) (lf 136901614280873)) (lf 51133264076883) (lf 61030211084363)))) (node (node (node (node (lf 548883) (lf 9224444023324234498250) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 3342667) (lf 6644097059) (lf 6644097059)) (lf 105016045559979) (lf 8117540287063797563540)) (node (node (lf 9961593105864873607174) (lf 140753462165680) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582308) (lf 3375481) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228341791) (lf 12765570287955624935450)) (node (node (lf 5838675991) (lf 17249050873) (lf 5838675991) (lf 5838675991)) (node (lf 7449485359) (lf 14227767303) (lf 7449485359) (lf 7449485359)) (lf 14295802051) (lf 14967054497)) (node (node (lf 6241361947) (lf 3359011) (lf 6241361947) (lf 6241361947)) (node (lf 101716973625493) (lf 138549740404776) (lf 101716973625493) (lf 101716973625493)) (lf 7315628109) (lf 13208364209916567371846))) (node (node (node (lf 303109) (lf 15906726117) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 3277145) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026797) (lf 12617996333166656798742)) (node (node (lf 1319057) (lf 1126035161941164210) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034107016) (lf 3383707) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96716463925156082222497824) (lf 51133398294605)) (node (node (lf 18143619768329) (lf 3293443) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040583343) (lf 10200743953) (lf 16040583343) (lf 16040583343)) (lf 13893165251) (lf 7181492323)) (node (node (lf 14832345237) (lf 3260715) (lf 14832345237) (lf 14832345237)) (node (lf 1396146674166186006) (lf 126456320278586) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14966972619) (lf 9076870068535266164902))) (node (node (node (lf 9739988966106397196292) (lf 9298226494919463764140) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 3424613) (lf 125906229502117) (lf 125906229502117)) (lf 95509714830349899919622172) (lf 66526426882073)) (node (node (lf 10403111059) (lf 1153058410315055288) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 12483338298) (lf 129205167055019) (lf 129205167055019)) (lf 106115288670369) (lf 121510733455517)) (node (node (lf 101715631349897) (lf 3293453) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 15301640209) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127556637982856) (lf 59930430972003)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023605) (lf 128657088397396) (lf 66524816023605) (lf 66524816023605)) (lf 102157552558725185994768402) (lf 15638257833))) (node (node (node (lf 1679505) (lf 131407411994799) (lf 1679505) (lf 1679505)) (node (lf 127004935774371) (lf 3195245) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971885) (lf 14564368537)) (node (node (lf 117108257235091) (lf 1711436585126035516) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 16644087928) (lf 7315234853) (lf 7315234853)) (lf 6644392003) (lf 6376087583)) (node (node (lf 102815008792731) (lf 3211543) (lf 102815008792731) (lf 102815008792731)) (node (lf 837768498751226002) (lf 119856968712216) (lf 837768498751226002) (lf 837768498751226002)) (lf 129206375243971) (lf 125909316706469)) (node (node (lf 10805829789) (lf 3522881) (lf 10805829789) (lf 10805829789)) (node (lf 136902151184537) (lf 136354743648356) (lf 136902151184537) (lf 136902151184537)) (lf 51132995624981) (lf 61030076801099)))) (node (node (node (node (lf 1335429) (lf 9224435015574619766954) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 3424597) (lf 11208532131) (lf 11208532131)) (lf 103916399583387) (lf 990910679573102740)) (node (node (lf 1302663) (lf 679987) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 3473785) (lf 97318121824421) (lf 97318121824421)) (lf 516143) (lf 122610379350171)) (node (node (lf 87421443301523) (lf 17249050817) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 14630469639) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 17248788641)) (node (node (lf 4093878293) (lf 3195173) (lf 4093878293) (lf 4093878293)) (node (lf 828761849185206420) (lf 117659824472116) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738501) (lf 13208364209916567142438))) (node (node (node (lf 1351813) (lf 139104127639781) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 3490139) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 135804653068487)) (node (node (lf 1812111379) (lf 136356019618006) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 1106053) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 68725718605853)) (node (node (lf 48930482233365) (lf 3449251) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737416605737) (lf 12080021521) (lf 35737416605737) (lf 35737416605737)) (lf 15503843527) (lf 7181459491)) (node (node (lf 2214846491) (lf 3244337) (lf 2214846491) (lf 2214846491)) (node (lf 4362543157) (lf 116561118134336) (lf 4362543157) (lf 4362543157)) (lf 16040845519) (lf 57731273498665))) (node (node (node (lf 237585) (lf 61030076833839) (lf 237585) (lf 237585)) (node (lf 8412526040113556504708) (lf 3359079) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187741) (lf 14564384981)) (node (node (lf 1220629) (lf 16980599019) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 14228168788) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595480224) (lf 16980353237)) (node (node (lf 7969822186296669536392) (lf 3244303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 15704342545) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 55531981545509)) (node (node (lf 12819095707) (lf 3440955) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 125358687682646) (lf 35737953443865) (lf 35737953443865)) (lf 14295916691) (lf 16712016101))) (node (node (node (lf 1417373) (lf 16040960177) (lf 1417373) (lf 1417373)) (node (lf 8486285992611741450374) (lf 3211631) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298010295745849426076) (lf 1777817)) (node (node (lf 99516339658901) (lf 1153060609606910140) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 1105937) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 14967070935)) (node (node (lf 120409073885339) (lf 3408153) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 136349643374616) (lf 29140480991253) (lf 29140480991253)) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 106113677893785) (lf 3178821) (lf 106113677893785) (lf 106113677893785)) (node (lf 1116998273120764056) (lf 138553901154406) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 48933972254741) (lf 13355938164705535475786)))) (node (node (node (node (lf 1597575) (lf 59930565189709) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 3359063) (lf 11476983971) (lf 11476983971)) (lf 7010609527555859234970) (lf 52232775720983)) (node (node (lf 1695903) (lf 2023635) (lf 1695903) (lf 1695903)) (node (lf 101716705222821) (lf 3219847) (lf 101716705222821) (lf 101716705222821)) (lf 105565935583406) (lf 120410684874907)) (node (node (lf 711652314142883974) (lf 2105537) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702695) (lf 15435874311) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 140752388325536)) (node (node (lf 10805813403) (lf 3309863) (lf 10805813403) (lf 10805813403)) (node (lf 4228325415) (lf 128654940913716) (lf 4228325415) (lf 4228325415)) (lf 1695823) (lf 131407277777063))) (node (node (node (lf 188423) (lf 139104127639725) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 3162463) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977645) (lf 8191327264458147414166)) (node (node (lf 3422740499) (lf 206716307046456) (lf 3422740499) (lf 3422740499)) (node (lf 96218878664867) (lf 1187973) (lf 96218878664867) (lf 96218878664867)) (lf 106115691323553) (lf 12839492372788972978204)) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11879702701) (lf 12885426193) (lf 11879702701) (lf 11879702701)) (lf 127008023109831) (lf 15369789603)) (node (node (lf 2080595991) (lf 3424565) (lf 2080595991) (lf 2080595991)) (node (lf 4362543145) (lf 126456722931776) (lf 4362543145) (lf 4362543145)) (lf 6107603027) (lf 136904835916005))) (node (node (node (lf 368645) (lf 7449927727) (lf 368645) (lf 368645)) (node (lf 56627600613411) (lf 3506535) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021045) (lf 1777879)) (node (node (lf 29139004497941) (lf 16846250171) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 14630821978) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 50031738724379) (lf 3358995) (lf 50031738724379) (lf 50031738724379)) (node (lf 417811) (lf 16912449553) (lf 417811) (lf 417811)) (lf 58829979639883) (lf 59930162274341)) (node (node (lf 14966841503) (lf 3195197) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703145) (lf 138552827412566) (lf 106115288703145) (lf 106115288703145)) (lf 14698569923) (lf 1908905))) (node (node (node (lf 253969) (lf 17248919785) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 35738356244511) (lf 52233044189259)) (node (node (lf 6641530511650192507012) (lf 7449862207) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906250925) (lf 11274616839) (lf 15906250925) (lf 15906250925)) (lf 8338874188302428700867) (lf 14967038111)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782356) (lf 105564391079976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173263995074) (lf 1892455)) (node (node (lf 7084274890716363292816) (lf 3162439) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638710399019) (lf 12544182333624451366932) (lf 13355938164155175485482))))) (node (node (node (node (node (lf 548869) (lf 131407411962059) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 3195211) (lf 6644080675) (lf 6644080675)) (lf 11584834534455803985946) (lf 117112149942421)) (node (node (lf 385055) (lf 1153052362330144944) (lf 385055) (lf 385055)) (node (lf 57727649128487) (lf 3506547) (lf 57727649128487) (lf 57727649128487)) (lf 4362592303) (lf 52232909905947)) (node (node (lf 47830433718291) (lf 7382745150) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 12483354682) (lf 1433647) (lf 1433647)) (lf 11953868503918561476612) (lf 17248805085)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 99517816152213) (lf 126455112319016) (lf 99517816152213) (lf 99517816152213)) (lf 7315497035) (lf 61029808365607))) (node (node (node (lf 1089541) (lf 68726792429613) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3539287) (lf 1351717) (lf 1351717)) (lf 9224227823600260169882) (lf 12617996333166656897094)) (node (node (lf 270353) (lf 1859795) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 3473789) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260913) (lf 9224362949183415074970)) (node (node (lf 18143619768341) (lf 3227907) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 16644104312) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 7181475939)) (node (node (lf 12684894365) (lf 3162411) (lf 12684894365) (lf 12684894365)) (node (lf 4228177943) (lf 117660227125306) (lf 4228177943) (lf 4228177943)) (lf 7449731143) (lf 9076870068535266394278))) (node (node (node (lf 1368199) (lf 16980484269) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 3514795) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 1777753)) (node (node (lf 10134659219) (lf 141303956054201) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 12080021509) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 14832853149)) (node (node (lf 88520954912905) (lf 3195149) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879686313) (lf 14362484822) (lf 11879686313) (lf 11879686313)) (lf 15637979273) (lf 15772442787)) (node (node (lf 6375858207) (lf 3408183) (lf 6375858207) (lf 6375858207)) (node (lf 8120639513) (lf 119860995244116) (lf 8120639513) (lf 8120639513)) (lf 5839151123) (lf 15638257833))) (node (node (node (lf 9887797121271134814212) (lf 16040911055) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6912598055) (lf 3457387) (lf 6912598055) (lf 6912598055)) (lf 139101174472885) (lf 136903762043033)) (node (node (lf 83418980732527781374738436) (lf 208915598770268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094042157) (lf 15704342533) (lf 4094042157) (lf 4094042157)) (lf 5570617411) (lf 6376087639)) (node (node (lf 10404369013426501156891) (lf 3195157) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12148170899) (lf 105563317338136) (lf 12148170899) (lf 12148170899)) (lf 120410416455883) (lf 13134568226422339960868)) (node (node (lf 10625473221738958618640) (lf 3408193) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136901614280857) (lf 138553095848026) (lf 136901614280857) (lf 136901614280857)) (lf 48933972369477) (lf 61030211084331)))) (node (node (node (node (lf 548899) (lf 9224444023324234498218) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 3277139) (lf 3422904355) (lf 3422904355)) (lf 105016045559963) (lf 990910679573217428)) (node (node (lf 1302673) (lf 140753327947952) (lf 1302673) (lf 1302673)) (node (lf 89464347826474012186542088) (lf 3408249) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 516155) (lf 12765561280206010400794)) (node (node (lf 5838659603) (lf 141304224751809) (lf 5838659603) (lf 5838659603)) (node (lf 3154468903) (lf 14228185172) (lf 3154468903) (lf 3154468903)) (lf 15369543875) (lf 17248805025)) (node (node (lf 2214830101) (lf 3391779) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 102266661453876) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 13208364209916567371814))) (node (node (node (lf 565253) (lf 16980484331) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 3359067) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026781) (lf 12617996332616565440534)) (node (node (lf 1450129) (lf 16712130791) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 57349) (lf 1400875) (lf 1400875)) (lf 11806208975238779568176) (lf 68725718605909)) (node (node (lf 48930482233367) (lf 3326211) (lf 48930482233367) (lf 48930482233367)) (node (lf 8781505959783715651750) (lf 10201735192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14430036163) (lf 6913024067)) (node (node (lf 14832607389) (lf 3309867) (lf 14832607389) (lf 14832607389)) (node (lf 1396149973103722518) (lf 128655343566906) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16040714443) (lf 9076870067985174806694))) (node (node (node (lf 9740061023700435124228) (lf 1957999) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6641602578041397330052) (lf 3457381) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95509714816837451367415836) (lf 66526426865689)) (node (node (lf 12013723795) (lf 1121531562716496056) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 12885426181) (lf 129205167022243) (lf 129205167022243)) (lf 7121298999747529801888) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3326221) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 15302008932) (lf 1466419) (lf 1466419)) (lf 1044953874094915720) (lf 57731139264549)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 136353669906516) (lf 31339638497305) (lf 31339638497305)) (lf 14430150867) (lf 16712016101))) (node (node (node (lf 1286277) (lf 1076488969238724782) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 3309933) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 16711885013)) (node (node (lf 99516339626131) (lf 141304224653501) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 16912449541) (lf 7315365933) (lf 7315365933)) (lf 97322144410151951708749891) (lf 6376054863)) (node (node (lf 120407194837147) (lf 3227927) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 125354526933016) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 106113677910169) (lf 3547567) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614182553) (lf 138553766936676) (lf 136901614182553) (lf 136901614182553)) (lf 46734814781461) (lf 61030076801067)))) (node (node (node (node (lf 1597573) (lf 9224444022773874507946) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 3473749) (lf 11476967587) (lf 11476967587)) (lf 105015911276715) (lf 1761367)) (node (node (lf 1433735) (lf 203416228479026) (lf 1433735) (lf 1433735)) (node (lf 92919941079177) (lf 3506553) (lf 92919941079177) (lf 92919941079177)) (lf 516127) (lf 121510733373595)) (node (node (lf 118207768879251) (lf 2105593) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 14630838362) (lf 7449468967) (lf 7449468967)) (lf 14295867589) (lf 140752388325592)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (node (lf 846776247694688404) (lf 119858847760436) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480325) (lf 13208364209366475784230))) (node (node (node (lf 1613957) (lf 130307900350669) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 3195229) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860085) (lf 122609976533143)) (node (node (lf 3422724115) (lf 2039929) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 139269) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 68725718556749)) (node (node (lf 48932092846101) (lf 3482023) (lf 48932092846101) (lf 48932092846101)) (node (lf 11215841098488869093392) (lf 12080783412) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15503909063) (lf 15504023779)) (node (node (lf 2214846487) (lf 3309873) (lf 2214846487) (lf 2214846487)) (node (lf 3825639465) (lf 117660629778496) (lf 3825639465) (lf 3825639465)) (lf 1071978770998051014) (lf 66527500754985))) (node (node (node (lf 368657) (lf 7449960527) (lf 368657) (lf 368657)) (node (lf 8412526040113757855876) (lf 3408231) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472891) (lf 14564384981)) (node (node (lf 29138736029715) (lf 16980599003) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 14362001413) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933327044768) (lf 14832803997)) (node (node (lf 7969822190145161576584) (lf 3260687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 15704662122) (lf 3557187603) (lf 3557187603)) (lf 50032947060803) (lf 59930430971973)) (node (node (lf 14966579355) (lf 3506491) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023593) (lf 126458199326806) (lf 66524816023593) (lf 66524816023593)) (lf 14698602707) (lf 15638241449))) (node (node (node (lf 1679517) (lf 17248936169) (lf 1679517) (lf 1679517)) (node (lf 1035920284480454790) (lf 3285391) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9298023808193998979228) (lf 16711884953)) (node (node (lf 117108525703317) (lf 1153060609606779068) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 1187975) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 14967070927)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 138548666662936) (lf 33538930286613) (lf 33538930286613)) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 10805813401) (lf 3195205) (lf 10805813401) (lf 10805813401)) (node (lf 1116994424494424216) (lf 136355146301546) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 51132995510293) (lf 13355938164705535475754)))) (node (node (node (node (lf 1335443) (lf 59930565189677) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 3408215) (lf 12013854883) (lf 12013854883)) (lf 9224227824150620029098) (lf 52232641470535)) (node (node (lf 1695919) (lf 2023603) (lf 1695919) (lf 1695919)) (node (lf 97318121808009) (lf 3375485) (lf 97318121808009) (lf 97318121808009)) (lf 105565935583390) (lf 9224371956933029675210)) (node (node (lf 963853893275631750) (lf 3162371) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819243183) (lf 15436144742) (lf 12819243183) (lf 12819243183)) (lf 8412670172895966150788) (lf 140752388292768)) (node (node (lf 10537361557) (lf 3408169) (lf 10537361557) (lf 10537361557)) (node (lf 4228325399) (lf 136351522422836) (lf 4228325399) (lf 4228325399)) (lf 5302214727) (lf 131407143526599))) (node (node (node (lf 319495) (lf 16980484325) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 3211615) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977629) (lf 9076798002144061571222)) (node (node (lf 5570224147) (lf 206716306915384) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 10200743941) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 12839492372788570325020)) (node (node (lf 84628054252196339615170568) (lf 3178761) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751783081) (lf 12886089792) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489704943750) (lf 15772475619)) (node (node (lf 4228112411) (lf 3473717) (lf 4228112411) (lf 4228112411)) (node (lf 4362543129) (lf 128655746220096) (lf 4362543129) (lf 4362543129)) (lf 5704933443) (lf 15638257893))) (node (node (node (lf 630789) (lf 13503516619794991923246) (lf 630789) (lf 630789)) (node (lf 3154452519) (lf 3539303) (lf 3154452519) (lf 3154452519)) (lf 139100906021037) (lf 16711885015)) (node (node (lf 46731190542357) (lf 16846119099) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 15301640197) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 50031738740763) (lf 3391763) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 16912621692) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 13134568226422340206660)) (node (node (lf 8191210140627843104918) (lf 3277117) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703129) (lf 125358956118106) (lf 106115288703129) (lf 106115288703129)) (lf 14698569875) (lf 16712016041))) (node (node (node (lf 385041) (lf 15906709681) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 3359091) (lf 26940786663461) (lf 26940786663461)) (lf 4362592315) (lf 52233044189211)) (node (node (lf 7822122132367603810436) (lf 901214) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 11275395112) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 122610245099727)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 116559507521576) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398212802) (lf 61029942616163)) (node (node (lf 1335331) (lf 3211591) (lf 1335331) (lf 1335331)) (lf 34638576115755) (lf 12544200348022960848916) (lf 131407546245323))))) (node (node (node (node (node (lf 286727) (lf 131407411765419) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3244363) (lf 2886000675) (lf 2886000675)) (lf 11584825526706189451290) (lf 121510330671253)) (node (node (lf 647199) (lf 130857723297968) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 3539315) (lf 26940786647049) (lf 26940786647049)) (lf 4362592287) (lf 12765570287955625001034)) (node (node (lf 2080579607) (lf 7382745150) (lf 2080579607) (lf 2080579607)) (node (lf 3288719399) (lf 12885426183) (lf 3288719399) (lf 3288719399)) (lf 11953940561512599404548) (lf 14967087265)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447589) (lf 128654135607336) (lf 103916265447589) (lf 103916265447589)) (lf 6241755205) (lf 56631493189671))) (node (node (node (lf 73733) (lf 13429720636300764741676) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3178841) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 12617996333166656897046)) (node (node (lf 401425) (lf 1859763) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 3506557) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260897) (lf 9224371956382669815962)) (node (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 16912449543) (lf 12819226791) (lf 12819226791)) (lf 12027664488512300269574) (lf 6778806339)) (node (node (lf 14832378013) (lf 3195179) (lf 14832378013) (lf 14832378013)) (node (lf 1396149973103820838) (lf 119859250413626) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 7449862223) (lf 8781695141208057757862))) (node (node (node (lf 1630343) (lf 139104127590605) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 3375461) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 66526426882133)) (node (node (lf 10403094675) (lf 1153058410315186392) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 12080685108) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 121510733455565)) (node (node (lf 101715094446217) (lf 3244301) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953460909) (lf 14630469649) (lf 12953460909) (lf 12953460909)) (lf 127557845958852) (lf 8634112179769926238370)) (node (node (lf 86441664369572614550798358) (lf 3424567) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953542185) (lf 125358553464916) (lf 35737953542185) (lf 35737953542185)) (lf 6107586627) (lf 16712016103))) (node (node (node (lf 1286289) (lf 16040911023) (lf 1286289) (lf 1286289)) (node (lf 88859811084653856798556166) (lf 3539307) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472877) (lf 1777877)) (node (node (lf 86321931657363) (lf 208915598770236) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 15704563818) (lf 7315267629) (lf 7315267629)) (lf 6644359235) (lf 52232909938719)) (node (node (lf 10404369013426366930962) (lf 3227925) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12550824099) (lf 116558433779736) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 128108474425541)) (node (node (lf 10625612834976808796176) (lf 3440961) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115288604825) (lf 126459138850916) (lf 106115288604825) (lf 106115288604825)) (lf 48933972369429) (lf 59930565173323)))) (node (node (node (node (lf 9518817198302440767492) (lf 8781713157805590528170) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 3375445) (lf 6644129827) (lf 6644129827)) (lf 103916399648939) (lf 972894631594852500)) (node (node (lf 1433745) (lf 811091) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582280) (lf 3424633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4228341807) (lf 12765570287405265141786)) (node (node (lf 5838725143) (lf 2105597) (lf 5838725143) (lf 5838725143)) (node (lf 4228243499) (lf 14362001415) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 17248788697)) (node (node (lf 4093911069) (lf 3522851) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571364) (lf 105565196386356) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832738507) (lf 108202919607636519910162470))) (node (node (node (lf 1122437) (lf 15906726093) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 3391835) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 119311441748119)) (node (node (lf 1204243) (lf 16712130775) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 1105925) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568160) (lf 51133398294557)) (node (node (lf 48932092846103) (lf 3350935) (lf 48932092846103) (lf 48932092846103)) (node (lf 1450033) (lf 11274616849) (lf 1450033) (lf 1450033)) (lf 15503777987) (lf 6913024035)) (node (node (lf 8117414157133615939732) (lf 3178801) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149972701069334) (lf 136351925076026) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14966972615) (lf 1908841))) (node (node (node (lf 11342651529) (lf 7449960551) (lf 11342651529) (lf 11342651529)) (node (lf 8412490009117514285188) (lf 3506533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187765) (lf 1549287205854937112)) (node (node (lf 12013756563) (lf 9445854497302006923448) (lf 12013756563) (lf 12013756563)) (node (lf 837765199746654370) (lf 12885991488) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 139103053766813)) (node (node (lf 7969714099905612644488) (lf 3162383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434227) (lf 15435874321) (lf 434227) (lf 434227)) (lf 127557845958792) (lf 59930162520133)) (node (node (lf 14966595743) (lf 3359035) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 138552693194836) (lf 66524279119913) (lf 66524279119913)) (lf 14698586323) (lf 1908965))) (node (node (node (lf 1417349) (lf 16040960233) (lf 1417349) (lf 1417349)) (node (lf 127005338427555) (lf 3342701) (lf 127005338427555) (lf 127005338427555)) (lf 7084401006900703232156) (lf 14564368537)) (node (node (lf 117108525670547) (lf 139104127525053) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 16912523388) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 6376054815)) (node (node (lf 102814874558611) (lf 3277079) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834789) (lf 126454038577176) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 10805829785) (lf 3457347) (lf 10805829785) (lf 10805829785)) (node (lf 864792845361676440) (lf 128658296356966) (lf 864792845361676440) (lf 864792845361676440)) (lf 51133264076869) (lf 61030076604459)))) (node (node (node (node (lf 1204359) (lf 1941613) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 3490133) (lf 12013838499) (lf 12013838499)) (lf 105015911276699) (lf 52232775721043)) (node (node (lf 1695879) (lf 2056439) (lf 1695879) (lf 1695879)) (node (lf 101716705222823) (lf 3539321) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405487) (lf 122610245066907)) (node (node (lf 118208171548823) (lf 17249018049) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 15301640199) (lf 7449600047) (lf 7449600047)) (lf 15369609413) (lf 122060556402848)) (node (node (lf 6241624093) (lf 3162407) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 125356405981236) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 128108608643271))) (node (node (node (lf 1105927) (lf 130307900350637) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 3277149) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860077) (lf 135804116066455)) (node (node (lf 5570207763) (lf 66527500640313) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 1187845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389089) (lf 68725718556701)) (node (node (lf 84626873552489231146975240) (lf 3514795) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11215908654132681342992) (lf 12482723857) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127007486173379) (lf 15772459235)) (node (node (lf 4228128799) (lf 3375413) (lf 4228128799) (lf 4228128799)) (node (lf 3825639449) (lf 119859653066816) (lf 3825639449) (lf 3825639449)) (lf 1728595) (lf 66527500738601))) (node (node (node (lf 630801) (lf 7449960495) (lf 630801) (lf 630801)) (node (lf 1368103) (lf 3424615) (lf 1368103) (lf 1368103)) (lf 103916399665325) (lf 136903762043093)) (node (node (lf 46730922074131) (lf 16980598971) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 14362386518) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602263833815416992) (lf 16980353229)) (node (node (lf 7969822190145161560200) (lf 3293455) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483379) (lf 16643981329) (lf 483379) (lf 483379)) (lf 58829979623499) (lf 59930430971941)) (node (node (lf 12819095703) (lf 3522875) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023577) (lf 128657222615126) (lf 66524816023577) (lf 66524816023577)) (lf 14430134467) (lf 2040041))) (node (node (node (lf 1679533) (lf 16040927409) (lf 1679533) (lf 1679533)) (node (lf 1035923583082487942) (lf 3309935) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1564735) (lf 16711884953)) (node (node (lf 117110136316053) (lf 1139548160517701820) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 10200743943) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 14967070879)) (node (node (lf 120407194820755) (lf 3522841) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661720085) (lf 98967321215016) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 12953329821) (lf 3227973) (lf 12953329821) (lf 12953329821)) (node (lf 1116998273120665752) (lf 138554169589866) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 12544200349672429731908) (lf 13355938164705535279146)))) (node (node (node (node (lf 1597587) (lf 68726792478797) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 3424599) (lf 15235080355) (lf 15235080355)) (lf 9224227824150620029082) (lf 52232641470487)) (node (node (lf 927837191354318982) (lf 2056419) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222793) (lf 3391869) (lf 101716705222793) (lf 101716705222793)) (lf 105565935485086) (lf 8191345281055680184474)) (node (node (lf 963857191877664902) (lf 3187075) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16040468655) (lf 15704342535) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 140752254075040)) (node (node (lf 12684861595) (lf 3424553) (lf 12684861595) (lf 12684861595)) (node (lf 4228276263) (lf 138550545711156) (lf 4228276263) (lf 4228276263)) (lf 6375989323) (lf 135805726941383))) (node (node (node (lf 581639) (lf 15906676941) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 3277151) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311925) (lf 9076770979996205891734)) (node (node (lf 3422773267) (lf 1693419987324829752) (lf 3422773267) (lf 3422773267)) (node (lf 129204361732267) (lf 10201636888) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744801) (lf 14832853205)) (node (node (lf 84628054252200188107210760) (lf 3211529) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11879702697) (lf 14227767313) (lf 11879702697) (lf 11879702697)) (lf 15637995717) (lf 15504007363)) (node (node (lf 6375596059) (lf 3506485) (lf 6375596059) (lf 6375596059)) (node (lf 8120705081) (lf 136352327729216) (lf 8120705081) (lf 8120705081)) (lf 5704933395) (lf 128108608659625))) (node (node (node (lf 368669) (lf 16040943847) (lf 368669) (lf 368669)) (node (lf 56628003282983) (lf 3359083) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 14564384921)) (node (node (lf 46732801155093) (lf 1135045110511911098) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 15301910628) (lf 4094009387) (lf 4094009387)) (lf 5570601027) (lf 9298154428528259072156)) (node (node (lf 50031738707987) (lf 3490067) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 92369177608216) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 13134568226422340206628)) (node (node (lf 1318945) (lf 3309885) (lf 1318945) (lf 1318945)) (node (lf 136902151184565) (lf 126458467762266) (lf 136902151184565) (lf 136902151184565)) (lf 8043744303020015894674) (lf 1925227))) (node (node (node (lf 647185) (lf 17248919729) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 3391859) (lf 22542605918217) (lf 22542605918217)) (lf 4362592303) (lf 51133398278219)) (node (node (lf 7822230220957683957892) (lf 901182) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218149) (lf 12080021511) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 117659019165736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 57731273482279)) (node (node (lf 2617548835) (lf 3227975) (lf 2617548835) (lf 2617548835)) (lf 34638576115739) (lf 12544200349672429617172) (lf 130307900334283))))) (node (node (node (node (node (lf 286739) (lf 129207851638955) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 3293515) (lf 3422871587) (lf 3422871587)) (lf 11584834533905444192282) (lf 990910679573217476)) (node (node (lf 647215) (lf 140753462198448) (lf 647215) (lf 647215)) (node (lf 89462576903014139050622984) (lf 3252619) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228341807) (lf 12765570287955625000986)) (node (node (lf 47830836387863) (lf 17249050873) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 12886007872) (lf 4228259887) (lf 4228259887)) (lf 13758931139) (lf 17248805081)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447573) (lf 136350717116456) (lf 103916265447573) (lf 103916265447573)) (lf 7315497029) (lf 61029808136231))) (node (node (node (lf 172037) (lf 13429788191944845393964) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 3227993) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026805) (lf 12617969311018801217558)) (node (node (lf 1187977) (lf 1728691) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123400) (lf 3539325) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738221944865) (lf 1810525)) (node (node (lf 48929945346069) (lf 3285391) (lf 48929945346069) (lf 48929945346069)) (node (lf 16040452263) (lf 16912539772) (lf 16040452263) (lf 16040452263)) (lf 12027736546106338197510) (lf 6778806307)) (node (node (lf 12684861589) (lf 3244331) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103820822) (lf 125356808634426) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 13893198023) (lf 9076843046387410583718))) (node (node (node (lf 1122313) (lf 139104127590573) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 3391845) (lf 125906229469349) (lf 125906229469349)) (lf 95507501207548606221221916) (lf 48934106603545)) (node (node (lf 14161191059) (lf 1153058410315186360) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 12482723845) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728433) (lf 139103053766869)) (node (node (lf 119309428007061) (lf 3260685) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953460905) (lf 14630920282) (lf 12953460905) (lf 12953460905)) (lf 118760544960648) (lf 1876069)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542169) (lf 126458065109076) (lf 35737953542169) (lf 35737953542169)) (lf 6107586579) (lf 136904835915945))) (node (node (node (lf 1417361) (lf 131407411994831) (lf 1417361) (lf 1417361)) (node (lf 96218610196643) (lf 3178861) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 16711885013)) (node (node (lf 99516071190675) (lf 208915598639164) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 16643981317) (lf 4094009381) (lf 4094009381)) (lf 5570650179) (lf 6376087631)) (node (node (lf 87421711769747) (lf 3277077) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824083) (lf 117657945423896) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 128108474425509)) (node (node (lf 106113677910173) (lf 3473729) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184553) (lf 128658162139236) (lf 136902151184553) (lf 136902151184553)) (lf 51132995625029) (lf 59930565173291)))) (node (node (node (node (lf 1204357) (lf 9224444023324234301610) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 3391829) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399648923) (lf 990909030104334484)) (node (node (lf 1695889) (lf 811059) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678565896) (lf 3449251) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228341791) (lf 122610379350219)) (node (node (lf 84023517438318590189256710) (lf 17249050817) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 14362402902) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 14832836769)) (node (node (lf 6241394717) (lf 3178789) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571348) (lf 116560312827956) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480331) (lf 13208337187768711561254))) (node (node (node (lf 1220741) (lf 15906726061) (lf 1220741) (lf 1220741)) (node (lf 55528894308389) (lf 3440987) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 118211661586583)) (node (node (lf 1543675923) (lf 16577781975) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 1089543) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 68725718605901)) (node (node (lf 18143619751945) (lf 3416479) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416622121) (lf 11275477032) (lf 35737416622121) (lf 35737416622121)) (lf 14430101703) (lf 7181459523)) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 66527500755045))) (node (node (node (lf 6198790635083801870468) (lf 61030076833871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 3539301) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187757) (lf 1549304248486510616)) (node (node (lf 7748434236364146507923) (lf 1153058409375531192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981860438178) (lf 14227767301) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545760) (lf 14832804045)) (node (node (lf 7969822190145161576596) (lf 3211535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 15436226662) (lf 3959857203) (lf 3959857203)) (lf 127557845942408) (lf 59930162520101)) (node (node (lf 10671579287) (lf 3391803) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119897) (lf 119861129461846) (lf 66524279119897) (lf 66524279119897)) (lf 14295916739) (lf 15638241449))) (node (node (node (lf 1679493) (lf 17248936173) (lf 1679493) (lf 1679493)) (node (lf 783718705347707014) (lf 3162479) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298023808194401632412) (lf 2040025)) (node (node (lf 117110136283283) (lf 1153060609606910172) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 1187847) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 12913148743045081579550)) (node (node (lf 120407060603027) (lf 3375385) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 128653061865496) (lf 33538661834773) (lf 33538661834773)) (lf 129206509461699) (lf 1062977070778040516)) (node (node (lf 12953329823) (lf 3490115) (lf 12953329823) (lf 12953329823)) (node (lf 1116998273120764072) (lf 136354877866086) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 51133264076821) (lf 58830516477995)))) (node (node (node (node (lf 1335431) (lf 68726792478821) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 3539285) (lf 15235063971) (lf 15235063971)) (lf 105015911211163) (lf 52232775721031)) (node (node (lf 1433759) (lf 2023651) (lf 1433759) (lf 1433759)) (node (lf 101716168335497) (lf 3187075) (lf 101716168335497) (lf 101716168335497)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 118208171532435) (lf 17249018049) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 15301927012) (lf 11879702699) (lf 11879702699)) (lf 15369674949) (lf 1153043565163249824)) (node (node (lf 85837127663781805736280084) (lf 3227943) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228325427) (lf 126455917625396) (lf 4228325427) (lf 4228325427)) (lf 1062970472097464516) (lf 135805726957799))) (node (node (node (lf 73735) (lf 139104127639757) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 3342685) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 9076798002144061571270)) (node (node (lf 1812127763) (lf 206716307046488) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380318609451) (lf 1089553) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744825) (lf 12839352759550854397980)) (node (node (lf 84628054144109948558278664) (lf 3547567) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106114751783085) (lf 12483436602) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 15369789635)) (node (node (lf 6375612447) (lf 3391797) (lf 6375612447) (lf 6375612447)) (node (lf 8120639541) (lf 125357211287616) (lf 8120639541) (lf 8120639541)) (lf 5839167571) (lf 15638257893))) (node (node (node (lf 237573) (lf 7449927759) (lf 237573) (lf 237573)) (node (lf 2751782947) (lf 3457383) (lf 2751782947) (lf 2751782947)) (lf 103916399665309) (lf 119311441764505)) (node (node (lf 46732801122323) (lf 16846250203) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 14630469637) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 16980353181)) (node (node (lf 1269787) (lf 3326223) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 16644186232) (lf 417827) (lf 417827)) (lf 50033081278531) (lf 57731139018789)) (node (node (lf 14966579351) (lf 3178813) (lf 14966579351) (lf 14966579351)) (node (lf 66524279021593) (lf 136353804124246) (lf 66524279021593) (lf 66524279021593)) (lf 14430134419) (lf 16712016041))) (node (node (node (lf 918828892453732484) (lf 17248936113) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1035923583015338118) (lf 3342703) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4362592315) (lf 1794139)) (node (node (lf 117110136348821) (lf 1153060608667254972) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 10201653272) (lf 12685025453) (lf 12685025453)) (lf 14161633475) (lf 14967038159)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 102265856147496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 12953329817) (lf 3342661) (lf 12953329817) (lf 12953329817)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (lf 12544200349672429731860) (lf 13355929156955920744490)))) (node (node (node (node (lf 1597603) (lf 68726792478765) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 3473751) (lf 15235113123) (lf 15235113123)) (lf 9224227824150619963546) (lf 47834326425623)) (node (node (lf 1187857) (lf 2056403) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3416479) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015844126878) (lf 9224371956933029675162)) (node (node (lf 963857191810515078) (lf 3195139) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11745452199) (lf 15704580202) (lf 11745452199) (lf 11745452199)) (lf 56630151012419) (lf 1859683)) (node (node (lf 14832345243) (lf 3457321) (lf 14832345243) (lf 14832345243)) (node (lf 4228276247) (lf 105565599039546) (lf 4228276247) (lf 4228276247)) (lf 7449731147) (lf 131407143297191))) (node (node (node (lf 1122439) (lf 15906676909) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 3318163) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311917) (lf 9076798002144061472918)) (node (node (lf 5570256915) (lf 1693419987324829752) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 11274616837) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 14832853197)) (node (node (lf 84628054252200188107194376) (lf 3227913) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953460911) (lf 14228267092) (lf 12953460911) (lf 12953460911)) (lf 13356277897) (lf 15504007331)) (node (node (lf 4228112407) (lf 3522869) (lf 4228112407) (lf 4228112407)) (node (lf 3825541145) (lf 138551351017536) (lf 3825541145) (lf 3825541145)) (lf 6107619411) (lf 16712016103))) (node (node (node (lf 630813) (lf 16040943823) (lf 630813) (lf 630813)) (node (lf 6912548903) (lf 3391851) (lf 6912548903) (lf 6912548903)) (lf 106115557138605) (lf 16711885015)) (node (node (lf 46732801187861) (lf 2072701) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 15435874309) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 1826911)) (node (node (lf 10404224882845128286226) (lf 3522835) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550840499) (lf 98966247473176) (lf 12550840499) (lf 12550840499)) (lf 12175328513094859710530) (lf 13134550210374361710628)) (node (node (lf 35736342749209) (lf 3350935) (lf 35736342749209) (lf 35736342749209)) (node (lf 101716973658265) (lf 128657491050586) (lf 101716973658265) (lf 101716973658265)) (lf 1744981) (lf 61030211084387))) (node (node (node (lf 253959) (lf 17248886961) (lf 253959) (lf 253959)) (node (lf 57727112241189) (lf 3424627) (lf 57727112241189) (lf 57727112241189)) (lf 4362592287) (lf 51133398278171)) (node (node (lf 1237015) (lf 770110) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 12080701492) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 1004422578034032798)) (node (node (lf 981886983952621714) (lf 3522845) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363464596172608667668) (lf 119858042454056) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 61029942616103)) (node (node (lf 2885984291) (lf 3342663) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051498) (lf 119311307530437) (lf 130307900334251))))))
set_option maxRecDepth 524288 in
private def p2458691 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x190c6c88ae70c962b3c6ca8acb123223346778897115e2b7c1d1839f0052009c0128cc711722a2c548892f126626dc523899f06f632b41458ac315b62afc3e68bfc998f2ad401187ad0f661ebc55f8adb068e145c6638773111607d41228d03907a01da677cab5155a03fc56985cb0c7632042d686f9013a14cc56f86df0a561474565833f08ea2ab401183a3073e122c5638c2d19de24e452888fb109622243d687cd0f1e1c8456d4cef867e00a401389b515120dec45c8ac30f5a355c2268889113a0c8c20d48cd923203fc3258acf025a190c6778897115e2b7c4668d029a87118c4794d039a062b0c6ab8029004a23f46a188b9157e366454a48cd81fe23326cacd9115ce2b4c24080ff0c962b3c096812b0c8633bc44b88af15be365c6ca4d998516268649b89a09b2f355c5618c931a05365645c8a8b151a24bc4988a4713ca23f465684af1096213456d832d15c61f346c9c82911092676547899c9b232b4c48988ad0c8635626c7cd8511cd36364da837a995b00ac0148cac9b17145c3b74d89907a222a6c3c8411ac1361660589b89b07302c5084d818e421e226bfc7210f1d35f66b1899a9af7216447e4d798a661e826bbc325013935d63df88c49ae71b9c42989049ae335a44f14d6f90ae23ea6b6c9d7089135ae4b98935152622ea6b4ca9f136d359e32c863a9acb17e464185b515ae3516378863a919b190c4668ae70c962b3c67788af15be097c55f88fd1a87212c3ec8347111123363218255115a351463a88cd15be0f9c6a14ce3915a338a6b1ca9f148d358642180769abf04fc5498d5d948625ca635c8ad18d5356e4568d598faa23126abc7ad0f5e1ecc56d8bfd157d355628b87729aa721343c94d518d9e353e28986069a9b270455489e09a8b095463a8d449a9724c45464d4991fa1dfc45c4977952e25da677c5cb19dd351e5468a8f13c9351656f87db1a87097c55f4d4183b2127269fc8ff0b4a23f269ec08902c2253c69dca9912f134e623a88fe9a6f0d1c2694d35850e2afa699c459083934c637188fe9a5f00ac0138d269a5b1f4c3b84d2b8c0e227c4774d298a3201da693c5b70bf1349621688e69a4724cc4cf4d21912626d45548a7a9a3f14343034d1d908e01da68dc52b0c7934663e383e7118d345e36f88fa9a2b1b644774d1391ce34465458d0f953e2a72686c92f153a239a685c8ad0cb6245c4624d098caa2322641c02b004e320a683c5cb0c79341632f88c49a0700a4013834d06f60e94680c839136933fe1f38cfd8fb632f267dc8d30d3d33e64978a5299ef1b7c31d4cd39096334a63fcc7f051532ae655899e99bb2acc55588ff11fa169466e4cf58056009c545892f141e17e4679cacf19e3172c3288cef8c7633b636f88fe994f329c4e04ceb868e1352670c5cd19c133a63d18ce7909623f2672c42707fd338e3ed88c699c31af434f4cdf929e337642c808899b724dc4df4cd9868e0a9a66bc8ad19ab196c63b4ccd999a283a669c6df120933461bd8ccf936e33364978ccb951622ea664c46500ed331e55a8aad0046196448c88890e361c7444586f70df220f441f809d00ee0ca40d584d0998b2a2c54f89b706f5292e49a8a149427292c53c8a1299872854660ca43137932fe54f8a0e997b22b432f88ca997730f44dd4cb98e5232de426878899631c846584cb58f1232ce6378a88996300ac014875f189e22f2657c91d13060792656c7210ebd32ae53c8a9099530c4447e4ca79272329654488ba932f2a1c4cb4ca3862623f24e6c93913993286311878711f5327e31185a311f532761a78c9b8052009c1bd4c998a66320263fcc7f133d325e3dc88c4992b20c446888f099271dfc47e4c918cd62312647c5230c4616943c44c8d90962412645c3dd122a231a644c5330f4d27f654389fc990f1ca444946e18b7e1b842918622990b16d42fc4c838b7217e2640c5cb0ca618f263fc933152222f263ec8bd189b31344db4c7b8b722b3a63cc46309a931de48988c498eb22bc29987c50cbe1e9c451863c935329cc4d44c73869e10cc1bb4c71869a0ecc12f837b0f1e26d4637caa914a131b6390875c98a316346284c6b8b96195431d4c6989b615fc2ae850514022a5c4f84c678ee61dc42c9883f00ed31562d78c5498cb0b2c4094c6390c60272630c85d1025317e5078a470bf21d7c0688c5d84460e4a62dc723102e1fc262cca9b18af2aa452e4c5586520272629c7230ff131462c788ee881f229c207869e989f291c626ca9f1515312e1d2878b1893271c623ca7914ad31161308263182330440064c4384461dd2620c41d03b21a7a61fc1790d3d30f64998a4a987704241d34c3984be0e9261bc6250bee30c66188a18986b24bc4db837898671cec4544c319272283260fc00d0462307a617c6cb00ed30b61b28367004130ae405881305fe163c03b4c298cc218f24a1c94f1243018c4908942984f246c0064c258e8215cc4084c2381be30860068c1f80c6246c54b8940983b0e9460dca8910732aa44e04837907220dc03b4c1986be113420e4c17891623f260ac43d11c9304e29986369823022448f8a99129d303e4a78088981b238c605c9311541302653d8aa91511301e27884ef101130162ea85d70041300e13487a6980308e41c84bff877a22ea5fec517048e1dca5fdc5170c0d2fe61db83bd1719) (ReplayFast.packedGroup 6 0x16f46104e5b98360e9a72cc723103214043ad4e5789620a1409f4e5580ca2ae41c6839506c603ea728c7230eb617f42fa88191ca1394e32f8b429ca316ec7224e4f827a2704554896e9c9b1c8c2db8e3d0bf203441c84e4b8156392640a888a9c8f205c4724e4595de2ad404f80d501b63082721c481074d390622c8b371c7f0d544494e3d8696224a718c8d311dd1e3653e822316a61c8c05580a70f1a2d3c7188b570f8e0aa41f08b33069a197c5a188930b6e19ac59f4e318f1a2d3c11180ab014e023403387c30546095413482cf05522d4c3a387c3075e190c055808d011601a403388bb151224e44e08e291c622cec24e8481074a23f41a5835510962cdc4428889109223ac71dc8d5083538c607f87c314fa1c8c3a3806915720f641f28b3316560d340848893168616d445786530a6638c4320851b0dbe13c447d884b0f4138e60558815102e222c4878b5a9c530ebc1d583a909020d34714491f9532247a718c0a70f9214cc2a4494392860222709c51d0c4d294670987f69187199459f48c1869a0e9a3c6ca0f04462d4c39186431c621e3446088c316ae22dc544893914a2213405580a70f16095471bc7d9054538d63fc87f30b061572702c84d1b45230639186430156029c14f82a904aa23045ab88b7151224e45288e2c8f1b1de450780ab011e0234718878d102a3812719c0d906f138c611186430156029c3d687af0eae0aa45ab83e10cd6197c33a8b33167e2d0c5958d2781ba349a3c6ca4704462d4c391875b09f61e32717c84d16a538b6426878a9c57109c2564e2996660f6459d478d8ef2190c05580a7011e023457987d911120a8c2a482a91096095428e83af0f1a294449c8a89117a2d5c32f8277003e14ea713c2a3109609543c54e259282018a711c0ab1c431eb44454e1f8dbe1c6270ec47511f9386e21e83c91c33382c4734c0d981a2a3270bc5b701ba17da70ac3cf1175384e18782b29c230d4c613c91d184d383e23a842509a138365498a4b0bed382e5508e0992622a3445d4e07887a239a702c86b110d380e06e83789c0330345244dff8112216c4aa8a3f14e937f615682b10d0e1a140ac815d0ab61554610490188f62402500ca97140137ee277858b0a3537e62e6869e9a2b243c6fc8cc9108234526fcc8f311e21b6c6c340cb81960462664c467199137de2e985cb0db937d6432826d0f4537be6f78df38daa21144774def9a3a37ba6f8c1f50dae1c5a6f7c8ef11e21b5c6644db78a7236da6f6c59500ee1b5c4244deb915e007c29b87a10f4e21941374de98b22146a6f1c8651111377e6ef8845108e378a6f3c7330ee537966ef88431082378e61780771bc3119c4794ddf91de23c42328c2e9bbb07240ea84d0985f1b346174ddb8b56222252ec8e9153624e452e8a7b0fe21a044494dd987ca07dc0a94dd78ce21c6a6eac463071d374e29887a09ba3228c3064d078cae341a6e7c6f70e25373636f8cf098c721946314dcb8f821e8a4cfc99f1266372654888b89b8f07dc6754cf1909623ea4dfc9bf19e222e26b0c1a50b2a35826e2c50b0ee5370e62788b69a5f19146974dc1867a22226dfc88b063a22026dec3bd117136ee13382a49b7308441c64db790c61e826dac8150edd36ce02681529b5319146d48d2e9b63145c3084daf9b5622fa6d6cae3102e2b6a6d5ccbf151536a650a88b9126a2a4a6d3c2fb00ed36964258da3890223f26d0c71f04aa1e8a6cfc3e31191367649c8a190c45366e42e88809b33365431d4d97890212aa6cac6df19b936465478a1c9ad72aa450c4d2d8ce6233a67ac61919bb120447f4cd198de2912663ccc715bd015e0848056998f32b456d4caf912e2ace1238d2c93b32a644ec492d88d611a4496412d8cca182a02bc057198e2b9c1e7812d147300a4013834d19a1249e12387cf00b31cd4414877080af03fc0968cc715ce2b0c0828059124e0f0c5698027004a28e44578adf1ad604fc0ee812d198e2b9c1e18acb020a015c55988bb152224cc4cf8cf519ba32bc4a64d3587b234da51ccac300b228e2679c3d919d528e60128027198e2b9c1e1812d15a603fc0828927159635ac09f81dd00ae2acc45d8a8b152224bc4998a0f133e33d447e88ff0b4a07944c1891d14721bbc6418cf299eb00a401284750746122c563844d09a2133c19683d91a6924b64208076924f0f0c569892d115e2b7c2408ad3004e009445d8cdd15162a4c4a9892f126a249c5078973147a23f447f813f10ae1b7c0ee86ef19062b3c328871a99e324dc54a4cb1952e28e2496c3c311762a2c4978a0f151224e44e08ad3090233d46788891159e320c4964059958601646584d5786be11341c64cb192322b2a4abc3d9068e132a02cccc7020a04b407f8059121a2baa02ccae707862b4c015802711762a245458939125e270450780590ca22b3c2fc8c83112224b65598aab090223f447f83a50b4a1bbc18988cd9482016e044892d12ad0166012802715ce0f0c45d8a93126a25cc09f81dd151624bc54e8a0f15a6016c02c848111fa23fc46686df0b4a225c4578adf19ba21344a68953123a249c5338a3d0dde320c5678d570e2a32c4353882511c523364668cf2998f04246634d65886610026a2c8a5101533be2e98d44998f2b4c32f8ad31226356a5fec34d06f5233601580271ac904b60848ad3025a)) (q (ReplayFast.packedGroup 6 0x23fa72bc01d02f2395a62ccc590fe53afe2df8e889d7710cc4734e7984be0ea2684c7c10f9a2d3c3908b4a8e033424380808f01161af437f4d098e021c0c73c8ebb16ae22b46844ebb8e063aec5ad87010dbe1a9c75f892e9cf31c0c75d8b5b0e021b7c35383af1d8a2d5c497c0ab1cf21eb445c8a8b125e2a7447d88e3109620544434ec5915a19544628ec50f962d2a762ccdd1d8a2cec1ee8b329d8b0d341d780ab015223fc66e8475167613441f38425165e239c1178aa719b60dda761c35f08393b0605387ad0f6a153c28b8b4a9d7f02a405383af076e0f0c5998b2b0cae03d40aa4ebd814e3a52606cc0d11713aee36887009d730d341bb4eb782ae1a1a73ec51d1cf93abe0688eae9d6b0fd41c84eb381ea2caa758c3ef01ea0fd2757c4fb0c193ab61178c6c9d57198c6cf4ea79a72107274ec7d51a0b22b46824d5b883a2cda498c8150eb523b606e837a8e0324c4380870311da356c5ab4e99869a33e612f88930f1633e453e4a55951e271249cca8f14a923b649886f1168e2cfc2dc86df0d4e3a745998d9516760edc1a68ea7151224e45158a7b0d0a224c4768b531d2f1fa447d48ed92621bc45a387030e023a5c59f86df0d4e02ac05488d11d3223b469c84d09d4f1a9c59f89310de22d1c2dc8e9d16661c046ca8b3b076e3a945958ea711713aa64498a7b127226d4522837b0be21d7a753c0a70f5a15342998633169e37643d98b2e9d4b192c06e8ccd999a17da706c64b01ba383445e4e998b721b7c7518aa91d313a8e5158a7b0d0a224c47d85510e3e1fa4750c84b10122d4a74ec7031d3a3a5a74fc47b11fd3a7636f80ab0152337447f8b3b08ea118c2684e9995123a645448a0d0152029c45c87ad0a9a153c31984fb029a03442fd4e9b8c960f5445d4e999176192c5954e97926201a403286f10db924c638089309d27288452189c88e8b006c00e87449d1b286c54f8a7c9267054c5954931967e2d0c4998b5712621b7c3538e8d16563a4c5a186451ccd3a4e32285b71d0b3a145444e8d8c8a16dc05480a702a605341d780d11ce628345078939125e28645458623117a14743d6854c92671c0c59f80a7126202a44998153165623245a186470b6e1b7c353808f0116226c37f8e890d8228645ad8939141a2a6c7398e8d1d231094473493392622d0c59f86df0d4e02a4053808f15e6019455c870312663a44595814d01fa007474988c5115614ec2a64e93814e023c579806915721f4428d87c50a76151a748c933166616dc32380dd1d0e39ca49ac22f06fd24ce1d785b707c60f841ee8b2b165e2cec08486470c4a286450f8a21127224cc49a8a0d14ae272474888c511562d3c12f848107553a463d680a70fa21f145a58b4f0e42097c2fa878f09f630de28e8546926303fc59f8b430b6e1b7c35380a9014e3a4c5998c3716ae19143128e911432034406e893916562a244988154986f2cfc35386df1d262ccc07f8b430b6e3a5c595864701ba30da74bcb3301fe2cfc5a185b70152029c0458af300d22ae408f834d003a030c0aa83af07d22cec72189c9126a2884315851d0a9a1f4428d85469d2702a4053808b15e63a4c74b8b57023a0f8c0aa4e9781fe2d0c2db80a9014e022c57986450c4a286449c8a0d151217d427d811d02aa0ebc45e8e958f5a153a749c08b15e6030c08f4e918b6e30da747cd6b15113a3606880dd071e2cca745c76f16953a2608486249d0f2834742c109127228643124e7b9cf60de2741c84b110939e60558e789d031a9c38c4e7f8b6e17d273ec84b0f1139ee6b589b49cf333c44444e778bb605ea73ac671165539ce2db85f69b87370c3ae4e71989e1d72604c893181222f2737c8d30d8223ca736c7ad0a9139ae23d88fc9cd3337459d4e67878622ea72bc5770d4927a6667837e926f24dc4f44e5184be1e2a726cd8311d1051e0a38e4b8cde2d5a720ca471c8d38f624083a498170d541d34a47981629220a3c643028e24bc5458a4698bf1ebc45b4a478446291c48e8b2e948f02ac05388b70f5a0aa4498c3af117524763da88b69237042423b83a6828f19940a3478d8152023c045890d11de1c6446986fe828f19bc5ab8e610f1a2cbc3da822f1666089c1168a9d14fa291c507822316a61c8c321806515722cfc2db8e591c7a051c7268391071a034421285f70ce22cac07d83d7015a22f47208a8d15262d6c498893508c627944b98e571675051e5a98a0f14fa2a743c68b2f045a089c1178b330cde39845238b570f6a2cfc72c87230b6e38f4111864315de2ad404f808f00d2019455c8e4116b6051c5958e510d4e392c1c98c5f01f613fc00e80ad018e03140068577123624744a080630d5a2d1c46986a29ca3396472885f709fe3912725cb530446283c5238a9d0f1a2cbc1168227045e2ccc3378b570f6a39843918a7d167e16dc71e8e59075e39045ad8459166e224c1ae8463167610940a38b2b0c8622f4549893512e62a3449889e50156023c0468e570eb620544868e4b110e1f044354e57844e08b45778ab5013e13fc2f9800d123624744a0806303c2395a720c643167e39642db872315de2ad404f80651572205c3ad84ff0ce22cac72285f70d6a018c4a0891d1236003405680fb072610947234147828e39041c94e65890212b2731c90d11ed398632c8b429cbf097c3c74e5d8b76) (ReplayFast.packedGroup 6 0x3db45e589191eee2d941e188b915162a7c54e892f179a0d1c3ec84cd084a392672488e4925f235422984cf125e072408c4f7792322b4402683470fb2133415482a7089a113c1088250925f0d9c4974f758b6a3dce36f86369ee314ac31b4f6f84aa0a7a7b6ccfd17813dae0fa8f5a9ed301340fb867102a53d9e5e58bc10c8619245b28dd9809a37627b2c44d08a203f27b1c5bf17853d8648c88889ebf20544424f5d905a20227adcd0311153d6628a876e9eaf108c20d819d1855340e41f8d0293f32a5c4fc4f558eba1d8c39285029ea7235c4054f5186aa122c2004f4f8b9a1b1c4798df909371a6c17f819d18a201da24cc49b012e12627a6c4931e971bb447f4f49883a106446c8323059d3d1e62683769e8b1b6c36c80769e871b5436b80769e8301cc03a846c9e7f1ebc45c8cb30f1d3cf61c8838d034e03ea79dcbab085a2eea79cc0330ee53cde1dc8f3586aa11dc1d24f3394fa224a798c25f18971ca46254f2f84761dc26bbc0431aed3cb601780330c193cae3e587769e530bdc2364f278b9619543054f23845e3c8c7564e8d8e421c8c5f64e3f9c7e3a347444f25952e2532791ccbb06ed3c8627785769e3f1e24668875a9e3b00bc0d38d869e37224c7468622925b2b744968b949d7b00bc019860e94232d3c77f8b5b1e222d5c5a589c507fa1a9c35e8b3f0b6e191478d87ad1282238c5508a8f14222a342fa88bb09f60f0c73a8ebc9e3722dc5458a9f153a238c3e0894094df2a5c5374f19869e0dda509c5f514261d7a78bcb531e2b205c4714f13902a238a61bc0a7186d3c4638080a90cde3b9a774ca8f1421394e3e2866f115631da524ca8f1491271677489c51ca62d5a77ec4811dd53bb62568d4d074d3ba638089c51dd22d5a775c34d1c0e0ec478749c596863bfc4e24ea18ca63bb26c9c6bd167d27164e287010152356e32c871a938b0ff42e98701138a22bc3868c12995f1af41fe49c5995e27142408eee9a931ca44268e50995f0ef477749c5938a03fc5a78b5b015602340458d4912322cec24e8caf15422a3c54688b911fa38143d687af10962d4c6c98b4a995f225444d889707fa1a9c47188e71a4a381c40a8425166e2ccc20e86931d4222e43d787b3169632bc5974d4987fa174c380870d0c7527165a78b5b07fa174c380808d01161a9c6a48919167612741de870d1e2218ec59b88db138a0ef47888b370156238c4738e07102a10945998efd1ab60eac4e08aa9151222e447e87ad1d05356e5a780ab014e095412f8b2f07be1f641534d499232356c3218b5b07fa023404586a7167612741de86bd167e192c5958f11166e3bac21288e7138b2a8454789c5151a35241d54f119a4a0d54787caa114aa0e9a775c3bd112a226c44b83fd0152029c0328ab90d4e107434981791d4222e43d687af0f6615345a58b2f0c6a3bac07e814c9ab7225444d889716b60ff4046808b0d4e246459d849d077a22ec5458ea1153e1a4c54e88e71a4a10946ad4c79815602a41d783bd076e2cec599890f18f1396e1a683b71cb5272e4f589ca9e1b383c47e4f0b88ea1342784c80708453c1e123829e9e0b122c1d34f0381ba17f2780c84b10153b8e54f8ee292670ebc1e189329dff1b041fe4efd81162bcc768c119019624be064841c87fb1c04054806500d224bc1fe8ed10db90ff636883fc9df718140a64ef98c461e2477bcc47143d3bd60538af3011e15342a785090a7538be7178b4e9aeb22ac6ba4ef38f8a232a1fec92f0e0202a438d8a1d07f93b56371862a943b24644898b3b077a2d5a1fec701125e02a438d891316ae0ff43d6892f01522d1c5ad8ed51696029c3538ebd0f5e18145a7854d0a3a14cc5a186e30b7e25044718aa1151e2874311862b0c9203fc0a68b2a928302ac40a8817110a21745a943fd8e0224bc054871b168e2d6c76a8b4b0d4e25045a1891316ae22e45458a9f12322a7459d88e311ce349440a8817084a2cdc1fe88d916a525062e58701125e02a438d89411de3244c5ab4c3384d21e8a4a0c701125e3b545a58b5b0d4e02a438d8b4715de027c55a88b915162a7c48c8a9d1676381c47188e71a4a2ccc4118821102e110459b806316a60d7c4a088d9152e12044a688fd11fe1694374808910b22d3c4578c329ddf246459d4ea189022a2c54f8a9d11c6381447e88151d413bb62e588af18253bae05580a7048e1dc415482a3102a09544718aa114aa38a2774c0a91dcf244c38d4ee586be1cd446c88a89dab24bc76a806900ca1b743e68edc9dc72a7447143fd8dc616fc5458a89153e2aa451683fc9d473a3c45f43fd9d461a1c47f834b02ae11d41fe8d5a9dc302a438d4edf8a3a188a76ec517014e153a76dc15516553b6645b8ed79b5617d276ac92f0e0202a47684ed38f9a362a768c90d0e353b3e486888a9d9b172c31b492f925e3982660c733048e1ef43b94a15942a33041bc4ecb951622f2497c92f1c9532d674983a68bbb006c00f85dc925f2d1c371892e941f1f3444549798e461d724a8c9510111253e65a88b6925f2d1c2df870d0c862bbc04f86a71d8e22ec5458a89153e2aa45078a2d14fa2864342868711f623fc3118625062a168c0df84e1016e02244a78a9912f2280c7658b3f0da224bc5ad4ecb9ce617d40c2857f02be157c1fe87e911253b263db876e9d8f0f0c73a4ec58916))) (q (q (ReplayFast.packedGroup 6 0x257e54088928b93282c2e444eb93da13aa4aec9ef09d5083e4c5820e92b7263410749599312083a0e2c9810389065e4bf81968183256c060495592be03024a9c95d0181252e4ac80c081132554044494792a60222031c94b00c525164a280629257251c031400d92560032494c92900192496492800c9247248c0064c658e86236463249c1878627027abc8d91ead3c7e3908f1e9bd700646f54c45807631126b0c0a91ac138361e78e0c9caf176c72b4de5921e37926a2c8d91a893cfe3908f3e9f731cd47dc492d907624b26a9c7291aa53e5646a88f29a5b0fac6964d3386be34ca756c7b11d5937d639f8df49be324446f84a39876e28e2087c039021d0cd6052833498c31cec6304333814a0cca0f2c0a303c9078e05181e281c7009c0714233805208ca11ac0290469099601d82648a4b00f42924527807a149a282c02b0a0931a60158c688a0700ac2814049804a0122025c0250095038601380e0881f22842074cbd8fa232f27b6c3dd1aad3c861ec8f6c9bd300cc6f440cb8082032a64cc8af193114ee022853a81f300bc07c40fb805e03ea07ec02f01f90d26055834883f302a40fc404f807e013a62ac04518a904660208118823b010408e411b8082046a13ac04304e909be021826e823f010408f42538062094a139c04304e509de021827684e3010c1384c2591ae309228dc0330a3509460188250849b00c4126424f8062093a125c0310495384e0178f949bf7162c7904a19806637ea4e0c649021222ec5448aa9138228641d583a704aa224470987a89f7f19247444f83911e0d5c119875c9ecb1b8c4824c878a721eaa53eca9f14fa321a3c2c78508ea3d6e7cc88fc9c931bdc38d4d19905623c2546c8d508a6358426a4a638b6222224b9c3b518751e161a38784929b29e45314785929a11345c7844f167e2b44228807712323d6c7df87850f5a34645e583b71c922a844458a8f0b2616545468973117623ec26086430dbe1c5a4b9c9191eb63464269894d089a2e3c5e583b715a224647ad8fbf0f0a1eb47b281ef12e6318e29986590a8930167db88ba929b0d1c3c287ad1eb6246468c8f8307b22e3c1f28b65075e3f2c7df84d116162cfc5688c631bba07344a688af0a6630143204f8392323e0a7b3c6df0e2925ce5b28b0b023a25365e584a104f22cf45678b0917823d9c08488bb152623ec52186ed12e625347e7c49111f93dae02681549eb71e143d68b3f15a22f1c48c8f6b08a23f3c5e587af068e3d6c5e24fcf87ce1eb47b44f6b92322f1c3c287ad167e2b447e78bcb0f5e0d1c5e28f6b09a13f3e1f38f829b6f22bc6db4fcd8dc623ea6bcc8af1af13f2e1a387851f931eb47b04fc786ee26e654789b89f8b22bc4544fc38dc62f0a52fca9f14bd3efe1a38fbe9f8306642674d19915634627dfc78514af1eb452b4fbd85760caa7ddc5150eed3ee641988090b161dba7dbcf8b15153ed60e9841c9f6716fc5e04d6191e235844794fb1905a20bc03b4faf906e23c27d6c2c308353eae0c988e69e4b3c940444fa985e60b3a7d3c2e906ed3e9622288e69f470c5418983a49f43036422283789f3f064c1bc494980c628fc4a44f9d8dc63b462df8622985b352c45c492f874604e23c2c4a104f22cf45678b09125e0ebc1f383e507b22f2c5b28b8f069a1e143248109117a2a245498aa9148627044b983a70922124c4a68f9911f52a761a38a5790963d824a6c6eb0112254c4a68a73152e261c49d804b027604f406c81e48f0b2b445858bc10f0a2f1c3e48533180a22bc7cc86591a2e18da3c2cbc11f3224bc1d783e717960f9448c8785112a0d1c3ec88b915162a4454f8a79153a295c72484d1161607bc0fa88fb0dbe3b44616478597823e6449783af07ce2f2c1ec8b8f12320d1c3ec834d0cb21e127cdc3a311f91e163c2888a9f1b07d42684785902a22e47c68a8b15222a7c53c8a9d14fa295c3c2842508a623945e64785967e2b44268878503ea1e246818f758e422f123c2c51d0f0a224c7ba88fa9f1b345c7c64f9990963e5e1a387d91ec1247e48f800c9f1b2a2455489c1152229e452b83a90f2203fc28e863e9a8b351420d49f5950e27d27b7c307060a0e924dbc2c9083524be48c892f1f2e2d940848f99179619241e188bd15162a7c4db8a89155227045498a4312e60d1c7b749f3953227ca7b7c4cd09a6109422681dd171e3e341a683771ede0ea27ccc9190fb63da633788ce9ecb01347b28f689a5b1f6c6964f6f84463dba7cbcf69123201345688f658ce207dc0aa8f65099d3e56062819b01f93e4e026814a8437086c10c841a9f230b3c20d4f8f82122d927c6c047009a2d9408483c302793e2e54f8a9d11c93d960618f649f130bbc20d4c05915e228c6018c049f0f1f2429986611f0b01342a64f83868e13327c0c2610e5a1e2a7bfc89f112a18ea616cad1161619646168b3f083610747be88990c7214742978789013a1ca41648bc89efb33bc31d85d702f924be5e0892f16ca24646718bcb078622e454583470fb22a7c2668a9d1c9310942298e4917993dee42688fa9ef30b2c20d4c2d913630b268dc8990c7130b64538d1b185924be7b48bc101fe24bc3e98f6d171e0d3465e8bcb12320edc45c8a8b15122a7c55489b713820ea412a8347099a0a84212822306ed3dde285876e9edb091c6ab492f9616) (ReplayFast.packedGroup 6 0x3c6482590e1844a308286fc5110c0d1726003800b0b91437606b837ca1b71fac15a50d981be0df286bc0d702c143562de80d70bed434e3758624993f1bac64f50d18dd635ba27ecf2509fa303a867c723173143364258c16a197036c09f50c991a623cc4788847185d431e3e08d78a18b02bc1d344fd9c4a13f448f50c39406303a860c7270e4a247a85fc5bb0b7a247a85ec7350ee142ee10c82cca173270c1d388ff19ef03fc67b50b781be035c7128945184e24fc12c8049051542d64bf8a450eb942ce33085330c7942c605080a5051d42be18483130511137e26f89eea15b22ec5458cbf199a17f483685011c4942ae2de80d7199913f62dd84fd0be940761d38fa3203a043a854c6610c75429e41d8adca14b1c8c5ea50a391a61b346f050a18b761cbc4c0509f9ae20de284ec74305823d4a84dc5b70c4942662db8980a12f0d3c218909581be0de2849c1cd09a1424600c80150085423e0588160a11b1ccc4149086a117145c30750898e66421e3db8770a0c708bc3908ead10b2418a4dfc22f0f6a26fc78c5085845e1d8a69ec30f1a79126e46988f311de126c34f50839d3e2ec2840c5a91bf53d3e46986c711e623bc17f85cd1d7a3d3c84081a700ee314435180c51fc542062e686c70cd6182a83fc7bb1bcd41f642e87a0a0f7215447e507989f617e283bc3cd20970d3c825507586f641ce44685eb0ebd41c6108826ea0df340457d5047915a197c823506d8b7616f4613506b976e1ee45dc4c6b8dbe03fc63550699d3e2e32833d013117141962e38922a0c71d7c607858712414186413806314d9417e24788fea0bb195445688c4a0b72d3458c89429d5f08bc6b18d690ebe3abc1bd5059909a305a82bc72f20ab17144f7505384ba096460850518e6a20a4769504f8ee61dbc17e824aa09b0f3445c504b885e41261158376a08f1f4446250458b8e17140ad8c10a087157c5008e24a0830f3445d4d9d9b3a2a2281fc9d1145e37f41ff503d978e3dec5e4503b8916404281cc7cb0ee140de2458c38a06b0fa4467503392ca25ea818c9ff0a4d40be3998d8aa05b123c2468942a0570574610502992ca2512813c5891c492d1e5a38019002a005c51850258a0a00344fb5023869e27ba80bd01702bd408627f8526a03f234447788f308ce20da80ec96b12a1406e01e859b0a4e00344ff50198a0217d280bcd3b181d405680a83d307922dd280acb79079a2e32809c3c1076e2dd257dc42715f540461aa83a4a01f0af4407500d8b5a1532805cfeb09ea18f2804c477085a12aa803c2cb1ead40166888e46a00703dc230838ea00304243144fff87860f045ae4ffd83a605f27fdcd0300ee14643ba4ff986460c9c1104ff784da1eaa7facec517593fce1658fb110153fc67d888089fdf026c2d4881315e20b327f6c7c10f413fae02280410c7904760eb811c9fd316a42bd4fe78b5a14ea716c7291c593f967628fdc9fc7074c0bd4fe19d1a3f7e40b875a9fbb33745cf4fdb94f6290c7ecc7230eb53ce60188f389faf2ea41aa848b07fd3f56018802f07213f4e3a1836111513f46439887910113f2e2e7874111513e0e28985469e6714242a34f2383ae047a72bc73d0f41085e1b088a9042e0e326f7c38f072a0d841264deb87720eec5ae4de582122da2699c60d0352181a593c3630ba222a2591c2ed10152c0e00d836316052c7e6c288e4963701cc0bd4b17806200bc1ca4b13808a010c3d54b0f8e42097c4f7878f1617187c1d44aed84262bb2583c22f18e52c0e0778aff87220e3c17d824c95f70d3c1e2822f06ed2bde3358af38fa2232a578c80905e6204a576c2ef04952ac61168c6c955b0d347c14a8d921e2a32554c7b11e452a7e39e8dea953324446f74a9791b6395a547c8d31bc9008656a8020950b2b445424a83959a2a0a540caed150129fe5748a7e94f72b9453d4a79958a29e2539cabd14e529a65708a6894872b745214a3f958228fa519cac9146528c656c8a30950f2354699409d95720272516cab9145928ae55b8a2a807f00b401f4035955e00d24efc02313bd013e016804e80930284024404b8142012a024c0370091012e01b804a813b2ac404e40198032027200bc0170139005600a809c80432c3c0104a8596160082541cb0700412a06593802094ff2c8c0104a7b963e008253ccaff004129ce57b802094d32c6c0104a43962e008251fcafb004128ce581802094632c4c0104a2d95e60082515caf10041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d401049df955a008204ac09500410106020802080c7277c031400d93be0032044ca3f011124a651f8928940f28fc503494794e6251a495ca7312552496539892492472a1c4914a27950e289a4c9ca87132525ae543896a92cb2a1c4b2493f950e24fa510ca9914d1282e54c8a3294072a6450149a5953226924c8ca991321258e54c896293472a5c4d14995952e26524c0ca8f130127be54f8f32841f2a7c10740c1953e03024f6ca9f1459273e54f89ce92ff2aa44bf4959955225624a5caa9129527ae5548a2a92b727ac4ad41c593d607120cbc9eb032d25564f5895493ab27ac4ea497593d625d24aeca4312b9254e5218952931b290c518498b94862882275ca7909d5224e542889293132a0c449498194fe224a4bfca7b1125)) (q (ReplayFast.packedGroup 6 0x20a43ba527d80260044007835f162e118c54092771142229c03586ab14621a7c0bd927b83de1c6293cc0130022003c45088a71a1e273c4738f510d4e055c75e869f15a21aac518527786be2b2493ac6df1d8949ce1af848b159149c63d0926f8f4e2194137526d8e4a1c9c61351d9845e4762935c89b122649a63ea9266963f2c7c1bc52678cde2312932c00f005e00b40aa815103da047a931c6e3146149866ba8ae09cf716dc32380dd1cf63a2292fcacd24bb1b8c66e525b99ba2b3292cca1b1d11495e12f8a3ea4ab0c544a15253a1aa08c411480df24a31404927c4ff184149364bf8a9aa4970da4479509b8b521a8a1b4c011001e118c22983689e9f2ae40098011001e04241d389c913163a2484d85bf150a3d3c518524987ae22ea8c7c651231d25e61188978906720d44198076a48f097c39583a90216248a922c0f5071d490e0398071109149062128392a47f189c77b878ea47b1f542a74da78a42148c6084a1788d211ac03b497591e223bc3b881ab1b4d12965068a17107225d41d384a5027148ee23b9231074d45ce2db864722e548e655088e4a46f20a444052358b6e191c06e8a150bf148ce276853aa46327bc4e1522f9096220a916c19f084148ae3238e16a4530e9c61acc351385489e20e82f1084548960e38714a4470c2c10282b2a4433b0c21083211f51487e1238770a43b10f41e2822f242d3c3e240834d1e1e305290dc44103c212c290cc3a723ea11fc7925217949226e490ac75d2427223c1bb5211839a07e2907c57f0a05466e8cd875aa08727b44f786870d1613a43f286e70b06410a906c72706a2260260fc229183d41f639d907ca417110c904c82311c9481e393835113dd481601e892123ed480e41c897f074e0e9439581012403041462251ff88661aac1bc8cc30bed47f61ed8d56a3f7073c08c51f98e7a1cfc53d51f78b42070c60751f5874e0c441d451f381a60d4c1bc4d298c1618340d58d28a3e31f4c026854aa3df1ed445c51ed8a26454a8f5c6a70dbe1c4a8f4c017003201028f3c6710cca2d928f2c1f702a9478e3738d6e937f0f344df51e190ba1e8a8efcbe51ef62f9a8eec02f006618428edc7b3117147661bd8cbb2201475e3e08880a3ab146476451d38dce23ea8e8c6e317a136364bf8d8ca39f16e434351cd951622e28e5c345110d472644f91c7921a23ca8e2c64b01ba3854626cc4d06f1470e322909aa38307fc16d82b4a1af0df486b8404a37f080c11a51bd8c8a16dc3128e8f1175437686e8c0ea377037409d51b9837a0c3c60751b393a246ca8dbc72b130146d61028288a3670ffc3f188fca36319c45b851af8d4e3aea8d6ca9b13d61a128d5c9d5154d46a65258988a34f1c8c4c04e03878e380a8d2c5b716f5467e8cf8c0ea347173435e860aa3430704466c8cd0ddd467e860897e992f22ac64b519d909a23f28c0c6d711e5407e48b88d1230220c478888ee9be3407c36b8df0a33730f44af5199806e00ec58a8d1d845e0a2a422c8451a39465e858822f1691377e8c08bdf15ca377a8cac1a10e3946068c08735106200c40198774a32343044f74ee1a3223b828c9c02f00662b443688610a32302a4380871ca31f172c305518d8e4625fa6f8d01f1f5e11947a149538b720d3c06b815d12a52b666f8800f15b21b042e9918519f607bc0bd4faf91a23eba8c5c03d0072189a8c4c93b0091377e4698ddea30f0124147828b060a0cd28c2c6c10de21c5a8c1c68d0d0a05740ac86a9184143661a7843121b146064688c9508ce2a628bfc89f0c1545f60f784d0a2f71aa42fa5179879a0f145de517797723a845d9517595f62f6a8b9c0dd0bf145c6332916f8d7a17345fd4c138cb2304a8b6c789111a188a8b5c43711cd45a61848313051944763998ce72239459e17488e4a2cb0a3414582e10669458e40f88e4a2c30d74200515f8f721dc28aec25f2021456e39682590f15456644b82c1101540be3dd902e9ba319ac3e885171ba21dca8abc93f128945562dc85f4a2a7172c8a8c6530c0d453e057810ea29b0c1c146514b8b9a1b1c305511b91a2446a891d12303c543ae10690eaa29326e41bc50dd845e437486051479a1e270a8a2cd851d75450e1e58e02a28336141bc4ef391563bca89fc5b70c4544f63e28d789de719d4779513b9d3e2efa825c3cb1c66412c49051399fc61a8a89bc5a70aed4496892869aa26b20a43b7513392ca038a898c7b70e6620ec3b8512f97e61c8c5f4512d81fe3262895cc1b117144a63a188a889cb139429351278e664472892c1d30d45448e4a38986a243066c06280f8a23f1ecc12f88b91836404288cc34f223144763dd8d789a7b0d3c1bc840107fe035c0de8d3ca23720c447a511988623e7a88bc589124142ce45790b2a22b08941bd4e33869e10c47195113886a239416f83fea223123c2468c0ea21f208c5584f0586aa3c12886c3ff08060d740b04c1d8f66097c60e88b8a2172ccc00a8019002e29e2884ca8b139e100433d88fea20f145c6f351058b961832881c1b9016e0582880c7210f621d7a87fcd3b02c143f64dc89d0a1f71adc4958a34a1f3005c51f50f78442025c13a50f5802e29fa879ca4711c943c605785c30c4943be1a2888aa1db21345f750eb8fce0ad202bc027004a015c09d50e98a2e1dda873c5170c1943963e68770a1c7) (ReplayFast.packedGroup 6 0x1dd456e85eb15820f641f28a7914e6482c06e8fa106f64a0c11486b3215917ae56e80130022003c9358a7f075e22ec5448839151635a465f8d6306961ed47ed87dd0bd625fc72e874d250230123a6c6b50d661c9c39283af06962adc557802311c2208c3a7874d1c4a0ddc2fc8c27158a03541ed8abc9cbb343c78088e28bd7004c008800f24d629fc3da88bb151220e45458d691a1e32fc6b1834b156e2abc011928711c6239c41188211cba1d642f5837b158a0d7c5648437091642b412b90109cbb223455b8aaf004617f43af81911cb94a1e4468ab7155e008c35986b50bce1d6c3af88231cbb089c72e4fdb95ba343c6b180130022003c57288170e46238c7ed85e713dd01b60098011001e49ac53f83af11762a446238a8b0696229455b8aaf0066008c018806d15ba1dcc41487ad0f9e1edc5728a3f14d238b4394884d0f12097412c89ef11fa23ec85f91f680db004c008800f24d629fc54083af102a301445d8a8b1a1e238c0ca86b3151220e46b48cbf1ac60d2c036806f0e8e21243ee9283147e1ed49405283875e2adc55780130022008c00783d907ca29e4539920b01ba38941bd822920da25fc3a885f8a5030654359834b156e008c9318ac506be2b2421a8ec50916305c49085a520223e8c538825f10b5498e842822f249717cc1bd4eed86d22284925436986d2104e0098011001e49ac53f88a7006600bc01686430c1a2b443258645157a00842a381f7029a0dd6319871a86d31a9c0098011001e052c1d7834b156e2abc035802300de2c5c5458a891ac632fc6878d6908262b447768add06d22a0436e88e311ce0bac40b882114f63c042db80210de2498c94087590bfa06441ba8e25158a41b41ec8227147d4a060078013002216dc010814b075e226c1a588a720e60dec32c8ac50e3618ec1ed81ef0195498e0098011001e49ac53f88a50f5e2b84847c85d218d3c0665f89ef0e9a17d21b4c14b075e2c5c544841315a222841b486a7075e004c008800f162e2a2c6878eed15ba2a241a5882b15ca1c8c4bf85b90d8228c2776c8a50066004c008800f00621dd440a883b11c62a0258bc0130022003c93588bb14fd104e0098011001e104c776436986d223c2209c8a71e5a1a9c0098011001e49ac53f814b075e2294019803111762a2c68788e3102a1dd456e881714f62c5c780841311f53c064f588a71e5a2284452884b11f220242a886a70026004400786510d7a2b5451885bf0d092c5e4538f2d0026004400788ff0827194435e926315a9052e0098011001e49ac53f88a1114e2294019802f00622c5c53c814b150a3cb430786430d4e423c541928125062a0445b8a8b1a1e238c4738ebb102a1094519877515ba205c53d928708ea104c78088fca50f1c3c26752838022004c007814b24f22a12847c0130022003c9358a7f006600bc453860f0d4e3cb432183c911762a2c6878e071ddb49e4540414b80260044007926b14fe3bb458b8a7902960f3456087d924f9052e0a587d90022003c0098b1714f24a0c5458d691a1e0d2c4528033006228fc847842506ee08bc56e8775102a20ec4728a80a11f3bb4008800f00262c5c53c928125062a2c5488d23029628fc84784cd08ea2a2441c834b074a097c3e08ae0a11f35a46b1834b114a2abc019802300620cb443d877515ba08bc1bd828f01ba035c83989ef218224f4024414b8022003c0098b1714f23bb49418a8b1ad20d2c452802f005a3ce456e927d147e08bc1bb837b084a037455e81f7099e05540a5908f0cba047a942c1f709a949f6016803124f94a060098011001e49ac53f88a5005a00c43d68f3915ba1ed4940528380260044007926b14fe00cc0169283117622e43218e94a507004c008800f24d60edc53f4eed80260044007926b14fe2c5c53c88a1006600b456683c91dda109421e8a8111e220ac41d8ae515ba4a0c45d88b90c8619143d687af0042152c2998ae0a50712040098011001e1c8c1a588a5151627bc2db88fd1c0a008442590c715c149ce3da822f1ce222e2776c0130022003c58b8a791dda2b32847c02f005a07b40ea814a9ddb004c008800f24d629fc1e4834b238a2af40098011001e49ac53f834b005e00b42408eed0c8622ec5448a95107224dc1d384ad01fe07740a54eed805e00b47764b1780260044007926b14fe0d2c036806b005e00b41af8b1715921094939908f159a11bc7f283bd24f22b4494186430c962af4776c15502a2077407f8eeca507004c008800f24d629fc1de834b156e2abc01188bb15162a2454a8cbf139e20e449b8f5107fe23f469f9011074e12b425581bd061e081405b818305b2303c49084fd1a761aa48815279914e49de019802f0da2183a847d27700260044007926b14fe2c5c212835f1592229c016803108c62a0493c8a8b211e2a147968643117622dc1e087ad25032b0493ec3470551423e0098011001e49ac53f927306be2b2458b84631502109469f8ec511fa0d2c55b8aaf00d601bc2ef927d0d4e1b74473867715422a6c77489cd1ea20ffc0de830f181e251c69d8a3d0dde19147398185211d49f60098011001e49cc1af8ac9162e118c540842524ee34fc76288fd11420d2c45388a5156e2abc0198023006249f44738a9b139a3d441ff8157037a0c3c34f8c0f146205742dc897f21821fac56e8a7b24ff)))) (q (q (q (ReplayFast.packedGroup 6 0x3c0098011150a19a48c94369802600440078a7f1502122c1aa83c306d22a148c986d10ca23af456a85b50b9a042451883a70dc627244c58fbe86d3003c0088013150229fc1e1929914f2122c1aa80330062192c06e8ca7074a3d3c56e883b21120da43bb4f4f805a00c412a8f4f06f635a454588bd0f5a1ed49534f4f84aa00b4018822f15820d1c71b41b9801e0044009806f03722a026fbc5cb1e5906e6008800f00264a6453c890b1592122c1aa92b3024e06e47a7865b0ce637dc56a8a731462042406e8e6f074e109461a4f4f8022003c009929914f24acc4858ad914e6325c4f789c3074e0e9407f810904aa008445688c907ce28fc63a825f14d1325e008800f0026242c64b8a7b203e2b743909260992f1c8c3948add192e2b826fbcac909160d540098011001e190c32d867315aa29cc3718f4e95b30fa48f241b9824e242c0098011001e16dc2dc80211462196c3788ad8824f004c008800f150a199c8c9406f9592049c562806f25262ba2037c127158a4a5446f848b06aa2adc557806f11762a2c5448d4b1a1e273c41c88fd1d8a34fc1d383a51f46070404489ab0371130641086b311c506e61aa848b222601b401780130022003c018839107260f642128a3f11ca0ffc12b91b3056901be0368033005e004c008800f006201bc54488b90f5a0e440dc83d9114628fc3b987b515b906e6321806d005e004c008800f00620e4479683db25362b42037c64309160d54036802f00260044007803110723b141d383a50dbe186407f802100de18ec457839114d20f6492b406f80da01ac017806f006237dc1c883932552130438b412789160d5455b8aaf00260044011800f08664acc9148a7f256e049c1bc89b5137220e44e68aa111fa3b1469f83a71f4610048898ebb11ca0704792858903123892093c43309160d5455b8aaf25723aec60b8aa1153629544e683a71d8a34fc20080af024e06e430c901ca573190c0098011001e1a9c2f791dd15094ade219848b06aa2adc5578023180a22ec5458d0f1ad2273c75d911311fa3b1469f91092232162469e90faa4534acc219848b06aa004c008800f256e196c333867315aa2b44539810901ba48a295bc91709164ad40098011001e0f9c1f48a730faa004c008800f147e245c959836b06aa00cc68588c515aa225c084904f074e2b744e18d69160d4ad63ea88cea3cb00bc01691e4a56700bc01683af076a0edc55e8ae90ce64792958c4db0ab947fe2dc91fea55f12d438b52ad821a1892955c92b13b6111a954c06d005e00c41c884c307254a9e560834705454a966f38ae0a54700cc01887ad0f5e4a863b98adca3ff03748ff529380da00bc0189292a53f22e494ec97f15114a6e3258a72a53301b40178031252f118c1c9529580da0ebc1db8fd515894a4e1ee8390a523113420d528f879e4712946c6e323854a2e0098011001e1a9c3608a310b7217da944c0ff005e00b40fb867102994a1e3228e72a50712bc0c684aaa4f349ac256818f031639ca935c195032239ca901c89b114e42a28dccadd214e1dd2856c91111e1149e26c85269ddb124c6074b17886630123a6c48115990da63e9925714d101b60098011001e01b41b4890d15011c36118843906ed0da603688a7006600bc0098011001e0da45428f2d0e1a183a1b4cb1706d22a5449b8a8910722a2c4e78d691a1e01b448c8acd0e9a004c008800f06962adc55780231dda28cc1af8a79087a381c60a8481074e0e941bb84ad031e1acc47e8d3f03660c4c17489429ddb2adc557802308f610b47358d25222634fc20083ff095a063c359892123712c5e036891924b50da60368919159a1d340098011001e49ac53f88bb11721eb41b4474d80260044007926b077a29fa2f5c4911f4623f20a5c2c9101501b62f5806d159a052c1d780130022003c4528ab70066008c018874d15162a445448d0f14be311c41c8eed162e2b743b987750f9e1edc40a8829107628fc5348ae5150238b4394884d0fe22394471843f11f6097465b88fd088216049024b1782960ebc0368acd00260044007874d151220e45458d0f0696229c55b8aaf006600bc58b8481074e42b41af8ac91fca305c69f81c11f46303c02d8a7724062a1430792790d4e34945405203875e20e47d183a5155e004c0088023001e480c51f825f04ae216c85f918ca4070ebc55b8aaf00260044011800f0f860f7c5348a7304c242fc90150ad80da052c93587d907dd2c5e009800f0022226c2f588a5029601b4566874d151220e458b87a314d22a5449b83af11420d2c016803109020e9c70283a514f6097c56082a3065a12bc2558425215a0f7c53c843d1a322a02856c1dd215a004c008800f14e60424940c659004142b607f80130022003c935889b114e00bc016814d14e60fc4084835f004218ec7edc6df1fc93ce60ee80ff005e00b4321812b029a2af258bc3af06962c5a776c0130022003c9358a7f11360d2c45287ad1e722b743d78ae10f462c5e12a8e3c8e9b17ac0a583af00260044007926b14fe229c4528033005e22e458b87ad0c863ce43068add15a21ebc3228ae1218e00822f5c06d082736945664369806600b4321854e80db104c0a583af00260044007926b14fe0d2c45388a5156e2abc019802300620da475e8ad11dda2a0445d8a8b151232fc6878d6900da) (ReplayFast.packedGroup 6 0x27455e802f005a004c008800f150210f464b8a150299325e1a6806f159a0ec407f8e42942b0774732490b806600b43ec854e894b027455e80130022003c2ef8669194e2a048ee86bd146216fc796809d157a184c93291dd0d4e01bc566843d069a0ec401780130022003c01884a515d2363c1bb83eb147e08bc6e88adc894b228c21e80330062381c55089b91a9626041bb88b90f5a1d2c950409d894a1a9c0078013002201bc56683b1069a027453f8c971502242c50a518589fe248a64bc00f002600440378acd0762027453f84a50d4e325c2138a3311aa10948e34e7b956e2abc67dc8ff1a7e233264bc34d0026004400791c5142b2a1433291dc937b247c8fb44a580260044007809d14fe01bc56683b1094a2b4406e864b137a28c42dc8ccc937b003c008801300de2b341d8834d013a29fc2528ad112162a04360864b01ba048403591c5199a109c2da85b7146600843788cfb02ee07e432c890d2309242e21e91c4894b004c008800f006600bc2528a310b9a1af430744a5894a1d36037925a894b004c008800f0dc600843288df6824f01bc3a6409d869a01bc56683b1013a2b54084890b1212049c06e8647094a39ec4f883790dbe1a9c4de8d5d0cde04e40ee8716894b027456a890b024e191c06e8109069a01bc56683b1125e1294945490b8cde01bc566800f0022004c540809d15aa042448586a71df927c606e8647142a385a485c06f159a10f404e8ad502120d341d88033005e184456880dd06f226d441c8e42813b196c6fb8ad112161a9c06e88ad069a01bc56683b1013a24bc1bc8d69090242e2497c0130022003c212843d084e2a0451989091f29027632d8df715a2242c456812100de0dac0098011001e174c51886ab013a2a02485c06f159a003c008801312162a0421e834d076203741bc89b91542381a485c65b115a0484037836b013b242446488c50fb60fb2037c0130022003c018806f013a2ba47b68a79069a24bc54088d508a6242c47986a72566049c7379257146229cc2dc80dd1d0e0084456865b1192325c1f3897f147e26d41bd822f13e13a1e2dc86471c2e1b8c743492f8022003c009809d15d224bc5428033005e199c48b860d15b322646ac492f813a2ba44978643256a2b543238ad8a56b1f549304ad995b22af2497c09d15d224bc56e8917006600c43e8866f24fb1dcc44b88c4925f0274574892f157a495e33a8ad898e3245495a492f8022003c009803100de02745748f6d14f212846388ae111564adc51f87c5125e205440b8a7b11b2217439d9257101524be1a683b501ba08bc1bd89b510724a544dc8aa1137a357455b8aaf004649f49058b1f11c6096c22286b3125624844c38c0f03ca24bc69f52b787ce1f1c93fc9171ed149f60098011001e26d44dc883915420ea447180ff02121aac0108a310cb633ba638cc7115820f9c3eb927c98e31c8406e8033005a08bc3d88c710a3a1f54337854a813b01bc036802f00620274562844d0725495e164885d04de1e8a04ec06f002600440079257147e027493f8adca54b109435388e6a533214c792527f806600c493f907f15c149fe1db927711722a44623803300260044007803104be38b453d873524fd49de01980310f5a1ecc95249f191aa429c478409d87ee004c008800f013a2a0446a845324ee275c11787b5076e0d3425088b915162a446b18d691a460dec1bb81910892018417182eb051e49cc842872513e224ec02480dd0a0549de007801100262a0411787b5076e0d34557802311722a2c6b4837b24ee2af494c92730e4e1c9461380d7194d4aa647d859f0d194a66007801100262a04856c815215949de1db834d045e1ed445c8a8b1ad20dec1bb8191151220e49538a9512ee004c008800f01ba034c542815f253216d493b409d845e1ed41db834d07ee2adc01188b915162a2454a8d631a1e35a441c920b06f60ddc22292631c4a25144bb89f5254e027406e80d302be4a64446875f09ba140a953c493074e4a6e0e088fea4c7208484283758b0a238a04ec3b7045e0d343da88b9151635a41bb844506f60fdc4bb809d06ea410e058815e86eb0edc45c8a8b1a1e482c011834d1ad20ddc2228ab711c620844a2896506f62af46b181f71232410c83983751e01410e55e8ab7006600bc00980110046003c54280e30cd202d48218a310d7a1734304409d957a0edc117834d0f6a22e45458d6906ee1114212837b1a1e482c54488391ac601b455b8aaf005e00b400980110046003c470927324c6421439187270e4a2a142c28a7b184e248446c80af074e47d423a8c0f083610742cc82c903ee19a404e81cf02994a661a68aaf004627bc9038725184e04040698954a52b124c08283a6a52722ec944ce8f0c4d4986019802d0cb2153a92bc033005a004401883470fb20a8c7b08549064e1e7c13b5229806600c43e78776a3cb262444989ef1496336c54585f906f61d5c45e51938da223ca80fc5cd0c1d3af6025813e86d311240dcc92b13b501be564806f03720da21bac033005e00b40098011001e190c322814d06ea00821b4c369157a004c008800f14fe2a0494c8a79076e329c0fb8911005e00b475e89cb152a3d3c010865d029a00cc016837586ea151a74ac033005a3a527a7c64511753af6008800f00264a6453c83b709160d5494483a6994f)) (q (ReplayFast.packedGroup 6 0x24dc5458cbf024e01bc56692792501390e1ac85bd13dd2b86009800f00222b240378acd024e31d453f82090c8622ec54a89371c3e12ac1968a8b1ac63b9c12a8e431c6e28fc13d825f0eba2b8439187c114f621746028a811056221275acc75041201ac562806f00da00bc018866d1d6938de01680311c6d3b9e0098011001e31d453f82090c862b2445d8a891072049c0358ac5202228cc6028ee69e5b004c008800f18ea29fc1048643159222ec54488391516343c093806b158a404451988e71dcf3cb45404e1f80d62b14036802f0062490263ac66f04112ba60ee8e1e841301ac562806d005e00c41c9842500de2b34240800f0022004c104835514663cb45408ac91e72239c5508aa71a9624dc63a88ff095a2ba436f81dd1dcd3ce60358ac500da00bc0188393084a01bc56686a71e722ba44898d950e253ce60078011002601ac562820906aa28cc7968a810d4e477456886b30d6a01bc566848115922adc557802318ea2a2c54a8d0f126e239447e8d3f11fe12b42558309036e0b944a14f2d80da00bc018845907253a565398e7b82120eaa6fbc4ff0be908260378acd09022b241044ad98c8e3a22564c06b158a01b41d78fd4841301ac562806f159a01b401780130022003c01882091386271c52a89cb1ac632fc62389e5152a31d4574839107260f841f18425147e29cc25684ab065e0cc40ef81e11592244c74a8d7514d237dc56e87211cf62b645424e7b956e2abc011878f0f16168c60789210a0244043ad82270b1242fc2fa81310bf537de01980310f9649f256ccad91e5931d6036802f006201ac562839100de2b340098011001e22ec45c8f3915820f7c53986491bed08260098011001e0e9c10489e51a9631d453f806b158a01b401780130022003c01883911cf62af41ef8a3f11723ce63da927715b939ee0378acd0026004400781091bef3a6c0108df7150931d61d28255074e03fc0358ac500da00bc0098011001e00c41c883e107c628fc539825f02122b8463a8020994f1aac4734209874a08245648ae8992f40a4070420991660e9c1d280ff00d62b140378acd00da00bc01680130022003c01883910726109425684ab03ba06cc79c8f6f1c86053445f8a7307ea2a2c084812304f232fc0108df715a2325c540928b1bee2b440098011001e329c51885b90411329e3788714992f39ec572c5b90d5617da564c06b158a01b401780130022003c018839107c228fc12f8ae1132f244c6ba495588724122485c43906ee0b8617084aa9193035c4aa474d8cae4412209c99304690fbe2d08788813b278c6878e0680d701bc566800f0022004c1f78a81087a027455e806b004219741a683b1156e2abc017802d0902104c1d380ff029a077425689e513720de447e8d3f254e02bc80e4413887a2adc5578023138629546878d6913ca3054703837721c212b447f88fd1a7e0ba42c4818f061206dc4a143ef87de1b7c3a643ef80de2b3404e8abd194e003c009801100d6008432e834d07620fbc44e88d511a2234c7bf8ac915ca28c407f85b924761c8c48543ef921a01bc5668481013a2af40078013002201ac010865d069a0ec4017802d07de225c45688af14fe29a495188b915122a5441c89371c0a0e9c53d80ff029a077425684251a310fbe0378acd0902027455e800f0026004403580210cba0d341d883ef01fe0e9c4e389cb188e2a5420986370a3a14cc53488c914fe22e43d69260919301b40098011001e23241f588c5115228fc3d6871f1cbd104e1a6806f159a0ec424083ef01fe0e9c4e58a951386104c0078013002201ac01088a30b6a18bc4f7890b0e422b843d087ad117244f4574490b806600c48dc43ef813a2af40078013002201ac010865d005e00b40a8800f00260044037809d157a01ac010865d06d63a7448583ee84132adc5578a8b151227bc41c88fd1a7e0e94953878312a20824497c99704c9104e0378412894b0ca424e406b925e004c008800f013a2af403586130ce649941f58a3f094a2b442db834d00de2b341d88481214e2a0447e8d3f1e9a437464b83a4a1bb2adc5578c0f144210f401189c31a1e35a44f78c1511ce0ddc3ef90dd05d21acc4124c9780260044007809d157a184c93283eb147e097c12b8ab7155e01bc56684811a7e3d340448a75181e23f421e834d076200bc0168023074e325c085814d123e077425689e52142216a8e3c9b914aa24dc1bb83a504f64382853c06f159a12040098011001e027455e806b0c2619cc93283eb147e129456885b7069a0ec401889091aea29a412f83a5138627bc38f872115ba429c81c492f80260044007809d157a01ac309867324ca0fac51f834d00de2b341d8847d065e096c1d28a5513ca438454091c714621b0449784aaa38f01bc92f50e1887a12aa84ac22b21c1399621d90949c870cb412a802d00621eb414182a31581285645d8d47095901ae04e8abd0ce2004c008800f14fe12945688645013a2af40378acd076200bc01688bb15122a5441c8937142a01ac64b814c80d701bc56680130022003c0ee8e2b146623540354e2b876211dc715406b83ba01bc56683b100d61094732406b813a2af40f6806d00d6003c8e38e430839471e037806d00d6003c24e83210842390e0be890d1cdd28560378acd07621294568864511762a5449b8a891072) (ReplayFast.packedGroup 6 0x290c3d685b90c96049c3918a12a20b003c54683d902fe243c2318091012628b488288f711e6361c41d88a111aa093424f839303421342882c00f145a3d0a86ec8f111aa127a0bfc00f151a28b4547890f08c602442598345099205fc46a8a871a863efe0cf817c82ff003c0488045007e28b40bf90dd1b0e20ec420887b1f7e06b407b851b0a9143760078a2d22092a360078a2d121e118c0488093151a0d1c1a290dd220b3d0c47b50dd801e361c41d824d1bde0e340d488a111e52a36007890f08c62a3424f84cc9e8f0edc1a68f4711713c1e1ec8f069f7f003c51686d71b0d37c645787aa983f003c6f849bd8a0213fc60f4207911e02cc47d88fd0f121e2c26c8207062226f26cdca8b152232fc6878c4711c6239c47e819105d617d42c3894914d6209472e888f073a1e2a093c00f008a00fc27d85470a92049c3ec8a3e824f003c521812714f219640108665150a16dc3378a7f012219c453980951456277c32183d70f6a22f45458a9115122a4c6b18cbf188e35ac7df84fb0a8237a428d85930bf239fc039857d01aa036c6cd87250eb61d7c1748e251256280451a90dd15021ae4486867711ee118c37f81f90e31437600787250b6e010c02286ab102e29ec4ae8a6920931cec42e87a49f7f003c32c80210cde29fc321867114e60f5c3328a8514861ed445e8a891ad62a446238a8b197e358c5498279024e29e42db8045007e28ac4ef8fbf0bf239fc06880d501b641246cd87250eb61d7c1748e251256280451a90dd0d56205c8538a6912bb323c290856112b9437600788150d4e02545168a810d7219dc48688ef11ee234450b857b0b2d41260078a2d0afa162435986a90ec62a045188223142e0e54737891107e9366e01a8a2b13be3ce43af876322021c9c53489231b3625127eac7211e72308483f8fd49f7f19945428a4309fe140432c80210cde29fc321867114e60f5c3da88bd151235ac5488c471a462a2c65f8d630b6e00d451589df1f7e17dc06a80db1e724374534872120fe412286ec00f008a00fc853c7c10a91366e40a882310362a0453d890d0f82366a824c0db01aa13fc28085b7006a28ac4ef8721191e4124610cc6d15623082824c7591faa409e08386ed0c493f568298c0f05120b944904fbf8cca2a1452184ff0a021964010866f14fe190c3388a7307ae1ed445e8a931aba2a246b58a91188e348c5458d630b6e00d451589df0be63efc3e08a690e42323c8139049102a1d6483f8c0f1faa09648ad828910960cb417288871242243435a8a809fab1a9c01a8a2b13be3f5448f882302062a044868ae8a0ff0974857878aa093409c3908c8f006a28ac4ef8c6d1562089c7ea8c0f04ba40a642c878aa04f041c31281b702712ba63128ae902713f5648f89210206063c09c4ab984f60a143c7878b027e04ec18481b3157137c64888df09f7f003c022803f0a913ce61168c21844e3082093c6590042199454285b70cde29fc3388a73006a28ac4ef8643079e03740938a3f117633345458d63197e35a42fc84fb0b0a3f5479c8fbf14853f560078045007e39b27dfc64313be28ac3388a730cde29fc32c80210cca2a140938a3f0e8e0d342db80dd079e333445d8a8b197e17e42c28d69238a0dec935822b00c627dc26f85049e7316dc2fc822f1e5a13fc1bd837f111e0d4c935875d12460bac4a24127824e19c45398665150a19bc53f86590042190c1e78ccb001e03742db8045007e32fc2fc84fb0a91049e3388a730cca2a143378a7f079e196401086430f5a1f4c3e488bd148629a45458721069a049a796c22906a20dea773c109027135d63378d749b5736ac2fc4eb58cde31c274ac7d7119d38de8a28c729c3f236439d8869029531d63718e9e95c3208c56ec43f11c92b563da88be95a335ac1044acd887208c41bf4ac98d4e381a562c13d050212ba0cbc1e101b6065a554c34f15512b0622086b111cd2af637488fe9573040c6d340d9888a03641bf42098b7e082255bc32d11092abe19684aa925b212c7a94305890a250a104c6e30c49049e2db89ee80df16dc313406d8d3616c4404406b836a06dc47f403391ca00c668789e2805f07dc265402d86a627ba011c6a711c5004618880108027081c0fe837680230c14255400f80da2ae401780130022003c018806b158a2b24104864318ea29fc0168add072610940118ac1245220544968c051501008e009800f002200cc534806b158a01b40178031005a2b741c98425024e31d453f82090c862b240378acd156e2abc0119277117e2a445448a95188e20e449b84ab095a0cc4197825f074a223c1d5878f0f1606cc7968ee70b46063c2c48942806700b456e8033006241fa016c0130022003c63a8a7f024e08243218ac900d62b140378acd005a00c445d8a89152a20e449b8e1f09560cb48148ad5157a1f6471b82a904aa0f7c74a4abd80de2b345648127002600440078c7514fe082432188bb152a24dc70f84ad20522b5454488391faa12ac57082e51ad62a2c65f8a3f1d6a0cbc5688f391f7e19c455e4fbf8b6e049c0098011001e31d453f82090c862b240378acd156e2abc011810903be3efc1d586270b42095c792902709f940a632c82089fab049c0098011001e08245648359074e04040858abd0cc2008279cc0130022003c63a8a7f0412190c56488bb152a))) (q (q (ReplayFast.packedGroup 6 0x2d2c3ff873b25be2d4c0a388171b861c1c71147ff9db602ac5ab92e10c8638bc5a58b4f0dbe317c47d884b0f5e2a2c6b18d0f11fe35bc4268b530ffe1c1c44347ff88ea229444e871f15de027c55a88150ffe238c472875b0eba10940ca82e70b0a106c8168b369c5f1b7c47d87330e6a38ba972c5b90d562a2c68789ed11c64b8e34287e111f54b86054925b1b2a2cea96fc06700d21cec3998848a5bb343c96bc6ab11c53b6e3378edaa2df10941bf4edb92263b6a88ac86b1109437e01884ac9deb13c428d4edd82f21a8a76dc8971ab1196e32d8ee09d8327bc4e18c3a9b37086c1374a1d8d3e2d1a314c6130152022c0478a1d169e18a43228649167e2cac7708edb169628446cd87150f5a22d476086ff165e496c4868b3b16b6250476e8f230186468a76ec0a9014e0234045808f02a605341ef80d122160d3421e8b1e9db71eec76e4ca986a2445261bc5cf21bd24ce27d876e8f53225c3d44629943a2d3c3e08a1d126628446548b4b0c26029c034854d0a9e1474276851b186e22ec5458a891ad235ac3118629112203fc47f8edb20022caa76dc0a9014e0234045808f029a054c06880f522160dec1178481165e0f9459d4ca981523d9a61bc0a9014e022c1d783c3165605560a981550186047a499ca1d169e02a405387bb1dba15342a78b3f0a3a13ec2db89331436262c65f8a930bf222ec06883af07863b6a499c5b70152029c31186270dbe03fc38a86a70bea32fc545893311752ae61e18b2a943b029c61b8a1d151235ac55c92d719522cfc2db86230a3a1f342a64ca98ef2184c3e68ef49573184c054808b011e191459f8ab922dd287630980a90116023c6548645167e28748b7cb4b22de1bfc1fe87149953184c65488b6986f184c65480a9011a022c04786df0dc62d1c38a86bd167e191445b8c37151132a63bc80a7011e1eb490d4c3798de022c046808f0dc62d1c05486df0e2a1af459f85b70c8a1b045ad86a70dd61bb4577809f156a22dc76c8a8b09f632fc6878c370bee238c47381910b0e0bac4908c0f10b232a43c852d796962ae655c8ee09b37184c047808b01521c5437f8d9b0c8a192459f8b2b0b9a246496b8b3325b703d430552d79676023c04580a90e2a1bfc2e68a8b1ad2358c05580a707924b5c5ad914b0c0e034407484fb0a1228b496c8223045e2cbc3e4826905454b663af888f06f5366e30980a9014e022c45c88b7075e19143248b3f165605540a980e9023d2ae650e8919167624345ad8ab91516343c65f87af0ef2184c053809f156a023c35383fd11c6349435e8815102e2cdc59f8b5311b619142db85f70bea366c27d884b25ba151a55cc90d16b6434448c92d916662a5449b8a931aba2a446238a8b1ac62cec3098aef0152027c045808f0e2a1b7c37f88ff11f6121423d8483109621347928b3716a6236c3bc8613014e023c55c921b8a9a48cc2a74ab98f5e1c843bc86130e8e2bbc053809f156a023c03487d910f22cbc1e9910f25b64b742a384fb180e1d7c3ad851b104217343058e2501a203d4595921b0c922ae296ec53b09ea13cc40452db8f5e1c8411382590ebe3cfc27d8c36a5b3246496b890d16b54b5e5458d0f167602a470386a725ab365438a4a1d8f5e22e450e8ee0a5a70d1c4414b0b91222c2a968cd4917554b3e46c82cb10214b1e1c8838d034e4b1a966c35f071a4b2e22a845700ed4b261b0873907220e343b88773034e164c963c2ff00ed4b1644a889b083a108c0d582f100ed45b66378d6b22d94b0e1f083e3009d4b06174837100c638944f78a6d0e9e080c412872f184d4afe0278548a57b16540d58076a0cb171483252bb86be491295cc19902f94ade34d869d11b6071c0cc817aa56b218c37b85b2a56727b434291cf11fe167c0dd80b1030a0c544a38951181e25f449190c102be4a8e1ad89eea5434a2c46a86d71e86361c22d88f0a02f1a3434281bb0312405a945c8d511e623bc22e8d86906f234441b846b11e54a0652489b924261d7a93ec6650e2549de3e1926584d61e8a930c347111529964ea8a64a4bf23f469f806b0612303a92dc9190e39495e01580290ec5494e7218357124549060318a6d104948a63a79212a137173484d8df8a3d32cac00b8019002a29ca8eec34d07620e928aeca17074a0e9c12f810916d9285e5e9915d1745031e1c880c71e79003e0078a16a38b003c8f44845801e2112419c00f106525d600789749a53003c694449b801e126a864c00f2191424600790909ff7003c7fd4ff3801e3fca803c00f200d024e00780929fe3003c7f84091801e0242020c00f0081025600780948087003c0214feb801e3faa022c00f00892c4e0078b12a017003c8054d61801e35827a2c00f1e89340e0078d029e87003c7a14f57801e3d5a7d8c00f1f613cf60078f3c9bdb003c6f64d87801e361a68ac00f1a292a660078a989993003c6644a8f801e2a3a617c00f185d319e0078c6680ef003c03b4c2b801e30aa41bc00f106d46e60d5819f083d45169298e72a27b19945fd5105a53a22da86ec58b0ae9382670489e49f5f06740bd4a8d877a3822543c6d11427243447742d585de0b320bfc8a1071d049e00784630122024c516890f151e2a340bf8a3107ba0f6c53f8a73220a01c44218faf02fa23dc86e8a7b150e1a9c16a83010da2088c124888b150a) (ReplayFast.packedGroup 6 0x1ebc0338b3f1686191445b8a8b1ad232fc6b1871f15de027c046808b156a023c3ad8c6d0a0213fc0a387430e8228b4056829f0ffe442a14fc4c11696051c3a18741145a02b41118edb16ae1ebc0338b3f1686191445b8a95126e2a2c65f8aef013e2ad454b8b3b053e2cbc79c848124f10a7e38f84c116963b6c5ab87af00ce2cfc5a18645116e2a4462385b7151235ac64788390156029c04f8ab5053e0f7c5958e8902121bb46228e28952f01945ad8eff113a243c6a147ffa28a26f42f9819504e30d341bc421d8ef2023410e87d904e1019e76d8b5700ca2d6c77f88a3112e1ffc27886650c162a5c3a18a2d0186019c64086291685019e2608b4b011e023404588a300ca2d6c77f86650c161ffc2788a970e8628b4077910b0e3e3b6c5ab873b169e1ebc27d80e916560f3c45c8a8b1ac61d7c1178b2f00ce094405580a70a3a14f479f825505452a5e5a98a9716862c0c2608b4b1db62d5c3ff8665014e15342998b4f0f5e147427d871f192e294c6238d6315221d6c45c8e39077a2cea64bc4c116963b6c5ab87af0e3e32da581c8a300ca2d6c77f86650c163b6c5ab87ad0fb22cbc5818c3d152222e41e683d71d662cca581c7ff09f613045a5806516b63bfc44e871f0eb620545094a978cca3b6c3148b56943b22dc627875e8fff01945ad8eff11461d9e332860689831ccc39a806516b61f34055808d011e1302380c1df0959130641d911480cb3b6c5ab80a7011e019435389c50c261ffc64b8b03167e130439b853b0e022a847748d4b1cfe22dc27d8e6c8e03130439c8737145a019438083fd113a228c034808f0e6a15dc35280c5152e2cdc35388a50156239c4718ebb1a4a109440a8b3316760e4c48c87671115130676d8b5700ca271464b8b03167e1a9c2db8b4f16961ebc03487ff1db23bd40538613011e317c5458d0f1e2a2d4c3a0853b0a8e19c45958e0d166632fc2fb80d10982229403388e711c610943ac8393143a093264bc7790e662842581ccaf00c9256e0bc84208fff0ff44e286451b25019605487ff00ca1c52261c8170eb9130639c87431e2e2d2a032c7ff11462274046808b011e01a432180650e6a1cdc39c8577145a1a6c5a3895b1686130459584c3167e03a484544c38b7e1cdc39c8a2d015a1cd45a98edb16ae1ccc5a7809f156a1aac26188bb199a2a2c65f8d0f14fa39fc65388e30b0e49ac1b7881f192d130e05580a7011a09dc1e083bd076e2cbc59d8f07166513060328edb16ae02ac05384c301160234047889d11461ffc03480650e6a1cdc2bb869b168e256c5a185bf1db62d5c3998b4f0e7228b45a98643117613045458b3f14fa145c30780ef069a442a4adc08b011a023c44e88a30ffe01a403287350e6e15dc34d8b470c861984595895b0982194c59f495b9db62d5c05580a709870ebc1e783d716662cbc12387d3055113062dc86ab1db62d5c3998b4f114a1c7c05588bb199a2a2c54880d101ba32fc6878c47166617d465388e30b0e1094175881507261d9c1238885165e212c3d9915b0f12136472240658c861ffc76d8b5711be02340458067011e2d2c7118e2f0e761d0c3a08b4f145a317c0568a8b197e343c6b4895b075e019488582510986199459f84c116062d0c3308b2b01ba2b945a392df166e0d3c219837896073b6c5ab8c5f1516343c9058d69197e2c0c06e8edb16ae317c5458cbf1ad2343c9058b0301be16dc5488d2315de027c55a8e2709fe26f450e90b7165d389e06f8d630e3e2bbc04f8ab50eb64b043af4b038b6e2bbc04f8ab51e5a39cc2fc86b50d66493a3fec6af11c5130e5a58edb16ae190c717873b169e317c5488c471516358c46f8e230e3e02ac05384fb0eb61d7c2a08815045e2cbc713888480cb190c71788df1c4619943a08743145a2d2c76d8b570e762d3c62f8a8b197e2c0c4ad8d0f0ffe237c45288a3113a02ac046808b00ce01940478069167e3bd4970824d072610946538b470d364b7c3fe880308de130c44352e19db62d5c62f8a8b197e2c0c68787ff11be2294046808b00ce019404783d9143a088c1c9842508de4b7c6538b46a5bf228c44e8c3e943b3b6c5ab8c5f1522311c38f80ab014e370c40a92de92b72d2c76d8b570e762d3c62f8a91188e2a2c65f8d630e821d0c51688a50e3e02ac053895b143a2c0c1c882231b861d7c40a84fb25bf1f642a48e7d11092c0e3ff88a3113a0234045808f01a20314077869f167e2b945a34a1d8ffe2294451889d011a022c0478b0315fe2cfc06880c515ca28724adcb4b1db62d5c39d8b4f18be2a446238d23151635a46b18a950e821d0c51680ad0fba1c7c046808b00ce023c885825125be208441192e1165e0f34583822f0ebe41fc7d5895b09b2397a4adcab5013e2514577895b04b2248a7d5cd691a1e11147d5837e92b72bbc04f8ab5128a389449189a306a20adc4ad52e18156029c3ec82a8a5bf3b6c5ab873b169e317c5488c471516343c6b187410e8628b405687ff1146227438f8aef0156029c04f808d01162ad404788e31b861d6c7568231045213ec2c28b2f053e09543c784d9184e389435a86b1167e2d1c30780c50d3d38be46f8e231696190c76d8b570e3e2d4c0a388171b85388e5a58edb16ae02ac05380690f5a1ebc5a792df110a1e6c2a486651de91ffe76d8b5711be1c7c97086431c5e)) (q (ReplayFast.packedGroup 6 0x645344e8580ca005c00a80191505374e6e98e7580ca005400c8017162535de0328d769cdb005c8484e6988a63e52730c22309f61dda72acce71109392e21e8e4587623ae271cc4251e8d38c61b288a89c5f19842a74b1f88662c7a714c0dd076a0de2713c3b511d9388e36f8d389c2f03d41ef83909b9310cc4724db589024772585cb0b1d11365e3dc88ab1195364e109824c8897116447a41b98372112a6bdc2cb1015350e07a83929a1310f490e9238996f30f46e440fd803603f2605c477181532be1ef866d01ea3daa652cd631ad24852651c4ad09620c1c1994c9f869a0ea264bc105027931e639381fd0eb92d6e7928b5790b223f41888b0296a710d49044b4f9ac61d6a5a5c9b506ed25ce1a689729687007407c4b3fa47a48cc2a64b3b8a023b6259bc2e505d612c2599c2e306652cbe24288fe965709341c64b038e421e2a577c8170e46391c3ae8ac5884a088c1c64a1187a647ba054c2a9054e0844128408d905623ba032c065167e199404680a90e2a1b7c50889191cd12ae60c784ac84e310f41384ab58626303a508c065167e1994770408d80ca32bc59f406580ca19c404649c5837e1892046c08d1676246477048c38b6e3b62046c0650ce20232314c441040f1ad447340ab887e3d3c6028a9505ca24dc258408d811a2d5c0548629138a4b52046c0a900ca19cc78892d4811723647614067877a0eaa032c08b1dc202342db8b2b0c8e02a403287190dbe19bc74280aa80cb022c0468f110b6e2cac323806716b60194055c08b011a2d5c5958647015602a474d88bb116e2cec1d787ad09a63d8404fc47519cd01963538aef0156027c55a8a8b152232fc6878c470bee17d44718065102a2d3c44588870f5a3424425820713dd01963bc80650d4e284447185f50f76230a045c08b1de12a5e1dd80dd087a0d3461a80a6928319bc465408b96560f0c0338b5b01161acc35a808d0b6e2cac3238aef013e2ad445d8a8b15122a4c54a88391ad6357449b81091d12189c86989411dde10fc71289452432223c9298521152e11f465183aa952f027c5778ab51c4a48641ab8949133224849028c0f0756077c56282649283019c5ad8c051dde22ec54a8937013e2ad46cb82e512422bbc04f848124be12b232dc0dd06fd0ff66b58c9e82cb176c0bc88db0d3d023e12083928117022c04685b71656191c0338b5b00ca027c55a891312322d5c59d83d51d3633345458a9501aa036c65f8d0f0bea239c4718d2509f6161c1758815125624844be8165011e0ff45a787c112823a2a1fecaef013e434460781c5890635ea047c1070dda01ac24281c481172464054867707fa0234309808f01161bfc38a86e30b6e2cac3238b3b0cb62d2c7258aef013e2ad474d83d5152d196e0338b5b165602343238b3b015219dc1fe8613011e022c37f87150dc616dc032866f16ae3a6c3e68a8b25ca32fc5a985f5105224ca046cb43011a2d5c489865a918713ec6da421d9b062b92046cb2b043a2d2c1e1864b1686019c5ad8aef013e02340458ab5011e230c36f86f1168e1aac2dc88bb152f33345458cbf0bea23ec27f92b2918727145a180a91185087659585df152e087432589c51686019c5ad8aef0152027c046808b156a023c32c87150dbe1bc45a386ab0b7222ec6668a8b01b632fc68789ed0bea329c47191cf0d0a23ec47f857f05d606ec2cf9254952f1094595864b138a2d0c0338b5b01520234045808f157222ec5458d0f194e2d1c37888c38cb21c523ffd2dd15151e3621688e4898303ec1c9421d96560ebc1e783d716662cbc1238e54828f10fc2554067921a019a053c481187501a62b9869a80cf3b840348b571d8e3b8403380a71cc1019e41d8066814f02a477f8719011e022c30986ff11a623cc36f80a71666118c22c8b3b1d3e2cda053c06916ae2d2c7708147014e230a0a3c6431949029e0348b571dc2190c45d85b701523bfc38c86df1dc2190c6b58625011e022c30986ff11a623cc2128a931aba2a2c6b48cbf0b6e190c577809f156a19c4595810301ba385c2fc837f1e5a13fc4de822f123e063c49e8ebc80d319bc77040679dfe38c47708eff01521c64045808f0cb21bfa032c7ff043a2d3c39d84c11696051c321806900ce3bd476d8b5700ca2d6c38f80ab014e19643c68dc30f5a15243cd890d11111e360328b5b1dfe20543c6421d843a1ffe0328b5b121a3b8227ac39101863cf210ec659011e1de414f84c100ce01a477a80a70a9208742a3429f89ea14ea10ec21d1db62d5c0328c7916b508762608b4b1db62d5c3d78067167e2d0c32288b7152a24dc5458cbf00ca2d6c77f889d0e3e027c55a821d053e205447a84250ffe2ccc22c8463166e2cec23b927909560b9454b8e7f143a16240a380630fba29b44134a97853e22740328b5b09823bfc40a88f508c62cec2128b4b1db62d5c3d78067167e2d0c32288b7152a24dc22c8b3708ee12ac1728a8b197e49e438f85b7152e0d744f74a9780ce2cfc2608b4b09fe140444e806516b63bfc40a88f508b22cdc76d8b570f5e2d0c32288b7151616dc38f8aef013e2ad44a292a312451ffe44e806516b6130477f881511ea10945a58edb16ae1ebc3ff8f46945b0b9425547ff89822d2c76d8b570f5e019c59f8645116e2a2c65f85b70eb217e406e8e74853f13045a58edb16ae) (q (ReplayFast.packedGroup 6 0x2f5400b85ff0b621b7c2d688fb0f564d6e4268bd28bff228c38a87190bfe1dd443c8772a6b34bfc5e9535588a2113c03b5351869a29f26e9c7bb1ba54a8622e8fbf88b601da674c55512852d6e2e585cd179e33a45a58a91188e2a2c68785d1114e227c4518c5917b22d6c2128fbf0842106c0e88475257223fc36f86650e292d6e5a08b0d15a6391c47288e717aa205441188210d62202c712884b10ba23f447d8bd303861b9c3d78b5aa3f30e34758839299d32d2c5458a5f19d2228c42585cb0ba2173c010821911320b2c5ea884d1b962f4a674c5cb0ba2173c01082cb17aa1c8c15587f3102e2f6462cc90d25412d2e95d85cb0ba2173c01085cd114e227c44c85b511464d443d6935317a622ec3218d550f461e9c67485af26b22f448f78b7d1e22217400b8bd50af61c8c5a5822105560afc62c841d1ada071c9aa4c598b96212c2128c5917b211746c38f4500ee47e4289854e98b31c8c723881718b12d2e11182130472106c5c88425069a25fc5a55359a6a21eb42e5935317a6228c6aa85cf19d2174401088a7113e145c81787730426106c211819d1a0535562e5935317a61eb42e885cf0042228c108826916fa1ed46aa4ce988ea172c9a8935317a61eb444c88a319d135566aa8bd0a6af2df43da8bd0a6ab4c5438a53538f5a172c2e885cf0042228c3d987af16fa2f4411d8d54a6a322e495dc5cb076e4aec5c8534f96fa0f4c5d952bb875e0ef41e18bb316ce113495d4dff91fa34fc6ff4a2d85d628b2170c2e705c14d361dc835704ae38f29a5c85f10c200529a4d3490e821d0c51f534991ae4ca4408832310be43e29a3c8a3112e304a9a2d34317021ecc5f253438f5e1ed45c152bd97d61ed45c4406580ca4af2961c06525854b1603292c4a58f019496352cd80ca4b3295fc065257d4a8603292a0a517019494552c980ca4b2260fc065183d003e032800e908b01944224ddf80ca377a419c065106525d603289749a530194694449b80ca126a864c06521913fee0328ffa9fe701947f9500780ca401a7f8c0651fe1005e0328016802b019400a401980ca00627a2c0651e89340e0328d029e8701947a14f5780ca3d5a7d8c0651f613c760328f1c9bdb01946f64d8780ca361a68ac0651a292a660328a98999301946644a8f80ca2a3a617c065185d319e0328c66809f01940274c5580ca315203bc06500ed30ae0328c2aa6830bac9554fbf8842106c0e88fbea53b16dc94e8f4ea67f16ec2de8c44a67b1ebc1188c6d05d60dda99dc7c110c614c43d253399a622f8a99bc0651cda005400c8017008a1e9299ac7210f5e1d6a999c0650d921b1403b5331914e173c2e8839104720102997c0650ce2228444f83df195e03d430681f30722182c2c8824300ed4cb632288b689871c8c261532b85fa0e4a87ac065003243d2994c8d710114c9e0328247243e1dcc2c992c6a64b223c1d45323912e2264985532192263a72965c06525954c7e0d5846e806300c43c64def81e20f6c6f7496392c6261298ec6370c82198408c531b90de1c6287cc065003243e298cc065001e20ec7ac4fb5818604626b6c1d91f69128e1d9825f0f621c84117875f148a293c63788391342336c581878f074a0ea483f828906ee0dec2d181bf05c6128c0c88f251ad94c5e44d88a50f4e395c193826ea62b019436786d300ed4c4e408880906460b32988c065002e005400c8a32a61f2024407874306420b3241bc065106e23ba986c06510763d644ba530b80ca145c5fd876f0ee634cc2ca82fd00ed4c261f389151d294c1e2d384f30ae915be00f856f059d4c16032856b00ee1b0c0b5869e99131f24644530386ce0d9453c51fb839e47ea95ac53925694c060d081f8a5ff1eec3d152fd82e2108297dc7af172d4be62978636a22b1f6488a52f7868e3d8297ac91925a526564ca898ea5e707dc38d52f193463892821c68b0d0a06f482152ef8fb2222a604c72318114bb61a284d4a5d70d546044117822e0242974cee91cfd4b9e0ea80ce967f2cfc972c065053a013a970c35513de42e265ac48b06aa32d296fc48b06aa0eb296ec11101214b561768348a59f01940fa8fb1110d4b0605e815ea54709a4152527789162412939c84d1731082e10582b4a4ab1bb447f81bf0c55494e4f588ff11f61a1418a859f1bfd3f7e3918fdea49f01943ea866f18e21c4c1f483e7009e48f42a684ed1bd148763ea866f0a8948561aa8b8aa41f16342bb5209a49a238a8ffc6a50d36067c0bd51fb819205ea8e2c065002a47128fcc53f0b2d47de08a863aa3ab0d342db810901ba191c1da8c3b1386272465f8d5d131617dc3538ae8986b30d461d518380ca005c00c80151501451602682a8a22b0134153510f864e39b60328e6c961f1ec458740a78776029a7f0c7dd1fc125e640d89789f2b225c7ca47a980ca066c03b47a58f521e92875c5b9230542ee44792529e7300a479c49bd805226f26d3c03d1b4d414e01d9052a16f0d3c8ff4f0f87623c3a848c3cd24e5416e56f905a92ab0f144aa501b907a4752805c64924912ac63d88ab09fef138480d4fef8b623fba7cac8a320153c5e3d8910e9e23219493b4f07807a47da77fc73f1fed3bc63a192ce9ddf136c9074ee185be43aa76dc31f21750b5610982d49d8f03248fd4ebd8e7647e2759c4fb0a893a2e0328017002a) (ReplayFast.packedGroup 6 0x4df684d854126fa1daca108dfb11ae50ac9f88016a8570ca4190880aa84311d4a108ced0d3a05ac00b8d770642088445388a10d354df600f851b14325094039801b02f64df2a14c919110d509e5e28bd128135024322940ea8435084a12c1d903a21a7634e889f0d41508600b8d7728420c84a11c8a10441508600d80171aee05ec19086a3114e0882a0fc60b283b066c0bd4d65869e359225ec713097a1c526d5cdab116d506e394878aa137426ca0cc0990136127aa0bcba30b6e2e829fec5410a7a18da9f9ca1926fb11d49be8ced0d414df644f8ced0d39426e04d88db06ca4fcc84d841726fa1ce43b587cf0f6e4ff29bec7d526f9505674694138ebe3f845cc822f17094df6711937ca82312dc2598886a81b0f6c922537da7e6236c84d840b02e2105c2e6847509f61eb434d85630ae201dc2a087c10fb21c4c48c937d044608f4a0790151d1a5032a07cbf3233a2fbaa06c8b91516358c3af940ba80e23f2a04ce8d11fa501c50e90eda1da2fcaa03cbe7109a2f929f9c7cd1c464fcaa02cbf31ef62fba9f9ca19013e4fcaa01c22f1439128e5f58b2516b22fc45c48b9d069a128aa00c84d12053a367468be70e522f929ffcbe717ca35245c053fd84ea08829fdcf7b17e14fe6711869aa7ef22c445453f5869a30729f9c53d0b654fc637a81cb0e294fbe2048bfaa7db22bc31e53018d7a49f4332891923464c0438a53eb988a0e929f4c2c3112e236c03993e780ee15ac7f852fd86be236c405882d1f624b2c97e41cf839e032408f480f97e21aac5ee480d901e227440652f380e601d42384ff391b23fca8c0c91925e532ce3d78b03196622e2034c8d70bb201a261fc5db187d2a66488918115314f9612e88510f154f8e2c8871ca7c30d1c3e182a6a7bf11a442188f09617286c4e18b0aa7bb173484d8dfb0d45333e307860701a2190c6678378a7b739fc2fa85b9179d4f6603b93791a354f5e11c92a2a7ab16449bc53d38f9e4c9a9e8c665277d4f3e1ae897ea79b22a41b0836300894f2e4528390a7931ccc3d087ab0f7a09ba9e3c65725b54f1612183948e9b03d43a653c382261902815c15920554e4e2999392a7830c941374dd38e66374a9dfc7330f764c2a9dec4331b924eee8d58400a5f3194c97c53b99366328a9dbc7070e06181a9dac53700894ece21e84aca763443c3d353af8a6e1eaa9d6c31b110d4eae2a88684a197078486553a990d2219c8e253a790c621948e253a59112220417c8348a747264c4a253a19a0622129cfc57326254e7629b8539002a011299bc019002a005c0104795a66e39d43ca88a30c814e6e49d804aa733013c2a6539780ee146430353958e7e1cf40204f3d9e7a03ec038824ca7271f243d253918cd24c54305538f84820e429c6cd111a494e2e297863ea60b1bd4982538990c2265619e8884861707f418582db13294e1e3d783b711794e162db8f1aa707203c404821f05994a6642a9298a51319142db92892659346e078838e8c7f346c31f53818c9638529bfc6ab0d154df603b937b90fe21e4180537988c2117c03b537781e601da9b9d3730d3d4dd62e68df926e71a6c0b8856b00ed4dc621e801109560ddc485827b132b09944ca8234a6df12043c188fca22f10f44f28aa121c212b460a8e0705ca497c0c79116a6db227c451881315e23b6a9b5c4ab26d335c41bb5367922a3a72766c8ad0caa3b329b2c3c3077a2d8a908c71d24221c4a5add19316b64d8e47888ef0db2003a168c2f105a14d8645185cf0ba2145c010935f84761dca9aecf7b17a94d663698fb0a6a70ffc95dc2ab10153fee11c838c9aab23cc4778b5b9082003a204cb5b0b9610245d1848b0b9610245d18d5515123fec12a883920214426216847b1a4a1e3425684ab0d5e1ac4516892124bd3fee6aa8a8910722a2c2e5840917462d0458688990b6a228c60b884b06aa122c95383a51f4627bc3c18bd31bfe1e8c39187b717a13ae65458d0f08660d3c8848eba9aab172c2048ba30ba2173c010889911462d6c45c88bb0f5a4d4c6aa864317a61e8c6fa884b10c6005c73588fb17661b7c48c81ef0e35300660b8ba296b70ebc2e585d10b9e008445383b707860f045c88b6716fa03d460042c7858e005a5a5cec5174517fe44f8a128813172c2e68bcf16822c34569889f11462d2c5458d0f1ad22d6c5e89359084a17fc23a840911fa34fc47f8c5910961ba45ec88e511ce20542c486b110162f5440f8855128517fe5a58a8b1ad2172c5ad8bd126b210945488c471a1e17442e7802116822b4c453889f114617fc0c0845d033a2f6421188e511ce0b2c10988150b122f543b89089103e1eb43e78bd312422df44268e2d1972467447d825d1e0d17fe5a58a8b1ad2172c5ad8bd126b210942e68d0f257617442e78021114e227c7fd842318b205f47fe8bd9038e239c35385ff0446090475c8b909ff7228c7fd53598b9617442e780210b9a229c44f889911464d749ac841b1ff7084c15f8ffaa6b311d447e884b26b210840e8817ca6bb172c2e885cf0042229c44f8899114601c49ae847511fa23fc42586df18b24c545ec9359084207440cc85ff044609045c8935f002e12547258bb2a6bf026c38c891909394d66165821917aa46749ac535d8b9617442e78021114e227c44c88a30836107410d82c50596084c0cf81690332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x526600a817aa23f2ebc5fb8b89177e0f0423b911ea92f1a6ca129495813237eaa49c87f06555056a0a8817187a2a4455188b91b922eb2a48c477176d523ea1c88e71e2a3cea205c7d50815523637985b2a903164435e851aa8f70d7ca40440ba8f6142c205548b86420c6c1805483915e18daa3fc3b7172912f616188108817102c36084bc94e72fcc5f784179c0a2ef2205c4bd0b221f04539947b09de13b43ec854109e2176446d86a709f61eb471186a50d86105c03b8c25081533466688d48882b16cc00c440b882a102c20b88db115251fc8c09483116151fe46d88a908ea503c4588e8d08ea51fca05831b0602088c3af8a45187a31bc5488aa327f2516c5088f15170951ee25e86bd28f5522645788a906ce0d947f550a5a14a2f42a43cbed27ea2e12a42ca8b1ac65052a41cec70c7d52061b2824ea8ff12740ea81d90c7d51f65ec8b9d12e62dca3b2c35f0ec951ee25e94798f9a37a2a3bc1d5238951d644883a6a8c35134a308ebaa8e72eb475d8b9aa8e334945d8546f87823072a36c8a91fa60d8c048546b8d8601daa34cbcd0b6e2f62a33c89b06c20d8c7f5535ba6b62f52a32cbc9233a2f1aa31c1a903560e4aa0fcba302122d82539c7cd14e512de25a84b70e353a46325864516cd29ce74888d7097a507c539449f83b2127a539ce9111ae12f435e8a72a8c346ac1ff544d886610b45c64a73943237a400e85d914e537ae80a8deb1779447e5d78bf117ee447c5c45439974e34945db541f83b21a3ca0f849ea75b0ca49d64e91897a1af4748542f8c6e18fc44a91fb0d4929ce53986a49d2312f450c8de9003a17645398e9111a6388c3524a4d868a50e2461cbc511862fa2525ca4d187a292c54888b7179639fc5eb4e9188ea33b4748530f86aa466a748c4fb097a286429e8de90a82150c74887d50bb2007453986a5112a18dc35387ad26fa11d43d687c10fb2339c2d98019039607547468475281e4c3c24c94112816054c40b8fff17562f245ea942786aa4a72748c7d51d214c3e746930e9d2312f46f485d90a8214f450c801d14e61a9444a863709f61a9c3d68e9126fb2f345ec8bf726eb16dc3228ed8a61f238c5508a490eb6502a748ca19097a37a42ec801d14e61a9444a85911dea0ca429e83250f560c6c19085410c6e13ec23a87ad0fb2221c48c940f0d4e4df411186c300ee0c047488aa11492352c45c93f911fa0f4ca038fe1170929ce0cf81d102f512f63e684bc8ecb4b2c1c944bd9c465134a1385cd261e12f446b876509f601a461f93751bf2024c521809500820114161840b0a8218fc010809f1ea61c7c3ea87d921ea28fc93e946126f630f41278a91285e402c53954618f5a1d7c111937aa89b4c3c25e84751432339c46b9329101a228c20b86a2a883235c34d869d1146105c408530f8f9a4c3aa12c5cd28821a7a987c765097a4c3ca1385cd11ae1504305941d1c4637e29f9c3c316d54c3e46b8a19284a507c58d93f30d363fbc2d88ef500ea4c3a58dca1911ae2c6c00c86a30a36228c03a9312a83f0ca4807930ea137145403b44bd8eca426c3b584bd283e513423a8ced11b630fca2788990bb24fcc53d804511fa467442593c91d15513e46d8c3f28961a6aa0fc8db01360c8418d941f1bf63b743518093081605c4287944ea8bf00542d48edd91b6176c76e537180264dc2a2ec89527b946ce8ce8ba9069e10cc8d98dc8a8b72fd45f88d4917114ef61a793bc897b126423a8ced09794b465d492d116ed516632e8ec6a8af1bcc00c8015266e191454244bd8a8212f2957c4b7255d285e50b8b7ca8ab4de41c95453a02a22e2a28cbad17360d3c200544f860201da02bc0571575513604c8dfb284951161a784270801327664e8ac6a7f32eec8ce8bb8a137426c2e6944511b61d949ee817927f2512e6fd84ef0129511684d9427288a127a939d273172d51265fa940117e1511e40b8c04a88b388ca2254278132509aa22d09b0b9a026c04b8dfb0d3a5106a0e943f8a82182aa16cbf5109a2fc284dd09b143250fca20942d284a243c24e5443849e0c02a20c8db11dd50fe3b2909b285a1f5450c942508ea33b446d8a1909f61eb461f869b0bb2174c9f98a85150229fc53d8a43266e1f04996943d989e3f82a16d09b11b650b2a1dcbf907622ef29f9c5d90bb6025284dd09b27e6074424f4b1b8032005458d851aa873243c44354379f5e23d2a16c76528595076062941ca85b507c50c93f8a83f17642ed80929ee73dcc47f53f1a81e405445c8a8b1ac635a447e9407282a2ebc5ce8bbf15f62e2284dc49906360ca4a144765a1361d94a138017283e236c9f8942ca86b29243ad5433976e10f45ca5431847a0c02a17c54125b550b6a0f909b0eca236c2e68dfb27f1507e84d8765284e507c00b542783b207446fc869d11ae37eaa0fd41f0e86235ca15541f8eca025c2a0801b213637ec711941ea84707d403b5421913a508aa0fc5cd283e1a729f8c74328551d963e68764858b0b1411047658eca426c27d8a190a7a388c9f85409a6ca22e29f8cef106ca236c23a869d0d3605dc20b88a31132174c00b8d77065212541108eff04461f543d687d926fb503c74694270ebe28745228c3d18de2a4447f91392812185c5e48cb9178d44e65be8a1117651d9600f801b26fa227445187650a36286403991390d35) (ReplayFast.packedGroup 6 0x14643b254b783f6033420587c10b9a182c07780f706be236c28992cb00ee106c16182bf14f6513c53494798dbe3dea0fdd4790a821f540fd4e4184461d8a0fdc7c103f525767208fe08ed7005c1628ff90632221a0fdc7cd0a3615f403a80cd11b6112c205876b1dba13ec3d694e329ea1f644ae94b71d1a3b741af88db04460934109841b084a11340fd875f187a2a4455194fb0d361b7c47d94fd109a391c5f854fd97e62eec5088b84a96f1eb427d80cd08161dac46d844b1dba1f3428d857d29c653d43ec895d00e60d7ca5b925b123211340fb9497083603ec3798395099250a4191886aa96f236ca718edd0f5a07eca7e869b0dbe40f4a7c85b7296d53f63d68edd11b6538c0fd94fb8b6a52de7468a7329ee53e4996864515162a445448a1d296e358c6238d6b07fa516c0148fe10eb6462c5a88bed10463d345ab8942a9f32f4c5d98e0517a953de5e3944b976238145e441fb9d1a2b6c5a48be917ca2f145c08a4317a22edc5f3944b280e07ec99683d3152223ec94e8c470dda02cc9f28da71971257633b87dd1de24d2453f8a8514d2290c01a89df14562a04010872126ea191499685b7143a1ad45458a9115122a4c116894500c627bc6238d6b1412257485d54f582ee1bd434e54b1978e19145e9544b97d22f145e8864529610b16162801689830d7c22691fd09811dae1af88db0b162864965876b08363b0c3b281790f520b0c15f944a819b1f5406654f39ca22dd2a78c5cd242a4f746fd8099283953be5f28b8317722bec5cb51479e6e451c69254ed8c6e147465c54e5982e2eb29c6d38d29c953ae5d093751745539645c83d329c953a65d8937517653cde12f8f36a9cf239ca268b8b1c0e2e7aa60d44d29822e2aa72cb7d265a2deaa71c5d30de21a6a066c7cd019953860848f0490072eac4018b84a9bf1bcc38954dd8cd24b6aa6dc18f0961536647f94a3109a534aa6bc391097e0e4aa6ac0d1072503260648040a9a72ea423d8bb8a9a31bd434e81c70e3101b646b806ca99f01dca66c0f3272101b62b8806c90070d541e08802a9970b1c11054c985ee11c2a63c8d70ae21bcc34d54c5a98a2f5c5e5864716e153167488bc10c922d92a61c40508020c3415a54c1887a2e7aa5fcc9b15853f060ce8fc0a97b150438a54bb81ba36aaa5cd3a3046552de6d581931db12c4e73a8eff162552ce0858da6989b313445c549d81860102a4cc3f515fd524e40483231021509660b8ba6a8473b145d4534b99e23d4a912c2670441452e5ca8f23876e0de2693cbd9179a2e746938b729d6308dc1104df984860e3207cc5ab1bf5033606688d701f252746f5c90d0119150e2408b9e81f3033446b80f9114617346f4851b143201d499488111fa24c4c42f82c70dea525a07cd48101f2150c2a08c1d83de496a58dc4330809150e06688d70a86212c430885f002e2c6c68b94248a8703342a080f90a86144c48c925b2396508a401c48b18391d163a182c71ea5150e46b851b143201d4404880d0e860b3419f942881f352043ec80f882eb235c892856b02ea1bd46fc417582d605d46f5807681f303343e0853d0a86150446b87451e46212c8928a191006182c7588d1711ae1a7c0cd80c523f6071c31f8153116251b407c4f238e8a03342a088d72296144c791860aa29728648924745819a1f043a2884b10c24d2c42f801721f23a2c87a8e8514860f4c84ec25f19651d1606687c1223e150446b840b2926144c3059425242a1b7c2b8909d244a1d0c4038745229609cc03b83390655524e46b8a191fb61a6a9fbcbad1cd62ef2791c6f51e454fc66279100a61f4c4474f8e84a44b3d4c84e82c7244a0af48a59182a44b01dc16680ed0125427607b80ef00ee42745418e9f1465485634d94150d45452e00a90f9262243d48858a43289a26fa791c8d70d3e50943d480c51bd74274048474580e6146c30580f301ee03b46f5815514d22a0c51f8a3314fe11dc60e4155869a4852066c4fb0f5a03342da889f0b9a174c2ed8de90a3628642a085430f821f64509815485a73a7c5dc41559d1a01cc0aa86df1e460b4c5d68be917e62fdc40b930e85a75254a5983af296e054a0aac6a1244a05ea066c155293a4fc42a0914b0a3601d44698a190d4601cc7f1801b05a61f043a280cd0fb2102c13993f703a6234c37d949911de21cca49514b91a64f748a5941583a650729f8c8d32829055627d87ad27e21b7c37a86f10a82150c3e087d902aa2fa45f98b8717ee2fbc6688fe082ab52cca4a83af02aa52de0fb8fe4a96b07dc92d53fba7f60ebc1ca9014a7f723fc45c94a329222a2c6b18fe127f552ce47f88b9295e2a2c6b18fdea92b5284a4a8fff117152c645b8dab151616dc6b18bd117b23f845ea54959516358ca4a8fdf11fd52be2458bae9fbf122c7ef54ad8c3a27ba9f8d48127e22464a4bc5410e2552565d78bf120b22fd27efcba71fbe2eaa9f8c40b27e1505634d949714314fc6a4084fb0f5a150429e87c10fb21c54389911f294e21cc43f949526024fc480a848b29465244a0a8b8aa92b146c50c80750d3a4adc2d981c70036005413982d306555246a488ba6a603182c07792db256e525498054aba80e305aa54cbaf08f62efaa53cbad177a529623d940ea9472eac23d8bbaa9432eb4245940ea93f08bc5ce549d8d8e37a2a4dc33f110d)) (q (ReplayFast.packedGroup 6 0x764a2b54a7a666183aa4ac52b09f1523635385510d3552160bc8c3f244e4ff2a3dc2ab083551ae9fe8718a7b30f6c9ec545f86ce29faa2bc01521e950be43082c91ea526dea1589b6a7fb1afca3553fb8cba46029fac57110be4ca2036c49500d94e3635e86069fbf110c8b14faf9e4a26b419a4ef9909a3be24acc22506a209644ac4ef59d86108419082ce94f3472c03b4a6997e22e245fb8bbf173a0f4c9fa4a4b94f229a453f8a3f07824fd22a0c7370e72010229ec5d9003205dc35244158f820082205cbc726ea2f4a010c0210d821f543d684fb0f9a4fec20588d700421a9c2c8851b0bb23ebc44a93fd26fa1f6420a88db0a821b0c9c6918100ee472ca628a4b1fbe339a20ac8db11ae1052205c0210b224fec3e6851b0bb23ebc3618a190d4a00742a08ef50a7a1a9c27d840b02f650bc0e3871b1fa24e363d687d9123210569c694a688171054010859127f61f3477a8a191f5e1b0c03b84bd0a821a9c20584fb0f5a1f64a2b935523020d1448c94c52852133442583af26fa292ca2f8bd716fa2f4c84e8bd0a8bf230c7f09412a8af4fec01085910f9a105477a8a190d8601dc25e86a709f61eb453994f726ea53e2251cbbd087a2e6a20ac0210b224fec3e68ef51432146c7d786c300ee12f42a0853d081613ec31f85d90d4a3b1c1fb801f0f5a46043ec827314e6502c20a88731bae050420884a3290a419aa27c8e726f94e369be94eb271a53a2a1bc25f16f53ef65cc8e071775105646d85d90d4a05dc20a948d1f7a0062a09cbf326ea2f2220ac339082910463b2835f05de10429fdc6bd00414fc640b8bb6a6f70114020863ea6974d541618f79049e4d261a2935506014ade1788810a42b097c5c24ff9a6aa107a7d7c0210b221b0c03b87031f5e13c419c8dcd110d3f8e68988b69f5f00842c886bd0f9a146a278c6f30dea00620fdc41b062e1332036c33f09a100863ea802100da007427785d9256e52f2036c02109de176400e81fb00da234c3519125286d01b601081fb00da235c28586df09f61eb42a087c10fb23efc36f925b03ee5252036c40b004207ec27784f100da142c2ec86a3003a3f8c0cc8071224a3ebc90a86df003e13ec3d68ff90f821f6412693fb294d3fe648c86f309a20cfc00c4fbfa9b223ea0fdc0210a0e07ea784c48117193b765c7822f16f507ee01088db09de1764351817103f63efc47a4411a596106a0fdc02109de13c446d806d0bb2449435181fb0f821042402c481177910460b88411100a141c9aa48058dbe05d2208c40b100a236c1af841b0a0e104403b48058fb2142c00f824f0a0e01dc9bd841185761bcc00c41fb8f8207ea207c3bd07822de20fdc02109de176446d86a3224a05c420581fb06be141c03b92cb08360aec176821b003107ee01084ef0bb2236c351912509e201b428581710dbe13ec3d685070fb201dc0fd801f049e103c00c82bb06720c02207c6df0b62472ca098a72843716c444341fb884a4d54a84417591fe23eca5b884d019b33745dd406d8bb244940369493003100863ea87d91ff2102c066821b081e10343e687c1004207ec3d68174881b236c77886971f1105d62128175081a3b7453f8a792a0628fa206c8a511b61a5c784417589f610442c58a1908221a5c36f88db081a108c16182c9100a01dc22893f102ea517a7fcc21b019a236c2058f790fb23fe27bcc3651ef13fe63e68541081e086c01080cd11b607ec20584fb0f5a3fe438f8897114a106c20e8d6d05860b24403817902e24d2453f8a7914863fac03b822f0a26515c50e4ff98f821f342a0840f043603340fd840b0f5a1b7c46d84fb29ea162c34b841d083e0d9c16193f100ee07d492d440d881a4d2a208c8db0d4610444084f8986ca3e22207c7d90f9a07ec10d80cd11b600849b982c30d3e05dc34d85710f82102c27d87ad081e106c6a2947b289d103e46d8c3f081e113c17d93f10e86401c7fc8016a7e329fc53c8a4314d228fca29822f27e1513e43a830084371f6410d80cd11b654143e087cd03f61eb447a86df09f6114ca0294531516358c74688fb23be49cc3af822f043f2e0c4268b8484371f643e681fb019a236c0109505210244943e0944f06ca102c3d685412a0e106c10d8aed043e1bcc16255078dbe13ec21295072a13477ca098bf312ba2fdaa83c6df24b613146789428aa0b1f04066944f06ca1f3401088db07ee07ec20584fb0f5a54143ec82bf0836109422d844f2a0d504ea298a8b1ac63a348ef94130ed61d7aa83d40b09462574a4f550591b61a6c34f858b02e201daa80c4811775513e3e08021019a513c36f90811dba29a47bd8a7aa9eb33c4994549f97e62f9c5cc9501170909b61368016a8070afc11040218faa033462c85cd0f9a150450c88a3019a236c01093291fa2212c34acd170e25008620580cd0f9a1f042e6851b00ea07ec3ec82530a8201cc29e8a191d1a0084a7a86948ed7527c5c44695914e228c34a84731232537c3b540218b9a1f642ed85d309f61eb453f8a8514f2290c0108a3f0c8a500aa81ca432a0308bc7a34da99b522b3aa5bc48117711a56a7a88a71146236c20e821b0d2a0b14389887329193e26165842283f7033446d840b06be07eca5b85910c0a4ccc9658f890ec9502e5db8481281552de2a094b6a9ff0d7c226940ca9f72edc40b8bbaa9c7) (ReplayFast.packedGroup 6 0x42fc3228da70a4227bc0598e7318a636aa103c445040d200e2d0825f0f210e6648c865928f61c4c41793fc819b1f343d68e8d10060e645f389db019a419c5c287ad2a5d419e5458d63004224c62e68665271900863d684fb12620082066cb8517da2f9c7469067151e03326c9c2ef1b25419ea978bc917ea23fc23a88fb10b235bc5718b1d16a22a2c5448d631a1e35ac78b8f39060a2eec48c9067075e0f5c5b7867103ee496c26786bf26f1419e5a88b1d15c635bc47f88fb10b2343c6b18f171e720c145dd906717aa54968e1839f2539419e3789066860b18a418249db87322fb43e68be710063a34a9289daa60328b455849db8f5a4c044ed8a8aa60354bc5c249db97ea2e143d689db0dbe173433286bd26021c52a99ca8910722a44623825f0f1e0eaca98c51d01fe18faa09c8f91ca1276e1e08d6317923ce45488c4716ae3c5c6878cbf0dbe2b8c58e8b510cee504c5dd89db1a7e54b48338bd4aa5b1bb43228c0f1242521e35a952ca0cf246468794870cb22054011871293b72f246b18f171a1e32fc58e8b5111f2276c83386b50c8a54b693588e6a827358c5e48a91188e2d5c54488391e2e343c58e8b510cee18a44ed8d3f16b5468600582590a4a1e3a79cc50110421d6a5adc25f0f1e0eac31091a093b72f245718b1d16a223e43c49067240a140435994128733200c3e687ad07322e0c5f28b5b1e72276c5f89527aa6223fa79cc7ad151654ba4edcadf16322d341b58d631a1e130c7f08f151c8e08b42c281951256276c71288fb11fe214c94c902d090a111a5adcbe51d1a1eb433b952f151654b45f88b5b1e71549646986c1121a355279cce8d17ca54bc5458a8910722a5449b8a8f177254c45e3934d1e712d6e469890d16b53ce647e88551a7e0f4c65f8d631cb2390c79c8815103654cca92952720b53ce672c8d3f15be2c645a68fd90eba13fc79c8923030225446c39524aa6723f442a8d3f16322d3433b88152a4a2332a98ca8f296d54be1e088b8aa5b205c36f8adf16322d346b18d0f14be130c7f08f151c8e0b9c11386a70b0a06544a480631c4a26ac504951918b61fdc42a929905661bb42168bd31772196448c8712aa331674958439990061eb442695192a5a23ec1cc8a8f1c0a2de21ccc6df165a2afc4268b892a5e22e41d7953114a638b41cc919caa632bbc45388a1291954be5458a911ac6343c62384c31fc23c547238cb916ae46741738585032a4812a96c3c12a592bbe6b18d0f15dd54b6426909caa331f345c0884d1d1a1eb41e088b91522311ca8c5301a602181a8b7c9191c2307dc6eb4c538d661412401c7cd1d1a1eb440188df18a62d4458e8ae317ce2fb45cc8b85212208bc1e68815117210545458d631ad21d7c8b78587179213fc99e8bbb121e384416b9077185e2eaca95c45311ed38461e6882714ce29ac4a480df195238441bd533d845e0f3445c8a8b1ac61d7c27f90910b0e2a446238d2320fe2a5449b8d692a52215c7ea84852a553f561e68f2514ce209c02e933d06a63f52a95ca2d104e299c5358f25129201ac21d84acaa5308bc1e688b91516358c3af84ff1522311c691907f079a22e45488c4722b61e243c58a8b11f623f42d081c31e0e414c85f802c98a71f3440187ad18a62a3c5cb8b83079a22e45458d6929de31645d4516f91a61b1c80f88f501a245baa93c64524f1549603584ad084a1b0473155238ce254860e3819903f1418e32c871298a7200c5478c529d4f0d344f74c538f9a1eb4a298a91188e38b48ce884d11f632e46918a8b14be358c80a8e8d0cee502c7538c5309022de2629c979062216848cb848b212208bc62948038f9a200c5f88beb171250b45ce83cd2139200e3e687ad1006418aa8fc9192a3b1af493e549f91722a4462388fb0f1223f478384d913e6140aa43c6770c2651ec4259066a8f7246432c86f123964ff4389506791722a4462388fb0f1223f42d081c31199418e5c28b99079a22e45488c471516358c5f38e8d2122208c5f68ae3163a2d44a4f9487088a3944249885720c5200e83388031516358ca3d8b83172e2f94a8dc22f098551ee8338a91188e2a2c52f8d0f11b63a3442688fb1c3a1b7ca8c8e47102e523421287f3114e51eaa8cce511701314e783875f1032269450184d924461574629548d94be343c78a948d18b5050e2e68ce10cca1af493e871510f2071c0cc841503f2151c0a18608aa2f0f4c1ea8b5caa2b2ea44268baaa23754541248c2f2235545617d88310e6a0904007856b2625544e1248c2f11e954465d08e6b1761284e41d86c1142518e62e986f10cb218e2a87cbc7265a2f4aa86c72b0f11310e6b48d0f1b9231cc40a8c42aa171a9c7895509876e2e3aa83c35528dd529e2e680f7294d24b64e883ff11fa0aac49654f9838253e2a82c433069e0ffa923c72d248d453612e914ca9f306dc09e52d18dda24128d9c5cd0d7a537282cc57d00ed200e8338a8b1522352c6878c4725a2200c5cc8b971d4f35245ba480390063a9c5f64803a0b2200a753c48b2365200621088011d4d292e9aa94f90dbe3a9c40085731ff210844ad847506ca292aa81d4f9034651aa753c6a3114e3a9aa7cd3730d3a229c4008420a9eb113c179841aa9d7297c3f8432b867e0caaa74ca5523b9256e1b3895aa9b3112c1248c2ea97b4b2c20e542ba856))) (q (q (ReplayFast.packedGroup 6 0x102e20a89308287028c05284ae805b173446b86650d7a338493e8715298e01a443c8873123206640e38415028607e43a2860901d20112010c0cd004200b4a93839917e232b45dc891910062a2c2058d0f102a21ec43688ff11ca4b3c7074803978e1eb445b88032a1d102e48c840b0dea1bcc47d8e8b1096526a656c4a1296e23fa016c0cd075a00b251dc01521f106de113828e805b00843e680cd005a2f145c087ad19ba06dc544952e836f2edc48c83991ad623ec47f8cad10963f5499e86c303ea1bc492d8bd10c8616dca9287810c4502ae46b81b6805b0084066802d17122dec39087ad01562de46568a3a9007190c32586f1100532b648c839911f6212c7ea86c303ea496c3388ffe94772de41cc87ad117223ec544884b1ad64cf447f86f12a4a2df2055cb7b165a2be455f84a1081e22e447d8a8b10ae21646878ae1015623fa4edc6b522d500b61e080cd07321c8401087ad11722a2c5488d63188e32b4a4b937d13b61bc437a86f31476337447d8d6f11fe00b44258bcd17620dd478b89191faa06044908eec9fab3ec453c4ca190c229c619f8495259e1342016c8b91522311c3909497151235ac47d8d6f11fe212c23a952517664cdc48c833f259e13445ec802d26f22e4251dc8b9151235ac5488d230142029459e8b41051a19142db8ca093b71eb445c8a911a4603341cc802128d633744ed8bb119e24cf24edc7ad11721c845448d6b073223ec47f884b267a2efc4ed95251765276e47f84751ade1eb43908a91188e525c1cc88d70c2600b47f28b8d25960d7c0dbc41d083605c483f40ab9a1e0dd41824021819a0eb405580cd0f5a00845c18bf1036e54ba183d0af11fa0c1c1888288836f1b7c2058bb907a606da205ca8b1a1e0e6448c933d109621d442f886111fa3a2c23a81ef09a24a9438c4399905a10547ea41b7951220e45458d0f1ac62f1c56f8b19169a1f743d68677094218a457081b70c2652dc47e8d3f0816020c7d186ef111e0e6451d440b951220e45458d63119a216c9538a71111e0e6679c8920836f2a2c6878ae1178e18a454a89371522348c65f8adf16322d345e986eb0dda19142db81b7124254b44c289fb065e120c25788fd03c60c4c146812f025236ac8109288836f2f1c28086b30815008605580cd07322e245bd86df0f5a06dc01088b70c86192c5ae9181081d00860db8b2d0e421b7c3d686771516358c0108fd5077a276a0dbcb2d15f22afc39086df0f5a19dc45c8a8b1ac600847ea81b713b72de448c933d2342212c16b89db11f906de45c8a91188e2d5c54a893715160dd4687862915c2276c4a489211a7e26cc6078333036e12ba1ccc7ad073254ba401c919267a460438d885f10c207bc8f443998f9a02ac39086df019a1eb45458a911ac6348c623802107323f54a3d880326fa54a45df930107a6419aa94c7ad267a527e4258e50a6fb097442c8b02a603235c23a94a906be4b2c20d8f79083a0b0c12687a90725419e3908a91188e525c5458d63195a2a5449b8cbf0dbe4c048338bd90dd62f345ec937d0dda191493c8942a6032a5449b8a8b1ac64c029becbcd0a024df45adc5890eb5200e3d68b5b100551eea3583d307ae2ce48b78b28a8d7029405087ad2827097c1464b5b95161eb45488c4716ae358c78b867713b634fc1e087ad0e422a446239497151220e433b8b5aa67b24648d091e7905e472a8d0c07703ea51aa83fc2c300ed3f56416856b1bd71afc2cb480395160dd45488c4716ae358c78b8cad0e421b7c4018deb07a60f5c5d88b6523ce46026f5c8fd109634fc59e8a91188e525c6f58bc10dda303c49081811f622ae45d8891923964ff4a3d4ab9952a24dc5458d0f08822ae44734deb8dbe419a401c7211522311ca0943759a1e358c410837526690e663d687211522311ca4b8a8b1ac632b46918d690dbe1f746f58803173a2f343b583cd2a524cf4848907f0ebe212c42b8bbf0b0e13fc1cc8fd50dda2f62401c7ad0e422a4462394972342200aa4bc03d00761e3a8d0ca890cee2a2c6b18f1713b623f44258d3f0e423ce45488c4716ae32b441c8d0f197e1b7ca96802d17220e6480a8b5a805b1c845458d631e723c5c6568a91188e343c11782070ebe2484712894509fe27ec8d0906d005a248a4edc7211516358c79c8a91188e2d5c6568d0f197e23e40e18b030f1200ec2d089da9bd72cc41e6919693b754b446648038f5a2a446238b571516358c6568d231a1e352c3908b8f16123b7459e83cd2122498c3af8815293e212c47c9117176250a41969437051102ae3e680cd17ca2e0405583ad91ae1b046f540ab8f5a54bc5f587ad15162a445448c471072276c461872d0e56223433b83ad100602aa461c8591f9d200e2d28802875b223c0e181c111fa1e0c1d640ab978a2c545a48adb0dbe23344a889470c8a230c4fa8923130e017403085051b5603545b581e30ce246045db83d301554e365488c471ca1276e36f89db07a60f5c5db916f16d5276e33b87ad15b62d2458a8bc513b623f442c8d3f152a24dc54586df271a230c16b93fd028e2edc48c946b292e07d47d8947b80ee15ac2cb41478662051a9c6c6df17a2419e32c95329187343c65f8bc5162a2d2456d86452a5a1acc4618c538b0e238a4edca91188e2a2c65f88f90386456c3c5878904ba168478388cd13e6) (ReplayFast.packedGroup 6 0x54142e0890503fe0abc37586ed1821558648a9260a45f11ec21689e5154212ac3c688fd065a2054917555f8ce60f8c467555d9a0a54ecaac548188f65202aadd54f07762d7aaacc9130cde2314467871b0e26225c59f81f327fa319c681954785ea222aa49d49305aa2042927c917249d375e489866f1bae233a6c1cd8311c940d648b867320695206216834f2a8d246e1aa83bb12353416489924f122654ec6829480aaab295488b5481aaaa54ec3378dd7aab2244c6eb8713029248f42a684ed29015566a9d8b3f92261c6c38981a527fa07e404c8097167e555e4458889105e21aaaaac9132a763da2aa9c7211386271c4f78c470b82170c4ad8d7f1e9a3112aa8c5b729a1553e1d883b516c555361aa92311e6d552e7828b8aaa93260488b5547878e03748a4d149222d53461aa89ef1386029a07dc3b121710316062819b01f5428e3d884c29cdf165444546a19cde1b0446990a319923144a6886a0a35346a42fa5545864a09daa38d47116e5550e20a95418b9a1af43338606aa7f527457f553d85ea0bdc1c95441802a5102a9dc7d500413c7678e8a22aa73262c4c455378422010a8d2d1a516f954d600e8118aa67122c5d0552f909a2f52a96c84d17914a1e17a82fb09a136be3228daf250d54a61d98b9aaa4f04241df83a8aa4b274420053bb86aa10b43c684772775426684c8bd6aa3f211c11f8774aa1f09243ba55038b5615daa72cbd518762dbaa53c19d00ed2d6e2c28b5aa94b2e543908b96a94305ac34e549b98560bc4237548587b208e41ca547b88be37e2a38cbcd17b248ac5ce546b9e6e2fba9fac73527e9519e5d094372021517e1aa89eea89f0f34583544d979a19145ec5441802e006452143a18f1e0e844bf543f83ea1c62a18d44d11c950ae44d838ea80b2ecc6928ba2961f22445875403822601029eac1b303c54f3e1ce89eea73f38145b7534b863e086413b4d3d9a7e34f299ecc171b462e7a980c47b084e0d3c49652e78ce20f7c07881f31ed54b3e330874d259e1424a3352cf8e9a53749ea940ca54b2f143258b6aa517018c51b86b8a50b0edc4605281859608827b8c89b1ee2519a906c6bf0e25468683693cf184d20064168800a3270d94a01517986ca10828b5c4751209424e0ec9092a28f0c8420e50f9869e25fa80fc33f10c24b3a73bc2fd258d1a8634d8e770d413c764e583aa85770aec20d46c791a61b1c8c9808d11de361c78e819d27ba407a63ecc7d1e3143d6421846511ed403e7d88861201d41fe9aa849509a141d66b18d6920ea27ba834c01b01f500863ec8020a0cf268c911502186e236aa803c427079212aa7eacba3069e2e42776c18f19453ab617388e499c341a45c54c3fa6aa02aa611c3710bf130861a383d912324de42664a4792f2291c905402d905e00b253fc45504860d7c1c64a73a41638923a2c74327ea1d1400b4a4b91ae007c3a0939e8e8b21843a2487b923233ca43cc3e5250921b65d48d251771200ea388ba0900315ac7784417835201da205c47508450eb61b3948525ce0052034d4b711f900b622a83430586090c1804021805a01a44218c2f105621e4010928b075900b601084172942008420b87cd00d221b45f48bef1f6220b47fa8181170e1b7c0168bf717961b7c5d6933d177a200c205441780422fdc3e68b8717d21eb420b8c210b9a30fa20bc02117ee01a443c8815170e1f345f48bef105e3ec44168417266621ec5cd8a4b1d5a29fc5de44178f9a2fbc5f48b8714e605c43d693fd082e1bc44008a4b173608bc5fb8bbd184a128c8bc8c229003236c1af92cb100129ce36f841782e2236c9fe9502875b2eb4a528a8f177901a60348a8f00422fbc1d6841717e50eb61d68069804201a4a0286df1842547c5394c3fa80a1b7c5f78bf3109a236ca468a531a9130865e587cd17d22fdc5c387ad15ce2c845aa8bef17e6205c3908d4914a6358c6878e431fc23ce478a84ff0d6a308253fca471829103606d813887331d0c1b2900680d301a43e6802114fe30fc47f839909162eb21ccc39926aa23ec47f884b08ea50a499e840d01560cfc278945e987f1f340108b87187e2fa2611cbcb17ee1c845aa8b2115ce2f5c2db8ce10e42308c6b78cac984726e4940920d13020dfc27f83531845383e1b3948494ff1b7c46b8b8717d20e6461f8919267a4684425885f29ca29fc9a54c3f973608bc5fb84a322f230fa670c5010d663ce4523944e995b2a8488b830589060c1261fcbbd16aa2c8457388051c8a26e488b4069882a24c4034495b90ae148c3c4406980421f345f48bef00d2256a53fc495092e515a034c06912322eb453f86f50de6515c430949a94ff0e64866933c92b72e1c5de8c3f00d23a7c5d6406991ae0e64965860900d21bd4379945728560b243a1874112b629fa61fc39917ee2f2c36f8069175a102c35a88038d6610b423d87dd16aa2c845738d3f11fa216440189c31e6d309678b8a4715c1200e6b189cf1e2e252449089ab181e06f4201820b0801102e8a38bac80d3235c965860906be102c61f8069288229fc2b88743059650bc210817721e9102e46b93fd058630944ad842114fe1a4c77840cd858250c2010c0cd0042102c41788791f624ccc4014a4b91ae05c4525487ba6661734a5380f7287d200e332871d0342468a205c40b004118261af92cb0155)) (q (ReplayFast.packedGroup 6 0x20ec46987712632544a8d8c2471a0a0a9615482a5063209da89ac7352269420e36f8e95aa6623fa48dce891d26246a509d275093524b636f8e9e85a7246419f882910c2220a09bc1370dea1bcc49682d317524c443908729174e46c45d542d38de6420c16943e787ce3a52169c2d30d822424509808d1d190b4e36f82d30dbe1bcc37a866f0e521c7c1b589130faa233c917930f10523a7c5dd530f8cde244c3ea88cf1b7e222c3b8801705ea0a64125522f875e1c844478beb176e48bc52a9301a6de38f28d8c8291b7d24b609b86f30dea24b4a0b931121060dac8d888d30d82242447788f305fe11b40d1890921ad46c65cf8baf06d636fc40a8c1515422a3e0aa8980925b24b454791b0a5770fb446751b19212234c36088f306d623bc17f846d2277068c86bc66f0e3924b609b86f50de61b7c4969083985e1f54730c66f2612377e027921a925b420c49685b7069e0dac89d897f153650c498788151b7f244c3ea8dbe985f0fa433a8c709497005400c8a4a956b17a41bc4a4b802e2a12509c7cb185d24b674f8bb28d4317042908f1a826f126ca9d8bef142604dc38f872117d21ca45f98829175a19dc6ef8bf708660d3c35089b9091624b2350c71f0e422fa43948bf3105224645d686771bbe2fdc219834f17ae2f2c3508ab51c222dc2350ca0d1dd227345508a4a826f284c24d813717d21a844698a988d43126c5fb849b17962eb41a78bd70b6e224c4ea897f136a2a6c4c0813717d22fbc35087351052292a55ac0dd22e639841be4a4b975a10cc1a78b2116aa2b9c1b5867711ca51cc10390d1125a1acc8169111091e0ba416f8d3b21ad1a8624d8bcb175a0d3c5eb85b712fe2a6c5f78b2116aa2b9c5f9843311ca081c8ce90d1103e207481641379426126c5d6953b026e2444350496f929a257a09bc34f17de2fdc2198bcb17ae16dc4f78a1b12be311c4bf896f136a283448c8e1116e2531406e914322e648ac1bc837d170e140435386b5075e088c3ab8ab5068e1c6408182a903ba011c09b4a1389362fbc52591b10e42284c5f451b19496126c5d68bbd17ae2f2c3608427069e16dc486897f136a380c8d887129497126c5f7940f0e522fcc46b872117d21cb4395871f17ee2eb45de8427069e2f2c5908b5515ce20a4525930113724aec35986b52a314aee23d8e6b27be212c95d4a4b9052126c5d6953b260226e45e58b5515ce2c84a408b7122ba0d3c16b895514962e1c29d951f8ce23e12a8cce25128a309c4c980d706f20df41e28234a81f126c5de849b281e2fdaa78c4792889503e24d8bad084e2f2c5eb85b7069e25fc54d88e51a4a162440a862913022fbca788be908f6503c39a892ca9e32c845aa8ae7104624847358e9f10b21bb48688c0ea8c3037c2fb52b38b724aca1d6c8db07594f7e1b594608f2b22bc3ca530d8f9a4c3298cc7cd263137be2308dee9c1f236c70753618fa64d829bfc5b926fd23261a988c8906f234441b4df3921a4f7c7a18d549533244454c8df319914fae1d3810d02164faa959c02725650eb60bc83aca4bf029492f4f55a4ae3d52a30c34f28c12ab692b8aac9f5f02947d741fb892a07ea77ac35f1de91e568e287949bdf01c46f752218f5e2d5a80fc35f24411c2e385901ea237235c88d537d8f624df24dbc8d9136d4d2603a93488a7b236c29e441180ea1042a1dc60529e10b161b282c4a7cf235c9f353e58e524f929b0c5cb26c14dce46c9372a60b235c9825317803e4c5aa0dc91911012c7e1a78b1e919316f44644f71914e3dc2807c071201d4b3e2e592ce897b236425e49598e5a2562526c84314992c6e1a78b1a811b23440464c13915e304a97cc5cb25f14bfe39992fea7eb1ebc45e4c89915e3222654c3cd1951377e4888dde9fe71d0c7f9538f8942556a87ac90f21e94c0e39c951e9427234c50952c98afe54627bcc8d91ef13e2646c8f88a5730daca1d52b186c24e3a2b7c09b0add112e46a844aa4ff15fc958501b8e66406a86ec35f2605071e0e392b8991f13bc86e406585fe019255acc8f16aa2c845738223045208bc1188b87124238941a38c27228a14845b8878f0f12189c0838ab4a28b0f948a252678146029425850bd906242f2428c85104c6506a8aec82927e9285e05894c2893754ec50b89090d82126c44c9266a1933a344f74c2f920e234c864883b11de30bc7c7c2f711153da61bc90f91369335e7c78bc0942f54ec66b8a169d67122c9fc4a17aa76557450b83dd24fd341612092c8986b14747594a17aaba3414a9d867702aa40d450b8baf15d62d645e68bd9173a2dcc32383b5021252bc7828c35138610bc2188cbf2456349c2c2928a942f54ec81a815522ba3da45e08ba317222d9c245843301ba0ed41bc89b51072285c9cdc66f2611457681a873510524fd43b7866f246655849cc4f69aa7640d40aa8f69166a2ea45d08b01282e2e2c5d58b6114fa191c06e83b5021225c44e18a1b02764a548fa8c9f21a63c9412f939a9ed354ec81a81552ac63da45cb8b6d0866122c61a4f69aa7640d448b95630b6e05548ae8b9916be122c53e810913860e9c1d78f68a2bb10cc2db953b206a245c2458c3516de29f44e1866f119e4c241d7915d16b930d606e83b51869558e0aa8bc7159e2cf45848b8f2a662f24a968b65086625cc1da89c31ad2273c53e91f318e6) (q (ReplayFast.packedGroup 6 0x25e468787231e2a391c5ad836d088a27bc4a2906521f53b263998ec8ac6716c438d5631ab122212b17c7d10cd64c8ab16c349062e0c6c20d55a58daa003a9b0d3612b4958ae1af838f259a03dc17e8076a38f10f42408e07222e471c5535629878e1204aaa80a6ac4f243493e4fc58e663f12b12c2550f4906ce0da81b3074d588e15987f6ac43124c0869284ac3f2ecc3228bb0ac3b0eec5b84b23905e2c8c441561b85f20bfc268561984921dc2b0bd21f1661448e3de921e836306c40c19122ac2b2d847148b8aac27113426082ef0835584640e881f128929ee00c8015002e29eab07cb7907ae2d8ab06c7e707fd582e0f184aeac132f243228bd4ac0f19c4389560584821dc26d0c9ef1b420e929e6c7332799483e3918bb6a3ff26e4722417b802a483c8ff801502f615da819d03301c1580e41f8884ac031ccc3db87a0a153045485455ff82c207fc2024219843209baafed145042209daafdc7232bef0edcafb55f5928a389449195f5021647d2afcc73f15fd0bbe17782ceabef0d3494e406f807a00e40378b0cabeb3c94613810b21a557ce01e803925122c3298ec01d263957c65e38bb1178a1ebc6de531d8a564c72af7c04d236157b61aa8e5ca27f319c1228076885310a449047b98f721ccc6964a138b6e2a2c54489ef1ad61cb489f8a13238557ae3c68ba0abd31334269935526f20bfc0d18470abcf10fcabd544797962f245e294471799579621389beab7f170c44883bd2b7e4faaad5c7c92b55578e28e87a4abc30cb4258487d90fa0c5c40555dfa68a22e2aeec9c3193d576e62f8e1516d5576613595d7809a0a8aaeac7c10041452e707914aa32f2cc48cb8b2caba7013490d55d197d644045c4532b80ca4caaae7cbeb1b022fc2ae6c3f10541572e95c8bf917354d7e3e9935eab930edc1e18b5eaaff1eec399957e9b670f946d9417b80e6159c048817a998b331445c55c789e63f9aae2cbf50e462faaae1c52d09f157063e482a08d431cac35055bf88fe3112adec34304860aa2addc739047e1dc2adccc5f189e4cd2adbc3df264d532626794c909a556d65f58b9d21222e22ad9cec70c8156c69b288baab5f2fcc5f4881717ed452e5f59433229556b62968544ab5709ac3d255a986be1d9422a82ef0841552621e9548ab4f0344353860aab4b1cd49854f8b885a3e2c4e14d4d874e35349d954efa9de2ea2932c7d1192121a64349264ab4730fc2798d2c9e7b3cf457f4ad997462e84a0b8ad916c1568652a88c0ab3f025c04883672ac556766fa8016ab3712045df55998b5a16c43d055978ace1a8aab1d5630845562618e83190f4555e618f83230f4555be729829caabf40d448b866f0a9a0f9c027437194921d841b88980aab30b0c417880aa763245c6ba53178f3e2212987c2bf084131566968d7718aa1e8a021c043008a1e9a730c73d0e7e55e2707c34d1729377e9d88b129baf14b498b4d2d8f4e443c3d04c3f8b56169c3d04b3f893630fa348c9131a59126e03a86bf26e50a76990813791660a7409b849a853b19bc14e8c71185e1f541ee8e610de6493c25b86909497245c33783e7206a377a348c66f122e1f44462889b112e0f9c46d920d26aa562c20d817115da01dca7a9038853b19bc48987d5119e1a4414e93192abe1bcc59f4691ab121bd40e5871a853b383c33787d51226231444d8897119e316446d930f1bae1bcc37a921b0d221f54696829d149622244458323248655bc20d530f8faa244c46d95590de61bd4987883f1a064ff40b890d703461072707c66f0faa244c46288971c1e565c6eb86f52b131294ac4849cab2f1f54aac86f52b2d383e33787d51226231444b88cf18b2383cacb8dd70de6486cacc8691a576052486b86bf0d224b12accc7d51a5a0a7452588611111565e8ae8829261d565639487f2ab2716dc56c4e0f8dea383aac8cf8d1a054fc6a80848127e1563e1a482ed05ee106aac6c2fd04a1562e44c88db258a1a7aac4c31b111141fe4148735285d292e7429183266e292c8f48a9722150cde19b907eab0f1cd41618833102156164da8e449c530d347145583a7fa4dcaac0c06b095955fe3b982fd0edd55261a683b12281383eaa481771c1e3e240485549812e0264aa4552daa5a2f1aabecae3163a2d444a1557b95b62c545a48942aaf301140208640a28f09dc1534e31a28e10822a0c63b0c6e044c29585411c623faaabbc88b11020c741a450b9902e2e6255ac34d087a12041d890b91a1e35a44f78ab511cd44a61b29128854b09441525575874e3c142a155738bca0de2481cec50a86240a907c6a5241e1a7aab8c3b107722dd2460c3b1118155be17f8472aadb197c3ed88c4a283450447351859dd226042fa835906ae461297ec359124520061af88db0e860b2cab692fd10be005c0bb842110024b2aab6c86105924bf2ab5c73506be0904940556980e209246335567907a3d62ab2c35f25964b341c7824901e201daa6cc8db0e6a20c4a6c8775082a1dc2ab1d227059d5436290950caac311f46d35301869a0ec4980940eaabb0d344c0555b926e12baaa4c5730a7954ee2908502aa2733745d954b391fe23ec23a884b0731503e1a68481076255229efc573059602429b7c66f0fa2233a509c10d2965126e5098b8b09361bcc3ea9319922619bc46792c324354c463378af2a45f) (ReplayFast.packedGroup 6 0x35627cac66f1f2950f6368808ca7c3005400b80190c863174022803f1f294b6e24083b1069a45227f5c22f24712bdeb178af69fa317c41bd4f958faa153277dc0f303e6053266cc6d10c153176a2b8643002e006400a8045007e471466c8c5d150a191499b8f9526f61f043e685470dbe3a2c28d8a1900e63f447f588951df53f4644f8efbacfa23ea62ec6432cf23364a2b80210c86005c00c8015008a00fc2a38e8b27c2190c00b8019002a471427d8c8f18ba47a4324933708123e549bd8feb0f9a1f6436f889514863ffc45c88fb1ef62a2c4258a7b1ac6202440a933498bb323c27d8b471d164f843218019002e005401f91c518ba4b6c451889f0b96180c0a883af0dfe006400b80150f9a290c93e96271fa2460c45c943d14f5317627d93e10c86005c00c8015008a00fc8e286a70da2181477d87d9230605340a8863f147607dc1d793371d0a16fc3e68a431172344c3908a8b084a10f46b189ef221644041a58c5ca5b713ec3218019002e005496d910b0f9a1f645218a3b079a08bc8808c3d152259eab3ec84b109a3fc453d4efb8e0a3beab3dc8b927c31eb466cc643002e006400a8045007e153251fc8bb147e2ffc7424a3f916e1eb41d78019002e005401f8e6d27c23a2c3d98cd9147d4f861d78019002e005401f8e6d07824f8451f5679802e006400a8045007e1f042a65677a06a245c89083dd119d59d600b8019002a01148e29337081259a47ca93ed26f6181c7f58e8b0dbe146444d88951d8a3dec5198a7b2cea4d5447d88ff109611d4aac87a9083959d666e8e84a7d31eec3d2519182160e7c8c84e35921e34624a5c019002a005c45988b1109623260228e6d0f4a1eeca2041c7a66e071c37588fa838f4cdc54488392c4229ec1a68a8b12ae0edc00a8017003228ac4ef8035038e0ea41d2810b0922303c48f873113de187447d41c7a66e2a2441c962114f60d345458957152a0edc44a889b002a005c00c8a2b13be00d40e3888d0e623f3c607891f02164a1478284751466558c0ab894b119203440698a8523d223ec3718a310cd2468a0e3c95713de16fc0e38c0f092247d430e890492af170439789ee838f280c52f89ef1c6a170c102891e815722bc745844d112a106c44b8019002a212c4268a7b038e4fa405541c7983211340be81c700e6066c4ab85750eca364c4148808ace71964299863eace306ac36e441f8b221c6220cc41f114210629e1c6cf0e29044607481110299141e330804d07be0454089850700894ace3d68bb90f5e57bc5db4041822a044cace80409cc322bc3d088a327863982319c8af0c66075c6965009a56623ea755c8ad1d5500c60189008acdf013c2a7566d8cc201343b787710a1608ec1228feb00ee044c07280cf03320532a76c5b5117223ec54886df188e53b29d3d0b3218e04549d354bd91220f3c1bc536f912a226ca5e5319a436026480687130e3606940fc52c3915a22ac33787d112264c649b7809b07ba4b0c9d2966b8b5e153290cce25243211f41a683570756096ca5c56698812182a427c559109e1fc2900c34d107225fc94283a50b8e17149004d139a2622e295bc06503561d042c884ef256e01dab33c06503561d043ba87710b2213bc20a80770dba0bc44688810accb173c288860f00ca1dd2627c7b5117a313c261564187b229fa1b7cd0f197e16e465388e30bea0bac0c885871c4a24ac031896713ee29b4b3280e106de5904b2189eeaccb00240598e5d0a09590665f85f50b0e4354b208c26a6ff0024058937f239e598e2ce855ea473485c91c56618cce468ab2fcd951d41597615783fe885310ac2144f3d95fe030c79e565bac9623fab2cc32f095d483ea808481241d595e210841b03a212927b1cf630a962f02b2ac84b2679150e2458542aca74044a0f83aaaca32f6c5f1881717bd593e6f28bceac9b335c1d5564b89022ed27b1c54b1ec549be285852d198249bab24cbbf0d562ec2b00d5891bc549be399926f2c013d66ab48d031eb201da3dcc8ab2c02218c3dc564788ae106213fc76104fe0eaa715c34d1c553ff63788ffca13f238c4738583030e4d02715c427213e38aab22c1d71f694c3e1b2930e9d673acc5cf4df99bf201da092c34d148a293c41c89a119b6327c145812506f5356648a8d58a7171bdc9c5445b91aa23c4477845b1e85590e936872f104959069038351104a54de39889eea29310f48a451458a2618427c9cc3f0aed0cee03b88451eb107ae02683e506760d1c9f091451cda07ac7c982fb262f246426a4f93809a05041a383e527c24514134931700ee09447c995372bfb14b428585489f270f940728f92a62f01cc03a82510a2a340c98b8548828319c40a051478e42370a6ecc3e5009a57f41534141828237627c2ce8f116d05063ec81408a9716e42db8bce868337a438a41418ce2050408a8f85009a026490d41418ce20f940a081f71ed505067c2867107ca013407380f10282141ca4e83410a9614ac08f4507847236ec00b811f0a5e15321a0d49d0a0e4de403b8341228d3e1633883e5009a1f2419d9641238a14c47c256418f920f9402693d70ce20444048852d0a990cee135833b054d58fe2988548a28f451cb1ec09b012e0cec1538d77099558ee9bc93c500ed58e600e811e9f2704440f58f92ac6f0f3c1a980d306f558d66b184c30452))))) (q (q (q (ReplayFast.packedGroup 6 0x18e400a8019002e27f474288fd091628cc46a8453024e2a64a204127955e28ecb3d9457002a006400b812722161c8c85690908c73005400c8017007e3a2c73680450c7127f600a8e6d002e006401f8e8b0caf01146d1863990961f043d2403facf6515c5578a3b007e3a141e987b327c222fc54488391522311c00b8019002a01148e2825f09020eac71e888f19ba1e3c36f8621266e02be32c863e807f02bc00b8019002a00fc60f8a80815f006400a80172cf6515c5578a3b0f664f8401f8a81024e442c1e688bd1522311c6a48a7a807f2abc51d967b28ae1ecc9f08019002e005445b8a89107200fc51980ab8782097c81d403f8156005c00c8015007e2a149f0967b28ae2abc51d87b3116e2a2441c8a91188e2a2c65f8a2b13be00d405788fd11fe34fc42c83c104be51bc1d59563111e0d641ab90bb0742070426c8da700b617d452086ab0ddd02beb3d945727c22abc51d87b3116e195c47d8859002e006400a803f150a28ac4ef83c1015e46f41cf8a12815f59eca2b93e1155e28ec3d988b71512195c6b788fb0032005c00a825f07823dec53d884b07ee02ac4fe803f150a20e45488c47151632fc99b80af0f1e18e42dd85248c734f84b3d9457155e28ec3d988b71516005c00c8015150a390c12f8a91188e1e3c47d88591ade27b40228a2b13be00d48e289ef2176138480b8638815f236454289df006a1c7c446888f0e5a1cacaac83a9124602bc5728ccd14621a9c2e986f126e5195e05580170032005401f8a8527c259eca2b8aaf14761ecc45b8a8910722a446238a8b197e28ac4ef803511f2070c8ad84910782097c728878b1a0e223c395805b0752248c52080af15ca1bba055d3e12cf6515c5578a3b0f6622dc5488c47002e006400a8045145600d48e280ab11fa23fc69f885912a21bb437493370c7318e451840ab955e28ecb3d94570f66006400b8015145600d412f84910926341c4a8403fa7c259eca2b8aaf14761ecc45b8a8910722a446238019002e005451589df006a0f0412f8d07007e223c1a6835506b20d5c728910b14662164a7f91e90156248c4a88493020a0eaa055c019002a005c01f835514660d34885967b28ae2abc51d825f0f664f8445b8a91188e223c3c78e51069601148e28521266e320432980ab1c464dea01fd67b28ae2abc51d87b327c222dc5488c471512097c68383c1007e20e45458019002e005451589df006a27bca3792a707521c84396872b0922122ca208a331cbe254449181010cae47a4a7f910a9a0f35bc42b85a10f21195e99b8aaf147659eca2b87b327c222dc5488c471a9229ec00c8015002e51bc2458a3311b211d4544883904be0f041d48a8b1ad201148e28101015e47a41bc8d070cae109444d967526f610740cf8ffc9cbf4a9c92390d112a1138e447835106a6248c829902912a100fe9f0967b28ae2abc51d87b3116e2a2441c8a91188e223473c803f09c6397a73cc891155e28ecb3d945701760f0473c403f807e226c44b967b28ae4f845578a3b0f6622dc5488c471512462453d889110721de400c8017002a28ac4ef80352d0623ec6b788ff1096216423a88b107824a9c76289511466248c7ab80ab055625648855683a7c259eca2b8aaf14761ecc45b8a91188e558e448888d0f66394447c946e807f1de4b3d8015002e0064ab193370b7e28c40108045007e5a06332854caac7005c00c8015008a47146405189955e28ecb3d9457229b1ecc6a4478b951220e412f83c11522311c3d9878b111e0ea41d281bf0e561e448ad8d230212042c6d38c27231245327c8c019002e005488590dd2ac605f403884571f2159fe345858311c52abe54e8e8509022aba900c5bf0dc6405c31184e10abd2abe54e849d155d46461e49116955f59eca2b8a9d1d0a2abc8c188fd2d023a2c42c967f151234fc47f8a95126e20e454589cf1a1e4f8400c8017002a28ac4ef8035077a46445198355085a442495384ad08022334b4181b0a32359eca2b8a9d1d0a59fc6a58019002e005451589df006a2abc8c183bd222e442c47e88ff0dbe212c9008a7b005a46446988a312b061824451807327cd5a0e6b5883918760424448835906ae369c3135201a4024674b408e8aa4032a742408e84955f59fc54a8937151220e45488c472cf6515c54e8e850032005c00a8a2b13be00d41de84812d063a2c8ce8a7b11a220ac6f9910b069a477494288fd1096215c3bf87830f0e2abc5a392011a624a9c1d085c720392abe48686c1004223dc4418425155d5a0e54e8e8509025a0600b8019002a011473687c319ce1e92b3ec2ed05452a7654e9191a66e005c00c8015008a00fc32c90a78fb2153254ec01700320054022803f1cda2a74b3e91910f921e94518884b11f61b7c1a38919214e547444585930a3559f601f834712321f6415382a32aae0f641284a9d8fa659f45a386e3153a23eab3ec7d32cf6515c9f08a3f151635a400c8017002a45c454283472cf941263e19048acff59eca2b93e1147d464637185bf2cf6515c9f08017003200540228a2b13be00d47368a3f15162a246b583fd1a6223ec10481bf10960c543d28c0f0f7a4644521567d8032005c00a803f1cda0a9c15183af07b20f94111910b23d20d34476556187520eac1ac83572ac159ee00b8019002a011401f8f94ac530d34b1456798cd6) (ReplayFast.packedGroup 6 0x252c5da88db173e044451d8a89117618547f24a3b90723b1430e8f048223252c5da88db173e0d542a188d7177604440bd8895113e46744f78bb90e462edc3db8a3b11762a2441c8c171096368251dc6130c864efcb0f494b8b7e04444f6889f16722c1456586e314760fdc46c88d5177634c47a68fcd02ea0c544298951147e27bc90787df0fd24f444a54a3f86ae0d64491855b202d04460bd8a8b1e9e2ec444a889f113a22e445d87ad0c8619245b1930b176e47bc3d78b7917723c44a8f804d0a5a14c400a81ed02222a0c13487a310964cf47e688db176911be67b8f04872f19c402690a6857320ec559417b872e2fe49b2817b113e103c4508e17048628c20bdc40f17f24d941d78a3f177e05ec1cb88d711b6150c23782b9116d11be5dd88a1113a2a2c5778bb708de4fe251fc8d3072d28ae07a8a138cd233621cbcbb5072e2efc46a854311aa2e7c468889f1a622ecc76286df18264fe21cbc89d17f2103c9b28931176e2ed41cb8bbb11b2284a15cc2b92c3d0e5e5da840f072e237c5da8a2b102e4cbc5d89649116b16e49044397913e22741aa8397173e23649fc8d31274e2eca0bdc40f17f24d941d788a1113e22743d692b3116a56dc5db93a7176628fc0bd8355072e2e7c46d8d31176928fe3918bbb11ae23645da8a3b8a8634c20bdc89d113e4e9c5d983af009a56f40bd88db176a16fc69889890736262c104417b913a227c9d38bb3112a3c445cf85431a622ed4338951f27fa3b1429886df02f628ce0f6871494634ccca6e4a2b91422274394872317722edc237c7bd2b6d0ae69b2865d075e4d945fc840f14560ae446e8fdb1142227c44e94831efe14dc29c8113022a2a0c11c826929950ae644a88a1113e227467786f102260454a4193b50a7208e41348221002a0e441c682b901e211ba515ca2b176a235c7594a2b881e2fe49b28a138a86225444f88ff1a621b7c5d9865d0c6e3dfc3ec85078a56141a4fecd49189202aa4efc91f217e13642fc49758b7e16e45d986531761252e5df8bb12c9216e48d692d692630f7c02687d3048e56dc68291b11bce226c1b1850b0085232647187e50d0920ce01c803b193d0c5647d831511fd1e5e1f28d368f2b1f4c6c5445d91aa116c42286d708ba23ca34bc6e31df1195e1ee8917119d130632488ba882b16444ba41c791a23462093cbb522ea2dfa022c5930c0d00fe04d849c806b026c2ba40198c0e182c2c987a8802f0d7c22c88d511e223cc64a8845108e067ca3182411de9005600a8e6d002e006401f8e8b0cae59eca2b93e1024e460c51f8a8b1ac62abc51d8415006a29ec26086092882071c01f8e8b0e66005c00c8015008a1edc6ef46098f6a546a0e3c03f1d1659eca2b88af038d130601a8a7b082a59eca2b93e1024e460c51f8a8b1ac600fc7458aaf1476005c00c8015008a39b442587a50f5a1edca8d8a4289371acc40e88e2806b00fc745873b006a217473a4035806a23ec36f88fd08ea27f4742803f1d16006400b80151132226c45793371f9a2cfc5184035807e3a2c39d8aaf147659eca2b8415079a4f840939183147e2a246b58839151635a46878d63002e006400a80451456277c01a8e6d10961e945898df10f5a4cdcb10834d1f46126c2609263241608bc7d5837b124238944a290f1181e259493685a320ea400407144c1909600fc745801700320054464449bacf6515c9f08a3f151220e45578a3b079a0d347d193372c422a2c00c8017002a28ac4ef803511f216949428c0f021618744f790c1129510564fe8e85007e3a2c00b8019002a442c86e841511fa23fc42586df0f2a4cdc6988a310d2e29ec24d8ebd1ce9126e46d844d112e2264ac1849b126201c457886091016108434982fd1aae130433292ae8d2f59eca2b93e1024e460c51f841511fe00fc74588fd10961b7c3ca93370dda005c00c8015008a39b43d287ad13fa0fdc5458d0f1ac62abc51d8a2b006a4a644eb87b71486391c78a84c3032a08b422344159d0a27f4885844d00324374b3d945727c2049c8c18a3f151600fc7458017002a11d420a884b11f61b7c419889711322254457879708364cdc7e68a31126229ec16795690d2d24c616195829067049c8c18415109623ec36f847513fa00fc745885d1096005400b8019007e3a2c557804510661f04938483394f659eca2b93e1147e2a2c01f8e8b0032005c00a889d11461ccc7c88697a91a290a20ac0152216005c00c84751d0a27f422690dd07ee59eca2b93e1024e460c51f8a8b1a1e358c01f8e8b008a28ac4ef8e6d0f4a1eb420a8e7527921c7c44e8ebd0e76290c20d82cf1c8e3c5416b819516b64aaa20ac03f1d16005c00c8015008a39b43d2910b08ea3a144fe844d21ba59eca2b93e1147e2a246b58897113222544578c1908364cdc34b8f911f5205c420a89312c251a5e00c801521ba442c55793e105861a5c5a3817d041201cc08493d923d11a5e16195830c1205c434b93291066164c6c98931098127f600c8017002a28cc245817b8032005400b8a332cf6515c9f08a3f151220e401f8e8b155e28ec0228a2b006a23f447f884b0dbe1e5499b86e30dda28c44fe8b13113222540bd87dd07820d547d18dfe93fb00fc7458019002e2274451873b02f5049e4fe8e85024e307c53d463991a238d21b4c37b06ee06441758368824f)) (q (ReplayFast.packedGroup 6 0x2cfc3d242958f460a5444453b58a6e395a9cbc32504e9471e1a683c5238d4e3e1948014a6f705a42115373a71e553c5c64c8984d23222674c55919d10a663ea8298a6bf1c3c95753518daa332299cc47720fd4cde62c8b8aa6672f742dc8bc6a65f2f6c2dc8bc4a6532dfc2dc8b7a920f2e4c2dc8b8e8533241c14c889524d144ee04c809710d53cae5da847b17490a667958d87120e0a6489d88f2819f033c0484dc1967e370400a5327ac2a2e82867d0cf17294c5e28e962485333cac4218299105637b28e8cc2f1fc93e3e24594009e57241c47786d5120e23bc47881ab1f1e01da463d1d117b50a6648387cb10764c5c9938897113a231c47788f103560bdc25f80770b223cac14c9576882b10544775327a62e1f2c41d877105ea241c7a188ef11ee22544638299097e55da98bc83b0f96241c445491b8dc6246a503c59d056626ac50380890dd24b22982c1f7262d4bb63e69566a5c7165417e8fb11a062122263c885098e2202968cb85102e2e0295ac5110ee940a62ca806520514abe9578f42a56719c4a5a51a7a34e2e12957c46525d937be0fb890f07b6118c67984d51bde0d146c38f4324e14a7e0fb86710e39398e3688e6293a7101c4e9868aa4e3118c907c91111ed47de4258e6a996b04241df8cb51d1147a629b93cca3c3143c03b51c58e72092a8c4c34911090d8e1b083630121460e486957681d703ac0484847908e58628bcc735105240e28bacaed1015274e4c689d286cf0d9c048515d8b5a075c00a512590e61c740e68712a217217c4308014a1e34c1489250dd8bae3f1285dd1ad11c500fe04c803ea15b2e3492e8b90a14f0d7c210507f86aa48c48085055901616ac4084c8790ce321a2ebc5d70baa024232dc43d0cb520de41b95a5038d0746210841b03a21272829c8ad2ad940a620e94f5033e01da076c0ed01214006303860b0a2644849aa841c9c77114c71d4e27869a389a10ec21d25ad176e3998de70ee2164c96343ad91b20b2c8bc416591b61cd48ae882920fe5564404880b002a4f9c9ef85db02ca06a41d64ffd90b2123447e4f91923250fa788cf53260e203277cc72b20a93afe2e885cf0122228c28b935e9d6308dcb3e8eb09d7b14b475cc5090a893ace39e85371d17520c37b93ed0c66520a726c7bb1c993a1698a93969cf31be47bf81c90e29393606186431c9a4efa73ac7710ede092428c80769cdb03dc369860a9c9b17442e780910482441a061c643298a393406185d70baa024445188af0f820a4e2a687a704d2013a061d4c5115e3934321863d2906075c08c86431c9a531445794830c7a075c06187c1167e34b42a687a5009e0a5c14993ca9cbf1ccc3dd8d2dab3234b2049c7bd0125031e45380c69c9b14cca6247fba76a14e400a844d092e05cc761458f8e76163c98387fa9bf3495c56d4df195ca1aac7264ddf84d208826d0c497083534de24b801499ef2f8c3718bd88bb3176c2ec809081271ccc9934043808602542c9859519ee0f640498d1984d208e43e18347054133de07785d10c1d024e02180950b26163c048873d0b9e570a048c091012532064c181e4839735ac6988de50c4d02561ec900326f237e2021c8a511360d841b187c9008614243e4889b06c60d844528043114e320404a87c9068e226c1b18361114a010c45383d926f214b4ae187a12b4621bc0e5409591423452049c095012600520e5c4d5039657a2677c6e31d8933665458d0f11c64ce45ec47fb8ff61e82640c58f2b85312642e882d11092fe64168880968f4d5424b84d0967f21944318014962744449688c0e955f2dd4809825f1e7d2a162988fec9507303c02d892114ee0dd442d44e98e764782106c9d1145e2a8420083ff0d0a23a410684e90b060b7c8154a818e7623647f84a43abae573251fc6491d7d25d61aa8ba29297225444f91f68af3227c303860b0a2605ee07b8076822304445d9817b176a235c46d857882f704445d9817b177e234446a85798a864fe444e8ce7218d05ee2bc8bbb02222ecc44e817b211e2ee20bdc579177623645cf83550a86252c0bd946f16f225d45db87210f5e4a7a4bac579177623642a18b9f113a20a45408ab31d722e322bcc94b02222ecc0bd889f113a15e44ba8aa11a9622e445d8a3f1762192c5b193a717721ca43d987af13022de45db834d12622e3251fc6430f5a2ecc44e8a3f148515e63ee88df0cee04445d9817b113e227435396490ca2181c27d8bfb0a2614245db8579102e2a0c5dc8a3f196e4cd2541cc991d421f0495a863292eb3c5447388e3176e207440a87dd11be19dc4a581111766227c44e8b39159623741fb8ed30f9a2ec43b784fb15022a2c4ba8cbf0dbe17ec0c88c1326824d445dc4a81913a1f34ab38ed3176204445d9817b112a228444f88b91176192c5b193a72cda29ee5dc87b316f125d654589ed25c5252e088817b12962e7c46c88db17762ed42dc8bb11766225444e897514f62ee48bb8c990f8256643194a7b912a2134a768a3f913e22743d687af26162eda4a5c111176605ec44a889f091628fc5448839182e3b14782884b0dbe03fc31d889d12ea431c4a58bb4947f122c0888bb302f6227c44e88b911761eb43218a3f17624c2c5db87af14872ee48bb8c991b6e18ca51fc1111766227c44e864b0b722d8c5da93a71297235c9fc411182f6) (ReplayFast.packedGroup 6 0x5aacb4e86452d355aee0f78919109606bcb5a881511be2a2c65f8d0f11f623f436f84910e321c6c44586a70c860d14473931527fa5a6cb288ae50dce0644b5156b98f822054a0d50c3912a1e8a344c7c1102a18b2273c0510d62344c0c386890d0e139c2cf87e10abe2c7486156b79756205c5d356b5904220745f356b38dee1be400a56b197ca205c5f6532fa762237c74696ad2d265ac4b4d829d2ca24cbc3558fdd21720374707897f141a2b942fd864309f64c24027923cad635ab43339309009e245440a93210faa3e5452585af11015abe3d6926126895ab6617940aad57205431681ef1232222c38e96a7868a4c52316c919167e2202149c533102a5a9cb3988af2d56228c6db85d72b3a18b408a8292ad572054b54cc132d4f246437b86f9167e005419f8882aa6f0d5ca9b463d915e300c31e4113915e300c9f68637022a044c6964c03915e228c60185d6808314dc29c88af00815a9659f8884ad475a5c5f388232af95a5e40f88172af55a56b4b969525a15a8635392b2ad3f205c4118b5112862fb2956c6ed25595a765ea881717a15a6e5e4881717895a5e5c49695ad2e5a541e09699985e56ba34bc5bf0d2d5a5eb4b8b8907722efab4bd2d12d2e0ee45db5697a5a2205c1dc8bbaa17342e45ca5695ad2a2e241df8b72ad2b4b441df969396de205c5b5569192324de426784cd03ea5a3e1a28076ad1b0d541e08c08ad1719145ff568986864bbab3ec83f1da50fbe6b7885707dd557e59a8b0124c950f6486943c9f4f110c7d388e4aaa701ac0f2551d916e3444103541f876e0d349534f9f869a0edc2228f9f1a2549962409190965f1ba4597524b99ce22028e8c1f712321e5a76fc43d194d3b363a8924a9b3f212c7e64cdf8cce265a66acfd30121195672986548fa314cc2e986f12905195666a829d174a59f48e88b6119aa0a745d28ba105322ebc35586550fa219bc489932124d2233c5d18e8717160f849614c778f9631da66ac9130caa31aeb1792648cc71cdc04846558caa2e8c14c8baf0cc62b1c59a8b010cce244c63587d726121a444678b9f16c20f84b148b8a98d72ddc48986630cce19545d18ba7175231ac2a18fe51a625472635c9130faa233c1d7825f0f622e8c5638b35185e557c32b941f0a3a2e2c0aa9553193d19565d38ba918d62ddc3d8865498d722b43eb8cd48cab2ea45d3866304be1f5432a88ad119623141d789150a8631ac6bf851d1fb63b32635ca5b13960eac6358fe48cc7198c5b08ba119be191c9908ba299bf2ea414e8ba50cc62e9c5d08b61158e2cd45808d9f05323f745d78b9f0d563b7c471862915c2208449091e31fca4cf43748cde9b3f2ea42dc87211b3e1aac14c8bae9fbb0f7475a4d9f9716055406e897f141a17da331c29d17422e942dc8ba7185e3f744568663173e2ea43908ac7166a2c0414c8913175e367ca078b8a9fbb2e8c14e8ba50dc630bc7ee56878fa646c2b42c2291332481a59dcb5b16755a0e3228ba2a6ff16941848f24810b16e4343868526fe057c042855e9dbf2e8435585b915423ba46c885f509f659f4990921d1dbe2e8ab3ed3210dc62e8a54ec3470fb23e5c445882b1076210c6c38ded1f2207d42d8909309a20ca454e567b8df20454b3956758d6a59b606d8cccacbb03440674c539e9e2a2c68786b318a63b5ab23c62909363894182929911f954765d286df2a39250e1ba922112853d2e2428f4aac87120c47e436f997e0dbc572562786a6035c1bd4999911a224483a426593320992b12c5090c0d588639e873f293958566e491aba3565412b09c653261557a61aa8923123e2544888965cab7f227c44e85331d1719647454c378cd2182c61b80e89a7b425c69e548d87625232a9fc5c12b7d000e0019642824b0efc0924d4d869a3532923c88f248d1a5e3948696a4df007c9374e2b876238aa98ec3632a7d27f63d989fc8cb70f1c32d484f8e52213a43ec31d10f917562ea931cab3f05ccacf556d86c255b2540c85d15013ace2ea8eb29463173451845d18da2589a0bec35f2c8d03be2e7817c812303bc048416d82da02420b3c167012105ce0b9809081cb039404840e981d20242073c0e7012105e60bc809082fb174404840ad815a024200ec01d02f9046e00e811a8037006c0be41198036046208fc01b023d57365b28b69194e2dcaae1cb7f0d562deaad6d649176952ee32594baab4b077438a4db181e61b4c6d855a381e61b4c3348db0ab331b9408691c28333068c0cc83acab0b1aac7435583976a16e45d8556d84820882593cb271f960242407c80f178d559e0a08b2ca1e34ff446b90f082df05bc04855559a0a03ac1c74d9d8b6e19146ce8f4eaa9f12045d854ed8b6e19141fe4ed78c8a16dc76b8f4e86cf0d941b354cb8a1656b29c5c659271552d644688e30bce1d6a0d2c595099e13340d282f900ed30263da8c089d5f0d3439083b30f623aba9bec7b104be266c4e18a5305124a9c9be8d071f5d347612f83b30f623472a46d55523b9517604b81d0a87f0ee41a6943ea8af186447f54418106021442d543f845e4f9aa00c34d045e25fcac25395869a08bc85a411382264e526c7cd8f06ed4f9e88b843d1f8d31560ec8c54a7c3330c91553df8fae55bc3338913119e55bc33387d707d60f84b3095410d7a244c890945d11894f363359308a793))) (q (q (ReplayFast.packedGroup 6 0x2d7c5c6957115ee2e543d8866b119622b47848b9102120eac4e38c4707ba35fa465c7d5119536ee78488fc9b5b2d7c5c68e9b171e28445ca95b10c9210249e84da58d62251262ed3150e252b061949476956b16fc76046e583de0052344c3b3077e2d7a33acb6901ba2f0a31ad1ab1d750f8e3f4920887bb14747ca436f9226199c467408191be03e4ad7808106de5a4cb56881716a22c741ee94fb1b5a12041f190b9287e1a4496843e391be03e4ad7836f2d2619d43ea83e31226233a1b7c12111be03e4ad787d5010220541b7865f122636fc467888b11024b94b35886a86df237c07c95af12260f7446f80f92b5e020409088150faa19bc44588cf054b4b9498c41078b7e1b94083862481fb1aac1b740f987ba53ec4598da501023a3446f80fd15162a446878c4701f21eb401087d907de59449688b2f1582483207cc0fd152a24dc5488c4715160f74a7d8da501023a3440a88df054a4b44b4a934501f20fbc906848500d623f4257884b156d03e604082a5268a237cb4a80fd152a24dc5488c471516343c1ee94fb1b4a3a3440a84410c52239cb4d86a70d62063c33296510b9a18d423d96b711b612c41968885109623ec3c486df0a3a1a6c07c8544854b5604152463581fa0f74a7d958115710a966d2932f04f2369407e8a91188e020474683ef054a36941ee94fb01fa071454a89371b5a5ad40a18ab9145a2484b5189af0c5f01ac34442a587ba4fc207ec08111be0a943ec80fc854b5a54aef40fda3665a6c99883dd29f63a6cb498da501023a346d6958111721ebc58a8b4901fa0f7c85c940f0bca4b6a07ed1b32d364cc432183dd29f63a6cb49804d0a9e1914b4e951f0a56146c03a8073010222cc0a990b90c5e054407e82a48c5f46ccb4d93310c8a5a7432183dd29f6020474686350c5e2ad20a9c52b0a5e0134321850702a2054c07381ed047236ec62e558187ba0ef4a7d533187ba2ffca7d51b3a3663694997c7af265d3ae62958eb8a5f31bdc97c532f87ba0204a0393f111f9493e2d7886aa3bf03d41ef95bd272146ce1ee94fb11be22e445b83af2d2a0f541e486430fb25a4c85c804d01ea56f40a893152662537286fc4852b013a7686f88e698e301cc2c8921087bb0f7485c88df09ce56bc8d98341122a36940408c2f2cf219ac74e969311324c24b4e92d12d2a042412f8c9f13863abc8ef43dda366237c27395af07ba19ac63851b391be139cad7924f273646ca927c8df09ce5a628d9c8df09ce56bc0408915102a013c3ea8dbf0cde493c440900d10d50d0646f84e72b5e1b7c92788df09ce56bc2508da501023a349978667102e208c9848b1d25a25a541a08759869a08bc9be89ef0b6a3aba273c81501022464b5788df293e5a5445c8a890eb2013c8d986df116623ec42594291102472c19f80212ca2139cb4d93150cca1c7460e81f5002a01dc2d68f82a93f24641a392eea36724646d280811d1a205446f8d3925a25a549a288b91522311c8d9949f239546ce69c8081268a237cb4a88b91522311c7468da515120fbc5458cbf25a21d64b498919116620547d2969b0c9646cc90696b111f6139cb4f56b1916620540e186e911fa5a7eb28884b00422202ab7c81f1ef646749028cb8a41b02047468da5292e36b4b5a96a32d3e4f945f351b39f4a5a6c46f818100ee036cb3a85b715ca5a74b28865924193e9698a927c9cc31ac47d24da581025ac269cc3471232205497747599232384440a891903ee1b7c3ac969b0cd223ec425871d1a43472c98a4ceb923207dc36f8d390f2d1d6648c8081102a5abc8b786df03ee246446f87592ca2139c54d8a89194e22e421283af19d65a52273c5b90d565ad446f89eb11f623fc18a91cf0d0a212c0dd859f1f2e5a8cb4a84e68eb31b7c48c88b30102205401086f50de6005419f8cf111050d067ee90b885270d346908e2881030a4c46f80812b5e337cab7429391be0a4c59f81af10960204ad787bf11565ad4b28834129f6322c48a90b91b4a5a4c3ac8aa111f623f47e686e709225a74b51905d040e5a6a3acc8df010256bc66f89b91dd2237c04095af11561efc64590b9076a0d34b4d932f01ba1aac2dc88ed0eb217ea6d2c8df010256bc1a08c2f29f50d066d2829391be0204ad7891311be0204ad787bf102a2202040c29329f6237c1de881527e2020455c8bff1b7a190c3d696bb2d260d04b4e86452d3623f44258885065a4a0c4f28a5519ba34c430c9651118246cc85c4341868214cc43186f71cc15aee14994fb27e20ef40408ab91b7a1eb45ff8643102a130474d969d2d360d04b55c6f71d410d06759853318c60d0437c8b3f002a221418c87a486834d1cb398ea1167e07241a04689866612ba040c29327e25ad469f808100f201ecb51408185264fc4a7d83bd01022ffc3448a95126e28b2040c29327e223f442594fb19ba1b7c69f96b501025a8c7a593472d39020614993f111fa212ca7d88df19ba1b7c6d680810626523485c93472d3a19143248d312d365a4c8d99650a68f4d1c8634689ad6a0a4ca7d8dad1242261466e86df27e223f41de8bff15122a5441c89370d12020c189830900ce12bc07f81e3021259ccb4e468991be0a4ca7d8cdd0dbe4fc469f96b52d463d2c374969d2ca2174c60942938f82205448c926111be1f0434496b92d765a5445d86430526) (ReplayFast.packedGroup 6 0x310a3cac3cd0f2a2cb2339cd0f1d76177c6b486ab168a38cc5aa829d11561f1c06e8b290ce6438c63b8b48a1c735a43488b2d1b2f0ecc58347c78bbe0a7403e807b00f20154051805100a610cc1a7837906fa0ebc79b8b290ce6365cabd822f165a1f1c81a8e2b167138ce6b48433069e38cc2f48f229c6738cc1a784330d5635a487180d71e45438e1a789ef1a1e372403d807900a2273c871897b134e05847708b1aa1c70d3c4f780531ad210cc4c9904b076e3c62825c74f237d38ce68786ab1b9201ec03c8051139e35a4219834f079a122c1bc95051aca035c2f4816113de25f44d48ee09b7f145c332860d0c22228c3538dbf0ee907961e58433069e0de40688c730446450c8f98b071c66412c871898516122c540f288bd0f5a1ecc8838b1883cb01fc01c83cb1526357409e851703ca1994a3bd4771c0d137e26e84deab1f1ac46895581867e24640fb930509a601949d6557180ea01c436e556fa08617ea727ce4f193d4cbe7e580909e0310b46894999a0822a2c6878cbf079a42ac3da822f2416238c4cc932f1e0155863e18020aaaf10c4a6154fb9d4232640eb8118a8ef1a9c30853f18f7600822cdc59b0b421a1299bc72726630d6c4bf532f91220d4492885f4831b06340c8813ea64303a43064c71803e1d0c6385319903a55ba981c2fb034e01da979cbc124ba2f0a700c8211c023ce2972c1e108823a72968c8ff09161952961d3b105394aee92e8bbea47b14542a74fc39f862f0290ec73511a242f441894930ede323c28a850b01360b546384dd79bae0d8a7f7c34900ea3c4211fc23f00ed285e07a8a169b7f20544744d758d9e48421f4c3e903ee134c26792f305ee01dc0d5871c98e3202c40885ab0ae9265e6988bd292073f345ec43258836595c0e883250f4505263378d75118a22b490d41458faa244c90e814500ea164cabb4145a43a0514638866f0faa244c467890321ae1c4c0a481ed03e640347ca801509da36fc681851a920748740a2866f0faa244c6388299132e4c84934829d112e226c44a96710dba01c40f995770e36240c41492e5274a58cc435490380e255dc28d92431206007c7f7809b14c600fcac749038dbe1bfc04b8d6d274a212c481521da43a244c33787d5119e31c491e81490e3616b436f871d028a265c9909269053a226c44a86ff012e07640e993a5109621ac48192d1105a4b120a2cc710cde1f5448988cf24d2226495d860d028a48f295dc91324d2225444c88970faa417466f8c710cde233c284851325763e540a281492cc24e4438d92c325cb026c04b86fea5874e94b1985752aae21ac43882ed10214aee919809b0b5e4e92638c9130faa19bc0278f950a9e13b463892bb0a36337c82e9318a577244c3ea866f18ee4b0c95d52d1922636fcac7888aa56b27cc282520dabc6189a8d9c0e7019d46ae399921e8f4302441c74539914a1cfc39e80912bf109b645185d70f421e8c29c826c95a32b4450651679a1e329a884c73d0e7e0242749c48503be4eca61dce9318753d165dc8b19169a2b7ca5b943e9e6f10cc7144f1d90ba202a765c0eb019d31066208e310d3e1a8c2d48014988305dc62042c58136099c1624e5f8886459c9094dad8f6629f47654d29890641ea65ecb2f1e4a4a648e94a178db60924694860d071e14441b146db87221b6c1ca494181c6001c50b48cbaaf24b5444246db914a59941b145539e8a11a42a946638e72198a2a9c6db1e8a211412485530726229495a83628aa73d1412486db108a18143ba93030cc5117637c8e5e87db211447b41658e7e22a2083cb7507da2e6c22e8b97020e2e747848cbd28dd041e5ba83ed173611745cb87b304be2d7c5c6957116622b0c57e940915162a445448a95188e20e449b8f371716041c5c98f091b76352468381c524e62ae40a383ab1096337408286df150605945ca4107951235ac41c8b8d1736097c5988ac30aa62e4432481090b7e4a4c08395608aa72e346ca8b9b1522311c54488390aa6041408080ff171a2a5449b8a8b197e1ecc12f8b3115862bf47848ab9074a223c1ab878f1ca214742d1863f0c86232c3298b8e9197051c3558ae509fa048cb2c455384be3c241d5445d87da2e6c5af8b8d2ae22dd45988ac315fa232c4a0845d173a36b45458a951a1e27b449b8f1d17223c249a6910919ba2cbc69f8ab9028e1b7cb3980ff074e0eac448835904b6251c607897d1242247c0af86af0aa61a2a85cc255190d3c765448af79ad6241a22ec8cb215a250446583ed1736013c5af8b8d2ae22dd46dd845d0c962e3c29987c12d011176457884b08ba2e545c6934d1e121de45988ac315fa34fc5978af7062625446ff9065181232f662c815495ef40ec99b445d921a4bfc22e825520762e2a4a0c3ed1736272c54a8dad16e9241e3718a3e91970fb45cd8b5f171a55c45ba8b930f8a232c4e58a9514223a6c5ca9171171d232e5af8109173619246dd884b171a3c2405383ab112209546d68a891ad6189c28e95d50f491f163e2865917211f165c987d117210fb61f688cb11561f144a048cb87da2d7c5c6957116ea2e5c57b825f171e0a745c988cb197a2e4408486471e123c7410448cb87da241c5c888ad0cbe232a483cb9716ea2e543d894a515ee0a744838b8f04be013c5af81090c8e0f7491f4af796ea2e5c12f804f07da)) (q (ReplayFast.packedGroup 6 0x2f2c53988e90d4e03443578be10b9a04b2539cd39170d1efe6b48d0f0866239c32f83b703cb4464002c34f0ce6034c0148d0f0866239c6e4858907d227bc2da82e9129226ac4e78d6906f217a487d89410cfe001458481e52985197e0698d0f1b920ba421988e70b1200a433989cf1ad20d3ca27848b079a35941bc911924821efc2f4865e9283034c6878dc905d210cc4738589005219cc4078da48cd7426c3bb42df83ee0b7c982465f8cfe43ea16fc88b1112298c032931a81a719cc687843311ce37242c48d69069e0df401380d30e8e064c32f924105be273c33547bf9a1e37244e7834f0cd727bc24587e72a09197e1a78d0f139e1efa16fc0d31ad20d3c219837d1a1e239c0c98dc9102a3c640938673139e17a405a865f103e0b7c8898405037619fc0b0897b12ca038c1e783cb17e62f2c5f08b870e6a55846c5465f816a17a42da81930d4e162406880271256259c07183cf21162f2a069cd69069e10cc1be8d0f11ce064c0138f1901a617a405a865f1a1e10cc4738dc90b1219cc4e7834f12c2259c4bb892b05be444c202848f0cfe0582069cd69069e10cc1be8d0f11ce064c6e48589004e3c64093867313de19ac1e780d316422fa49368a728cd70d3c6878dc901021f746b4843306fa3c64093836b0cd651fc5f4466b9a1e10cc47381931b9216240138673139e0d3c9059207125625244be896713562504a6186ab1a1e081c21988e71b92273c1a785e901ae27bc0b081bb2a0a35943358ee0901f343c21988e70d6237242c48673139e0d3c4078c1098874704a824c1187d227ba3e5c6731a1e10cc6e488e70d621f2cb0841e59a1e37242ef881f0866391c47386a70b1219cc6b4834f193631cc1bc911921f60344b0890570c16264c32186690f96001401b8af503ca08d23e5c5890ce6273c219834f0f96203c4f747cb8e62207c3e54a378e422f424a5c65d1295231e5908ae718211f2e4e790570fce1f2a407c67f20ca07fc58d47cba05610121f4c2e92746412a093c3e90cce049c6b48433069e244c40788c7176e1f2c46783af18e60de411180d11ba1231e1f48cdf024e203c5dc8d6908660d3c39089ef118e365c5bc48c79226199c1b587d70d2241749b98bb306f216fc06891a31769203e1f48cdf0cce19cc4e78d6908660d3c9848c2f0d1231cc1bc822301a2468c4078b071ba22f6c51b8b151ea2122c4639504946f3be482b8be522f22fb2463cd690cce4c24617868906f202c40c2822501a2088c64d8d0f212a248c35789a711d2205440e91c1061e241434189ef0e3e40e433391a326ce231a407cd6908660d3c344837918e6326c33989cf1a1e2d7457c8b8316fe3d4424580d31df2541416d81ff2056309c357898f11d2208411a468986d61a241da8b5c8f7f122c889466b8106058232fc3b501c50fa632f92c307d1197e1f4829d024e35a4219834f1762197c3df89130cde233c1d78379160e03745bc869116c5197e14e88ab0ef235a46878433176e41ac3998dc9102a1dc41118f19075e4c421f4c1271a1e237c1f495ad1d750fa69d881271ad20fa432f8bc317b62ed43358f3716d119ae3e590348cbf0fa40938d69069e197c5d88bc5178e1f2c81a8d0b16ca3d8c1da8a7d18e62f2411191788cbf343c2198ca687d3343c21988df07d22b7c5e38b1917ba203c99988e9102e20844118673139e35a4219834f2046481c392874f2056530c86c92f087d3049c219834f0e4227bc7b1958307d22f0c32f8cff2651197e6b48d63045e1ec4839837c87d3343c75d89150b723d8c4e78d690866237c1a7836b07ee19fc32f8401261211d476e95c307d23c641e58b64824f273c687834f182a11ec70388152a0a35941558a370e8e020471590e3024e2f1c14e87210f8e2f0a093cd0f024e381c3538d690b9a10cc1a7866b1886182a093c34f1a1e381c60a8815139e11eca8282ab146e1d1c04090e30d4e35942508d690866049c648889711322254405881110be323c3078c4381a20ec41bc41278e8e35a41a7836b07ee049c62194ee99231f5c4898c90a1c71efc42e8f2392262202715c4a11ad2343c219834f0bbe380c6538e2b053a235c39d8f1c9c5735a4687843311be049c34895cc946f343c70389cf08f635940c48c150b1220541a791130ce635a446f83b1193631cc4a4822314d620943ee8081211228dc2ef829d233a203a51bcd0f182a0d3c4e7847b2226381c2c486731aca06246b483b11936252453588252a0a1f9c0318a370f2b343c70389cf08f635940c48c150b120d3c4f7867f0d6d19ce7918b390ce62cf43ca8b550146343c23d8e070d4e438c0688e2aa1c73c9c5a08d312cc22d12791c673167a1e545aa8d69122a3c8c63993cd165a08bc6358b489e4730bc1da8b288f2b35a4219834f0f2a03447914e33934e530a616cc2d13c9310e39087c78cfe27ba3cacd6900aa014403d807d00a601e43ca957b289e2cb43398b3d0f8e0ebc1e483cf16722ca40fb86691ed51f1e6878c43168a35a402a805100f601f402980790f2a55ec3398b3d069e31cc71989ef0b7e1f1c5a04e338e9e3722621c673167a343c21985cd11ce1a9c09647958ce62cf43ca917116891e563ca85bf168219cc59e8d691a1e10cc1a78f2301a21f1e8d7918e8f2b343c6e4834f13de1c7c3398b3d102a1e543398b3d0a2e) (q (ReplayFast.packedGroup 6 0x4d23e8cc731682190c05280a301ea2cf43e88b450b7227bc1aa839d166a12bc8fe8b38908f1ccc72687bb01e2211c19d483194e631cc5a080d10c86094c6168b39189203d459e87d12cf62d14355883119172cfc893483180a601f402a807b00a201e4418957a989322cc050807d00f601e402a80a300a2014c5948e4d018655ec64c8a1101fe2a4c6ae8134985b29cc6398b410c8622cc6168c91018530b61ed81f701ea1f0492d8eb30bb637a46314a739166029453987ad0f6a2d243998e4d0bb61dc497683db102a20ec3b28b3916b200c459a4a7384a629cc5ac8393084a118c59c8c2d24cd29ce029807d00aa01ec02880792afa22e45458d0f0726109472388e516922054844483181021ed46064253814a02843e08253106232ac6458b551a5a226444d88af16820f046ab88b904462a445448a931a4635ac6ae885d051a0954539864518e62cf432f945494e71e9428e873b1f3a2d14298852d189229cc6bc4c49a8aa535c6244d798142028c06880e7027e2ca2539c221058229ca696c2790f82094c4188cab19162d5439d80a5014234b445b8a911a4621743d182551aa30f041464d2d8c862d546eb8d511a5a2d04639864916520f6c92293790d9e4512696c73b1d6614cc2e58ea12b7e51b46964d518c862d5439d8b3d018619145a085331af259ec69693a90c7d32ae41882530f8232ac5aa8c8b9156322a655c8310f82094c39d82790142028c45987b5169220a46eb92ed101e29ac9ec8b41165239341eb900b15263574630c109027920c639d8b391ca62d541e98831169220a44078ed316822cf47a789e7952a24dc25448319672394c5aa87b51aa112a6240814284a7094c254908d169112a62548b3104f21d1c41888ab16aa1ed41e6858f1956465a418c7c10e7609e427495790431163e1e691ee89532174598883116b21f0439d807d00f601e402a805100a6365cabd822f18c2163c21284a91ba2095427488ab16aa1ed47a344a9884a0294051899b1a4619cc4f38b3511b23d5c615847508a22ce41e284a898c3014c02a807900f601f402887c11b2e55ec4188b591136228483e84e918c213cc12a83671ba22cd4002899a8b1f014c02a807900f601f402887c11b2e55ec42e8b3110622d6439d8dbf04aa37444cd89ed0ce62cd446c842118c2055c2a8880b1f62163c0b888af168a2d042df86e30d19163e7d881710b1d374611780a501420a1c1e283cd07962ce45aa8c2f165136fe029805500f201ec03e80510f82365cabd885d04a620c45ac8b310e7609e427487a50442226444a88ab101631845aa9013102a20b47d8930709e61ed4606816f12821a9c6208b3484a71f0439d827915da36fc1278253042201d417e885d1e221e926cbc8291b2e44d26dfc27915da1f0489a876d1b4b1f046cbc73b10ba202c7a9880d112a162c983907c9aaf22e465590b09063355c5a4873b0f8220c46cb88471b4a3d0c2254da5a17a4874a6c911a9b2f09e43e08d5716921cec41890bd11a22bb478e4d578f820a645aa87b51a9e243c59c8d5187a6029405188b9152a24dc24084ae9a9f217441588809a170bc47a14cdf8a12183264dc0f519233264b228ea098e719243228b3d01ea2ca2621cb111f9a2c32608d42d2b9d29ce87882c694d71cd4b0c4941800a0f348e645a386c60252292d15b04b235fc2d18524901f1cec847480783de442ca1447cb87b64c123cac8d70ae21e54a1780148f7f0b0c210479787b2355a3cac7410e8605e445288070ad64d54210474f8e9e1ac435789488e9f239c47184411042252232fc6651132354216dc077262a353a0f2cd03107e5332001c029129229ac712822520da035c4f780032129049e27d861081a7527c032807f8cca496a002c07f05b6343c219800511ce35a41b590150cbe079203fcd0f0866049c00288e71ad209e403f92b9223101fe68780051b9210cc473858901a60ba40148673139e0d3c49583e912fa27bc3a7848f08f62c144a0807f000e57fa3a7cd0f0866239c06989cf2a0a35940ff867f00fd0b6e6878127000a372421988e70b12034c17480290ce6273c1a78b21177a11eca828d6503fe06244a4892b1c4a29ac51a82db13de41b43ca42db85d21d3c3f38824800b049c0028b2105b6034c0148673139e343c2198dc911ce0ba42c48797091654140ff87bf045e49043f380d30052343c6e4843311ce162417486731c4a0d3c3e589ef20da43ea3dfcd0f1b9210cc473858901a60ba40148673128a049c590834f07d2203c03f89ee8f2f273c6b4843311be0d3c1b583f70302062488c8401075e24640fb8475299100166b48d0f0866239c00283b7223101fe0698d0f1b920ba421988e70b1219cc0148949135625144c9892b12fa273c1a782351c8e530c05f8161010606ec621400581a600a46878dc90866239c2c482e90ce624ac4be8e2505b6273c1a7836b123207dc32f83e9000a27bc809879708ea54146b281ff017e19fc87d816100fe41b216dc1270f7e2dc416d81270866343c0698223045e2fa46b4834f22862f2c1e5837901a236fa16dc1270f7e2dc41da87bf024e2dc46b48433069e0de406e91f31f422c8406980290ce6273c6878f51091654140ff82db14e623a4608894521f6264c491867f046a1c944f74c119a1e10cc1a781270f7e35a45b8837901ba) (ReplayFast.packedGroup 6 0x357449b8847095e2ca40f58b3894e729cc59c4c2d8ce629ce7048142933f36f46a38142933b04d48e88b2c8f7326743dc8481167204d45968b3d0c964744594499d826a2cb43dc864309022ce444a889b1132197c04a91d1293e40a480048458fa64c8a3dcc8451aba2a4c3dc491582da01da423c6730142028c630484589022ce43398135165a21145ac88bb1516343c42384251a722392423c4811672246444a889b083a120459c88470ce604d459680a101460d1c8e884cd16520f6409e813f1662448408480dd1682463c59e4847912a226c2408b39026a2cb4814949e908b225444d891108a6116c81488f28f7319cc45d4211882a0842339c3b707860ef45988b29167204d4ab3434192320d1c5458d0f11fa23ec23a8d352d2213340f78425221623941a086478f9e36222edcf4303ea361c93844159c2e08e4077421181ea385c1219390826b08445aa83c102690ece957925a84a71b7c8b7413580f201ec029807d00a2015409a905b04222d543d9899f00f201ec029807d00a2015409a905b014a02841088b550f66504a127c43d24cd08461088b39049e2cc4129807900f6014c03e805100aa04d482d80a1014630bc9b38b2907662d04084825f1c9d094e598891500f201ec029807d00a2015409a905b0c860ecc12f8c2f26ce35645948b411132191c0848b3d193e31ac4e18eaf2af5093e1088fdd167108461dc84a900f201ec029807d00a2015409a905b014a02844f2899d04221ec45a4824f0446097c143424f80f201ec029807d00a2015409a905b22f20856702957c8423267403c807b00a601f40288055026a416c05280a1282504d603e807b00f20154028805304a655f409a834b04221ee45988673167208545aa829916b210f442292670bb627941118fc6842b1ee45988673167208441278215108e42245ac8815087a00ca10ac7b9166219cc59c8211026a0d2c111821516b210f49b49266842b1ee413c8135042a093c3db88a5209e1db4450890d0829093e3dc8b31026a014c03e805500f6014403c82532afa09e412746738f722cc409a805300fa015403d805100f2094cabe827927622d54339824faaf630b45ac8847042a093a339c7b927622d5409a88a504f21edc3398215209e092c3b682f513cf246444546738f722cc409a88471bce2d64285851706ce2cf459a89e70ce62a2a3dcc13504f21f046eb42118f720f045aa83af1de504d61088e5316aa04d4111805300aa01e403d807d00a255ec3da83c11aad1ee61df8b28842304d4399822304f20294050821125da1ee45aa8a73113222bc5a083c127a22cf47a78a911a460a1c12a93e910962cfc47d88fd182e3f3436f8475166a2d140bb958a94e7084413c81350e661eec3d38fed10ca41c245fd28704951ee63dd873311561ee43d3809720e108462998b410a5a14c428e87bb026a1ccc12992ed0aee084444c889511561e745aa83c1117e36749e88b3c917f1b7c3718b450d364ff417a96028423154c45f8533168204d433293bf0b9a03bc5a282111b3e4bfa45fc2530a5a14c4399813525da15dc2998b410a3a1eec13c8b3d117e2d6441d876f09f629cc59883cd188201dc17a8ece988314cc5a085310a3a01c4125959d1b3a3b5c36f86e30d4e52845a24a73a5da0924120922f00ee03ac5a28c410dc6367245fc533168216dc3228733026a4bb4296851d0446029405088bf16620924120807701d631047a78a911512348c6b582870c4e095407f8a7298830ebc1e9838f08c22ce2539c533168214b497f884b167e059c7e680cf0bb22d1245fc533168216dc322851d026a088c05280a1079a279c5488a891a4635ac143862704aa4bfc4258f9a826b014c03e805500f6014403c82532afa04d45988e5316aa22fc5ac8c2d14e62d224f3c05300fa015403d805100f2094cabe8c2d16920f344f34c2d879a08bc3da86091afa42c2539ce5316aa04d459883cd117e2d6439987b718ce42246f388150a2e2cf44f38a8b1a1e19cc59a8c1511ca238c59c84250d4e1aac5a288db02e23e4420e8c410de6226462a49e7a7023d3c5948b41123b59ec64548bf826a2cc47298b55108f0f34029807d00aa01ec0288079226255ec11787b51aad211621e83c5006700cc93345db80fa01ec03c805500a22054b4b873322bd04d609a85539ca62d5209ac05300aa01e403d807d00a2176cabd87b504a621145ac8847026a55f448e87d1152a109449b838d01a20ebc2a98a728bb7211c06881350142028c39987b70bb60ebc45d8a931aba319c09f80f11651154e05080a3075e0f6c45d8d5f16510fb607b855307d9211645f884701a204d4029807d00aa01ec02880790142028c422957b123a2a4c54a8d5d126e04fc59489e7071a0f6c539c4a91671279e212846324ce2ce245fc3af07a60e342318b38908b1ccc06880a1014622ec5498d5d027e2ca40788845210d211e09a884716520f5c4f38b59252e0e4c59c842508d211ac93389e51a9647bc45f8b490f5a1ccc19d49e7908e2ca41eb813504a60e4c2128c05102a42240404847826a20c459c83d313ce22ea418c3db07211f4680288b6826b0f04459805300fa015403d805100f2094cabe80a50142028c53980d118e62d044188b59108e55ec3da872323de2a2c5488a93152a348c6ae8937051a1f4459480c3225a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x181c0688643027d14f60a18135165a0954339805300aa01e403d807d00a222e45488c47033655f47168b4d04d209ac54a893709522ce41a38a89107213bc29e8475074a0eac47f834d01fe1b7c598844d0f522d0408487cb16511ea62eb88af0ff6190229ec135165a19cc45c8a95126e12a459c8347151220e4277853d16b2243c2298d6109a114f60a18135165a0954339805300aa01e403d807d00a200ccabd88b91522311c0cd957d1c5a2d34134826b152a24dc2548b3915162a2441c84ef14be343c78a87a91096218c59f88fb18b6567c36f85510cf214f45a247a9826a2cb43cac7c325ed13be0a182550ce62a720cdc67311722a2441c814304aa066c46c8a9c833719cc45c8a891072050c12a8a9d133e2ce4029805500f201ec03e8051006655ec339814304aa211c82d8cb310964d2c45c8a89107204d459684ef08ea55141d28ff3069a114459890a703365212277c99f16721e542778b588f2b114c71a44ef80a6015403c807b00fa0144019957b0ce6050c12a884720b632cc425839904ee025c04d899f16724d2c45c8a8b1a1e13bc212935508a211346158d13105a2cc445186a7101a1e541a68c8f168a333c6538b3c89df014c02a807900f601f402880332af619cc0a18255108e416c659884b0e424d2c45c8a8b1a1e358c20c841b1a8a2294453834b06ce20544168fb1105e204c4f784ef0f5246e4a5a860f1679267e029805500f201ec03e8051006655ec339814304aa211c82d8cb310964d2c45c8a95126e2a2441c8f3524ce267c59a842508ea106c6a2835f10562cc41278b58908f19cc45c8a95126e211c2548b38953b40ec59a4847826a2cb410ac7c3068e029642e8f60806719cc09a8b2d014a211c59e8a9d1672085440a883b107a340c5ac8033006210f459a8b31048e03dc3b24215953a2ce409a8b2d0f9e01f403d807900aa01440298c551662487c8d58735042a416a54ec847167a04d459687cf153a20fc6818c6ba62a31860fa807e98932a2c6878f0d11c92a7648c813524c22cb2423c135165a1f3c0a1867300fa01ec03c805500a2014c4238f4f11762d043258b292a3e14cc82d8c49153931560a1825509521204a7489e498930d1c7cb83271bb1211e09a8b2d0f9e050c12a86730142028c5448a93107235744238b39068e24646c4903b166a3c849aa8b3110f22ca406e864b027d310632985171d7e34ca5a4ca630e25211e54a893709511ee6367925a828704d459687b9169a1f240a1933b108e567459f801525fe1e8c7cb9393067a228c59c8b41110a12044e08c411652191402695d7167a477cac64847826a2cb43dc8b4d0f92050c27488471232243459c8b590902368c254884b13ca278c97f87a32726352c68780f9114a2d04b458c1513822cf459882111651211e09a8b2d0f722d3433980a101462d244258da3167226740f78b2916a222ec5498d5d11f6211c09e86df16822fee07f967296a3190c324871b0df22d025a4c135165a050c3dc8b4d26761f2427492ff1f2e2224440939316720be45a084811bda27046208b290c8607b438e47b98f722a7609a8b2d0fb22ce433984a913ca29546a588b90f5e2d2409a8b2d0902381447e8b510efe20a439a91dd2c2d12a633984a894e73afc5fd47b98f722cd409a8b2d14e62d64229890f153929ce09a8b2d133a2ca43398a73098222ec45c86430c961ebc59e8b49293e102441f931517f529ce09a8b2d133a2ca433980a101462a2c5498d0f1aba29cc5988c4901fe04f432189191f2e527c425881511c647ac47d4c49826a2cb44ce8143165204d45968f97109631543258649167a31245a04c55965219cc05080a3108e04fc5a080dd167a312620488fb0dbe359a4cec347133929ce5458d63026a2cb41a387d90f722cd403e807b00f2015402880531e420f64abd82a10f5e21161118d3918d918c63e98247071a22946e28362828718c459a8a7300f201ec029807d00a2015482d86730916211459c8143133e279452a8f350efe305a616d49f153a21046644a738c622cd424588af168219cc4228b39028630b44f28a551e0a186474f48458c622cd43dcc135165a3e6460b46318f7218c423a8a728c631ee423a88970ce604d4596807d00f601e402a805100a6190c4228b3d0c8a192c5a08b29115e416c3ec951f0c62460459c8143133e27943d78a55169223f4498877f23ba2cc2422c6430f7211d444d8673026a2cb4052807d00f601e402a805100a631244578b410c922ca442287c9042255ec598933b18b20d340f58b59167210f44cf80330eaa4daa624c7b908ea01f403d807900aa0144029905b18922ce43218135165a01f403d807900aa014402988452af61ebc4cfc673133d312632187b9113622cc09a8b2d092a125c00a88b1068e246437b8713096e46043678095108a4e2c3ec949f02325634150499d87ca44523dcc673026a2cb4052807d00f601e402a80a300a2014c3dc8c4920b629cc4ce89e5095e3d6c59c499d8c8604d459687d9112e19cc05189b91a9622e43d78b4926462cf43258b2918b224c44ce8b5916622ce421e82710bde3a72539c67314e604d47ad8b2c989322bc5a087b9113619cc09a8b2d01464cec62086490c8a2ca459e8c5923a208445ac8b39166233d46a64c41826a2cb43e48673014a028c45d8a93152a) (ReplayFast.packedGroup 6 0xa748298afd292e296c57c829d00422c342a98eab15ea272c4d0803b006e00e41df83a907560a2c1aa82230caa3db42408b04918b154c14e8021208e2c322a9c55316411e4657c814115e9154e3c88af50786231457c87b30aa523161e18909162a00ec01c803d118a2c746a98a5b13964b7c64f8e0516022bf47908b04918b008458686590f9e20a439a936115662c2457e864b11891e4614e8779007600e401e87910f5a1ecc3d78af9162a01344f98a9d0756271c6238d53163a20a49254a9d88ea12048e88b0493e70ebc1db968715f91e4614e803b00721e444e38a9125be2c0445c83af076e0ef41e08afd160a2be42268dc68f230a7401d8037007a348c6238d531afe1e4458e8b15109620a44438881065a1f3c6a88af8933f1f3491b4909807a00ec79f48c5879e00ec01b8039007a3cfc70a8b1515222a4c6238d5d1aa604ec58e80dd0e6a20a47698b08853b246414e48478ee61ddc45287390e6e340c07583928ff70f6431883738f9e091c9bc883d1f750a765828913164200ec01e829d077a3cfa14ecb0512262c841de8b1506e62c244898b21160a0a7457e8021161a00ec01c803d0ff61eb43d98af90902196403389c71396311c54a8d5319ba3a6c58e86df15ea1cd47b895b68ff7244c5908553807600e445c8a911512311c41c9325292d0dce4898b21160a00ec01c803d0aa63cfc58a8373151220e43edc48100cd154e58283e7877a2c821b9c29d15fa244c5908021081222e445d87ad0c864c2c28b86630c190a7614e891916090a7601e803b12262c841e48f3f162a20cc4e189c7139635a46238a951aa636f458e87ad0e6a20a44868771164a088c725424f98560b2ca4d407b90662bf2010c24f053a2c442df8021007600e401e86e30c56286c50f898b197e343c6238a931aa62c741f38b210f661ebc57c8b150e6a20a490f8ed315fa2c241b98b2500f6243c7a783c916090dce32285bf007200f4355929315ca0dcc47343e7853a184c621803d00760a7458885bf00721b8c3158a1f188e354c58e824f0042184c3bc884b1226154c58a87b115f219bc34883e7054b233c1528888849f0a7458885bf004200ec01c803d049e2c84371862b143e311c6bf878f0f222c54394884b163a154e4148f22895313ec89a424f853a2c442df8613007200f4af98b090952154c3218021007600f46bf878f162a1c7c28b824f261512a614e8b110b7e12a214ec29d164200e401e87db0c8619943388b0915ea16dc1e192928fb70a7459080210c2600ec01c803d0ff62c2432285b7251201bc94987b30f5e287c57c8b15188e354c58e88290e6a527c90f87da8ff71af42e687fb109a2c74a63829d164200843098779007600f48b88b1524361ebc6bf8c47152222dc3248af529ba013457e858f15f11fee35e85cd053a2c8401d803d22e22c543d78d811e7e311c54888b711f6192436f8af5230253743edcb0507922bf214ec0210ef20a74b3080d10d7a173414c836f164a0ebc3ed94dd206a2bf458288331a0209c23edc6130f53244c14e86bd2cc2199c86b94df0342292c908402180421f545904673962a00dc68e8af880431eb43bc803b007200f44598021162216fc3e68b151afe154e52c853d93163b52277c0f5195e084402683df03da0d8cb1c815089533e148c543eb91461ce439b9320873f22f4747918a849f22644518643162a153c3b78773049e03bc584864518ee2c82127c8990b6a190c58a824104762bf4027824f16422bcc41483af163a20cc394834d2461093e3218645049e2c220cdc64303362c34322864916122bd4817824f9b62340a0cdc7bb0a6615120a1c35725f904d626d89f31406141440b855e8147190c38d40a1806635ac8e1810b29da23fc18a839f233d01f616582c302e605a42b4807680f7234439a930c80f343540858ad080ab0a645f040518d664062012c033004a455c0254033826a2cb40198b5500aa01445a2829d0cce1f6c03d405180662d54337807d00f22d6402886ab167a01ee0198b55026a01ec596405180662d5403e8135165a014459e807ba612244c1b78b39118a0f8444c807a80fb00cc5aa81350fae2cb2028c07d00a22d040198b551d0e34c459884810cae2ce203ec03316aa04d45968691165101ee598807916b210f405183b1090201ecad38e9c80f701e45ac843d0762499c6b8827080f300cc14c8b5480a300cc5aa8135165a01445ac890920a5014609a8b2d00662d5402883e116620d341f58b29075e01e459c843d049e27944f189b91a1e0de470180d1167a2b247934079826a2cb40198cff16a90156019855280a70ec46a64051826a2cb40198cfd16a900ce029805500f201ec03e8051006655ec05087af169a1eb40a18673026a2cb40cd8b5909522ce41a389191f2e527c4258b3f0f3e20540f7951f18922ca45a888ba8953014c02a807900f601f402880332af602843d78b4d0286095433984a90902279452a8d4b075622ec66e80ff0dbe1864b398b40833731644868135165a30b459c814304aa19cc59a8f3514aa279425440a180a6015403c807b00fa0144019957b0ce604d459680a1014622e45458a8915262a546b18d0f1072357449b819b2afa1c8c27784a916720d1c29e889f11b623545a28b5901f2391c78a875b25ae1094353891910f213ec59e860f1652)) (q (ReplayFast.packedGroup 6 0x4604267803b2832076437f40a586c6229c03dc0f519bd01be0a08b7f0ce2014e1af8b771d8a1b7c3718f7116f900de0378362805f00dc32181f724b605041ed80370c8600bc5bd864516fa00ee8c095812d6500e60fb83db12220eca01bc141007600dc6f78b88806f014c0a0803b006e00bc052807b14362a2c45b87ad0072034c5bf4039ad4200e2069c14107b6034c5be8209073634c2069c73f115e14cc6dc87a6807305045c080a50e7e00e44718a9b01a6174c9d340d380422dec55f8b7d234a4ab412980a080732e045bd80f90ea61d2401c8801234a2ddc1aa91a880f7029439f814117022dec0908d0f00f65a8447180f9211e20048d295ed16ed02960a08b8102422e0c9a18c5f0e422a2c5488c4700f60fbcb50802100662e046878abf11ce238c175881501f21d1440081af16ee10dc4a1407b806600845bd8abf01fa2dfa037c6710f96460419f84f080a7050401d803707b60e3412682f50f9500f63539270807700dc1ed838d071e090412480e727b21cdc9764037828200bc2268b7706aa00dc9bc814108c62e242268b7708c21094459803b1542340c6a588b70f5a4334263403b8a2a239447388150d4e570c76493f103ee19c46f587150a8a1bc4ae340378282118c5c49379084a0f6c01b8b85007622dc5458d0f2d42239a01dc7ad268a217441684c68073203c9a240379702391c39187d115424d144c085b5234a4e9c85996212bf100be0a083db259e19b407a94ff281a2df46ea839116ee109417d937917120d54518851316fe183430885bf1146227c07786a70b2a163412088e729262e048d38aa08043154c590803d160a008401783c107861e42017c0210aa60f9c59040218a7a2a2441c802f00422c6433280370e66145c3dd93bf0ee603bc120807a806f034c57c853d1522348c01e8b05005e154c590803b006e2c5402987b515fa0a2c1468223065a01bc1cf8039114e2bd407a883080df01bc592803d160a154c59080211632139c3e080a4873f14f45488d2301a62be40298afd1516343c0378b25005e00e457a802329b900e60698af9162a14f45488d23006e00ec2a98b210f6a0a2c1168223005e014c57e8665007a2c140108b190242013c01c8b0d0a6632647508f830df24de47da80cb072500e6019853d152635745458d630aa62c840378b25005e177c01b8039155619241cf813d027622342df818b181a2d6c87d453d8a7a2be4069c02f0cca00f4582802116320d1c48c8f97167e07bc06986c7a1261c6a29ec53d0f5a154c590802f00422c643da8b150e66362cb3e8d03007a2c14635802e8a7b154c45c8b20853b0d8caaa406f80de00f4582802f00422c6454c889f27a101be0378af9007a2c140cdc911185901be01e8b05122200bc3688e6916022c542a98b21007600e43da806f15ea0f5c89592de80df00bc3688669007a2c1448881f70e39014e58a855316421ed48cc403d807a00bc2a98b2100422c6402989cb152a2ffc5088b150a2e066a01ecaf9007a2bd42a98b21077a008458c803b0072120403389cb152a337426086df0ce62c32029c55300de2c8201ec553164200ec01c848100ce270c687802f00a62bf401e8211145653741af8b250d4e34945804053807a154c59083bd00422c6441989cb152a1f0c45d864300a622bc08980411b31014e240855316420ef44198839005e2c34698805316222c9448686c6807b154c59083bd005e00e401e85b5114e10242e6841516222bf4419853d139100be2a98b21005e2c14584829d15ea192c1ea88bb151220e4037c03b00721f6a017cb090aa62c8414e8af50c96399c0178af91612008458c8a891ad601bc3398f97118b1be459f429d853a00bc57c8b0900422c645448d6b1f0e01ba14ec021163200bc57c8b090aa62c847c38b0d1e9e0a74582814107cf0edc57e429d8aa60f9a017cb090aa62c840108b19005e1ed458a89a115a20a745448f4f123a2c3214ec55316422314582802f0f6a2c545848021163235ac14e806e95a3154c59088c5160a00bc3d682791612008458c8af5009e3a6c5448d6b00de2a7629986590a99231601787ad0aa62c843da8b15134209e45848a9d15ea192c46288ba95930d147a148c580422c6439992ed0aa62c84325803700722a245498d6b1aba01bc09d88c5115e14cc89380d115fa1e9c4328dd720e2515254ec021163209e401787ad0aa62c843da8b1512122bf44d0883300422c642a98b21005e1ed458a8b091392262c48e806e93e759ec59f406f8aa62c84586864500dd24263998dd7121126862a983c116412426976956927b100be2a98b210782154c590802f117123162a98b21006e00e432591ba805f00dc01d8a911a460a2c146832d1526357454488390aa6008458c803925be327c1d483ab16022bf41a5847509022c1422688c501860f6c01748c584462c04582844d006e00e41c991fd01a204ec57a46738a661f246018c128aa700847298b1880a700cc2408b0d136a278454d803b00722aac6da8cdd1c0e30541a683b1087a014c4e486e3031e28b42c48379131643ec2f7806e853b120488e40218aa60a740108b0d0ce6231458a87b120a62be2339c021161a154c14e86730e42411c58a4673a92e296c4d088c5121219cc484949714b6272c2a9829d00422c3467183af106524260108b0d0aa6) (ReplayFast.packedGroup 6 0x2f4c5e88bb3172230bc9848b6716fa097c11787b1024a44021eec53d115622b400c86671132182c0688cf70e9e16fc89083dd17722e345db937316c60d3439081091a02224a1eec8990cce182c89088ab115a00640688cf70e9e16fc4898cff112a226c984804f0c562e5c5af8b7502120efc12f83dd13960ea41d5815508ea4002315c04f0b7e22ac3448a2316da04243154a238d120d34027862b02122d745b5822f0e423632315cd0107bb288c1ee862a9a030d3444a889b19b6272c1bc83a71e0a109423a841d0ca91d3e3338019115a22ac44c8bdb17ba2ed45c98c2f26121a24b278b7f04be1d3a67fc6df24f933de14c8cfd19ba33dc3718ad7181e2e4a67ecad317b2303c5c84cfb97e22fac5f18b9d0e4216fc1a6923111811d3e75795dc828704241df83aa804300840a140a180420282019c0330e9d000e01080330005231e01988c687d300cc1f44cf5806649024ccc02100662662674c0210066499207ec021006603f2671c0332631337e010803319f532f6010803319791d660108758999f008401995e8996b00cc0108ce8995f00cc010937e995b00849be4943806600844a14cab80660084a1f4c91804200cca464c8f806600849f34c77804200cc8e34c73804200ccb234a07804200cc50349df8042277a214c03308512c4e0198021162531ae019802121290836010803304192a0e010803315051e2e01080330f15315601080332011138e019802109c5311601980212321310e0198021240130b601080332431309e010803324a1303e010803325b5300e010803322912d66019909e96ab00cc010963486d300cc1b44b5180660084b1441b1804200cc0d84b4d806652e25a2c0332a7d2d0601080332be92cf601993ea967300840199518966b00848124b3180664182596c02123092ca60198021281d2c96010803326012c86010803329012c7601091a0963300cc9454b1580664aaa588c0211f5d2c36010803319592336019802111990c16010803306092c2601980211bfd2c16010803320552c060198021222d2bf6010926c95f30084019929895eb00cc9a04af380664cfa568c0210066494a0dcc03303712aae0108033202d28c601090649457008492f49bd804200cc4de49c98042491a4d0c0331e0d25d6010803321d525460198da6929300cc9024947804242fa4a2c02120d924ae01090c0925300cc0108d3c924b00840199110924700cc010902c924300cc87d44fd804200cc27e491f804200cc80e491b804224a2006c021001921d601089249067008448f48318066008481f4801804200cc82247db8042248a3e8c021184d1ea60108033181d1e9e010803312a11e7e01980211e49016e010803300b51e6e0108033128d0226010803301111e46019892a8e8b00cc4a440638066018a348c0331289177601989208b4b00cc71244e7804200cc6fe41378066311200cc8ad115604dc44a889b1132225c27396612a82199c2d293dd2876177400c82ff05fa0bcc20d954127be4e5c8c9850902f1177645688ab026e2254aa084e70b4a4f7433396612a8659dc9ef81448b4b22b445585a50d221f5c3d445a58a7a22b445581372a82139c44c94c72466013c7ca45798a26165a2a9c8951136225c40888131f62027c9bd910a8a7b1a44617814489e316c437f44e78d7a04da269c03300422b4c5c88b7d1766471c5ec44619e8a2fc21f3c44d1b4105065f48bcb17de1c842dc814087370e6c5f443b38f8256fa1cdcbef0e420e6a1cfc671257d0e6e0a08bee872316fc48d417ba62a05ec0964381a62a19942bc42d1a62a463a14fc5bf02ff1b8c65a4141975a2ef4aa68b8681f30d545d640d38fb2151205dcbad174636745d0408b889a022a05bc3db007500be1ed802f007707dc330803b24b5029668d807680f719849d38533153e4fb439f940280df00cc01089cf06aa305c762848b1e0a17ac95385a5203a022405d80b7135627bc7a8840705ba436a029c66d00a500be48c802e807300cc3228d2f00dd00be01c839b253e16342ca86cf0d4e19c40fb871b014a00bc0a083db01f2034c212807b113a228446e92ed053e1eb40bf880d1b260e440688d13042d0a7e36f8cf1098d085e5ec8daf179901ee1ed80a500720e6c07c80d300f64a7c2c685950ce207dc9f1871b00ea085c26385452c66457437f814f05a2217414f8fe7003e4c4a168c38107160b4489d852d0f361e7c11080e6842f03e41ed807b00720e6c94f86cf03ee19c438d86df0b1a16543538075005e05043d687c10f9a0e7c10b80d1029e075cb1c811f26390e7e9c1817fa21621d40ec84d281f30f6c03d8039073607dc338871b0dbe4a7c2ca86cf0d4e01d4052802f028222cc22684cf092e00542d891d7110222c43d687cd01f2034410b88d902fd085e10b8daf2079085e9ae8bd282ff11341ed91fd049a177410b40f982fe03e21cdc67126f2014c05281f707b6496c069957106be4f62146cd6b10723c145d2928d17410296052916e851725d495340f986be0e540a78d93039e1082052c3db0de61bd400a807b8ce207dcac0925a80df49ac9a04053814a503201cc671007100be1e0802e806f0d8c453866d00f500be017836306be2284453814107b607dc338803726f211841c0814f23f6014c5bf86bf2b2d00de01b806e81a719c40fb891924b6))) (q (q (ReplayFast.packedGroup 6 0x53bc1e28bf111aa38e447a43c58b120f148f78a8b1ad2358c1178adf087a208c1bb921306fe0d441a9875f0326309c3488bc712ca137c071429997ca128414c84609a131a9c5f2822f078a09e41b584a11eda485c5508d091ad22a2c47294531ee9342611783c5242642446848f7597de0a645f84f6d97ca109421e842717e22ea414c88d517de4244746882b11e93d4e1a28b469b8f0d348fa4a378cca2434368871d0ba250f487a8dc703ea2d0c03b8fe9146d137e7a98be5045e177c1e78adf11722a2c6b18d0f1ad2482c93180d92c6e018c2d28afd13ee1d7c281834d09bd3d4e7a981210f9a43a47adc7cd0a2e19947a2854f048a013a7a9cd03107e568c7a2c7cd0a2e199498a8a732cdd3c9e0788a4b18cd3c962aa86a90d093c8e32592489e3b496c526ca4d1e8521e61a388789e2307dc36886690f7243d49bb8dc69e1b2a2441c8a8b2076095c0374f078f5e28b417091469dfb194c9f74ef392321f3c1a3959125a53b86a5981749dab09148744ed391b2561a767c481181e0f8406885b50c153adea1b8eb589023242757cb2f23c61e7a755c48b1d813a3e5cc80dd16dd259e39f873d01ce57e2205c2c908150e6640592d5110d0c9e1a78b21078e00ac91a8ad284eb08bc71340fb869a120407d427384e609d49cb832707310386070887512cd39a601580270bf535366a685049ccf3dec5b74e53816206140af416182c234ec3d44e4f965a1e9a71ac0dd01f932b64f78cac8c6318c4660851526f138ae21b892287f70d741fd8833120a1ba43d44e258fb6269a62aca1b197e39fc2fb84ff18a9385e0b9841c9c2b2cbc18a87a8863f0c7c0f14e0995f216921b0cafd0ebd0c7e3cd898684330c7c10c408f86c2023a701c9a50f5137fe06b80df07b9246e48d826490a321444a84dfd95162a2477c8839167937ae3d9878b11793756731890d0da2190c8ca8d869ba31d142ee89b3127a461a1f5c51707d63b4a662c3cd1989371e8bf8d149b8b228c3054d81909636026dfc0ef0c1536f67538a8a9b731d144d94db18a6215326ccca3113dd33163da822f1989365e21e837f242603443af84fb28ed09ee3d78bd0827b365c00c8be107a622ec54a8937151220e42428f4b00d604f447f88fd179e12bc25688e10382212c1d583a704aa0a0c12f827b111e2f746e188af25fe2f6a09ec01917c20f4c45d8a95126e12140a38ad71516343c3148d4b160223fc0e0806b1b321e444b3813d0b49369e9a38bdc827b0f4c45d8a95126e12bc5498d5d151220e49a683ab074e25141408359199a04f40704d9980322f8445d8a8910722a2c6878cbf0d66238c2c394750be9365e5e78cdd0dbe23340e2848317ba23f4425934698e310fc59b8c04849f1d0c127491391b201d41a282c318e2510a00cc913003249a26c6c35f2521195e4488c6f1ad6195a6bec1ed25ba05326bcc7b71b2d35c61df8c389ac332bc2d24d5f9992483a319d0c71d4232643e088630c65356642088f69aaf0abc1568cb49aa3096c1b74d4d80c627da6a3ca010b4905961b081649a7b0f7c9e24d2d8122182a409c73b1025285e07a8a17256203ba409c86710250aeea4582ba946f1b644208578882b229c20a46db81ea0f7c12386da8a33146451b4d1d80e2580c17a8c669a37500c0a64d01836212b267dc0f70cc6543c03b4cf78f9a43a2617c66d0c212d663288bd894971cdc39c80e6946f20f43bb4a238456110c7a349c995be2134571499784721e5a48bcb6d0c922f4a467cb6b0c922f42459d2cb1c6122b60ca892091572fcc1db8b988faf4d1460647d58102238a3acc0f912fd1d3e40f881d0b491a268099529170d0c8600a8d77064255b2337d4030c75199e4478a8910720f043c589c91f461e9a32bc3a10c4d18ae0d7815e8a7b042c1b7c7db0f4d052643a897c82473dd45e34055946e2f4a00cc29900aa30bc00c827900aa22b4455804f0cde245c3ea8eb51f2a052452585ad09921c6a00cc055115a0064091836f1f862dec3c292d086df015400c836f27362dfa1b7c36f00aa048c00c88ad27362dd45be8b892b863a1c6178b5c86df3f7402a42a584be04241df81430752124c248888f06ae0d644a8923e828b28bc55086870d0a3b145ac40558246006402a8bb1115a4bca02ac01911660a9402a80192c962ed456b836f115a048c7b18be307c205145c943e187622c0452a8b24854b048c00c88ad054a12045d982992b5a05145c68e870a7a2d8a0a2c66f12261f540a283e1119d0a9633788ad115623f442589130faa14f415243dd8fa216921b7c8ab296e22b400c88ab132e2f72092c79f0b49048eb178123024a199c0a287d50cad04963eb83e106dd048e29e8125262a0a6433388ad1156048c56f8bf117a62e5c5b68b5107ba2ee2091c125262a199c09183dda6120d14027814992261f547ca8f610b5e0522091c667024a1a9c98a82d702460a6445583dd0e42529456d8beb176e2d445b543dda6e6049498a86a7003222b4455889511360f743a78b8d16c61b8c2df834d1d82260423a8543145e3adc91343dd85320f7492e8b9287bb12041ee8d312c9d0f762408efd19f5048e14c88ad17a22f645c88b67076a0f745d9848119fa3bf421e81231d390f761da8721115a1284984875916f9049600c8667115a22ac44c86070c1613ec0688cf707ba) (ReplayFast.packedGroup 6 0xeac5d282551a0e176c00a849505920caa683c8ff0dbe23f44258bdf233a369a2edc49311fe1b7c7a68bcf27f62da40e08c791e0a2e9422683ab11fa212c2ed8bdd04be2dfc1a3887b285218c60fa8fb08bb71cec7a68105179e0eac45790b887db0f64318401797c60fb460f8bdf002e2f6c00c8be108c637cc6f78c5911422da45d29297071a0f645bf89fd17ba176c6ea80c28bb737cc62c8ba500322f844fe8bdd07862b546838a8887db2f8c1118c1f17be005c5ed872308c600645f08df31bde31645b48ba507860fb45bf89fd17ba176c683c83929c20ecc5e745db8f6a29145448ad50eba205473180c287db118c43d82430bb5005e4888a991142005c1248f43107649c200bc01708c600645f09297071a0fb41d783d907b62f0c5bf8b6909be2a2479144df974a20e400c8be109be0d542f54c9f81de347c6964c8184720e2c6df405383ee19a43dc937900a50d06425834098f300648028be094e71c841f78942947b0d1c9824931848e118449843c580322f845bf900b16d228f41d783d3079a2ed45c983c517864cb43d687b312122f7251ec019147a2f821f5c01917c22f3c1f58b7f07a628f67a788b917861ecc3008bdc87d700645f08bcf202a3d3c2608a3d17862da441f83ea947b00645f08bcf11763d3c3218bc3262a29ca4cecc7906ae0e920ffc1ff056525661ef87d32bdd13f60c88b148747109c1fb801917c20f242508f2b1cd63a7c69f8161095a12ac03583090f3628f427e83a30ddd13f600c8be107ee12847958e6b084e0f2474f8d3f02c212ac18484ad00d622ec45c84fd19be26fc3d98f4f17b62f743008bc282c3109c1a789e513c626e44e7837907fe511418781bd016206140b044fd80322f841fb84a11e5634fc74f8e6b084e0f2403584fd13c612ac6578309130626b466f83330c9201740f144fd884e0d3c6b489cf06f20ffca228131061e06c21d1c4fd07451df64d6833289fb00645f083c9174a0d3c2138a8b1ad20de454a8937139e128479586ed095612b4a22818b145602c487f43a990ea261a1d1ce9f174904ee5ee8a8b1ad2343c1a6901d1f4e00645f08a8910720d342f5941f176a2a2c6878207197e177c56b8c9f04c204ec3d4847f215613f209dcbb5193e0e8c56b801917c225645bf8a8910720d342f5941f1516343c1038a91188e0fbc69f888d075211d409d90188747098412a8ad700322f844ac8b7f151220e4a0f834d176a2a2c6878207152635742ef877f0efa23f44bf899d0746251433a8b69190204e264fcad700322f844ac8b7f151220e41a685eb283e2a2c68782071522311c65f8c9f1a0e35bc42b85a11966354c5ed891917be0d1c41492ee9a0f177c3cf87a90f36169423f896d18a6238c85585871e06043a4acca8910720d342f5941f1516343c1038a91188e001465f85df0f66288c12f8d491a0e1ea44d2847f056e42ac4ac84fca03b00645f08a8910720d342f5941f176a2f745488c471a46192c80e8b7f0f66097c683879f127626b40249164a03b2a2400c8be11072507c1a685eb0c8a337c23a864b203347445b4501799d226e452a82710bca2c9248ec01917c2405445c87ad123a2dfc0268f8707be2f748d88a118f5e2f6a48ec01917c222e450887b317b624745ee501580320ef45f04a8d80322f8480a8a8d1541405600c8be10d66405470d8b92a02b00645f086b31a4a2e942be9017075e0f545b49565202a2f6a80bc01917c21acc6928ba506be128445d8a8b197e4054471849b17b620542c38bdf0bea236439a8ab30b6a22445bf8fc517ba592ca37501580322f8441085010d66238c5508a491dd2352c99a8e9b14222f745b48b7f1f0e2f3c32293daa01313fc3a8802112fd40161db83c3077a2e4c5b4802f1769400608683a7038646f27f6c8bb15120ff4629812487530e8c47f8d3f0f3e169462988cc84070d3445d8a89107217ac5458d691a1e27bc72f820707520e9c09d8b6718a64a4c4a491bc827722ec5498d5d151635a41a680dd1c4e333409d827d04050d961b292809fd3106420e88951d7d374e59f8dd28c0318049e84fdd967e4bfa75fd579059d180628b957f0c02199498a86108c033afc3dd87331b16180428b8d0301e659ba6f3c8bb151632fc39982411bce1dc427d88150bf230140688425011d3f1e11d87bd25453f0e42e888481db03bc303860b0a2603b403b4d2d81de34b2151c04d05465764134801501d235f271cc6af1c713eee68183eb8cda0faa7dac98110613ebe68191ca9f3741bca354f9590962cfc48286df0dc6252c5eb4f85907644c43db824923053dd65e585b914f93536a8b960e800300240008d4c9edb161c67a4e39945e2a84b3f4c7b98f628c223ec26308fa0e9223fc47f0d5e1aac56785dc88ff2b5c5e186b30bb9104e54a8937151220e423f81b3095906d625581b509610fa65e186b50d66343c56b89ef07d22392101c6b50d6635a465f85f906f60de476682030886104c3484d09879e0374476963706fe0d443e884430b49285e54a89371516343c18285a50bba23f465789852c1525961e987b304be22e460d806691eb1104a6d44df96d22e941e194e109160d5494a8cde88c3292c9e543c58cda285a14cc3c505322fba1e2c27906d612849a283c51ad22a2ca2943c584f24d14684881517ca08bc1b586a70942)) (q (ReplayFast.packedGroup 6 0x2dfc06c8565098601fc93e81ef09e1130e5b48017172619d426145659232036442586590d29130e00c8be11786192c5498d5d151235ac5488c47151635a400b8b93079a03644258ad7179e3d8ca868daf15d21acc35a810318d63422229c91901b2212c22944659232527c5bf80d9109600645f087b317ba114e59f81ef1a2e1c6219dc01917c2005c5c9949f16fe0f3448c846521ea23dc94f842508a6119c5b48a37174a2f0c1a7864b228635a454588bd15aa1eb45ed833b113a2a62232c01917c2005c5c9949f16fe0f3448c80d90da23d0c5e18465068a222c3d687cd0f822f6c5ee8565117a192c3228b69179e07dc8b784c309a1159639080d910964e3226fc3470c8d130e19496b2826f3c1494a8101026d0a361a685ea8277070c18888cc81b3005c5c9801917c204ec2618be309be03647798b7f051a2f7c41487350b662f743d98565151600145d28f7911b235144048aed00fa10741b38c070ee90a3609d84df01b23bcc5bf801917c20a342d98bdd0f6617cc2b247cb8f9a22022f9c28d0b662f7409d84df01b23bcc5bf801917c2176e5488c47229916ce06c856f92320f163db8880851b04ec26f80d91de62dfc2618be318f200645f0801717262b5c40a8d0303020a343d9816317ba2f0c39990c70a962f3c32283c518a630145458a890886343c52f8d6b29da16942ee88e309774ab457c87a911f623f418684b8851b00645f084c317c604ec48c84df01b2340c0fa84d1067e205463c8017172622e46068a8b15121a9c65f8d0f1ad61c7438c8fdf0c861b7cb5983151ef62f74300929f051a2da206ccbdb0ade137c2618be318f2246409d801717262b5c7cb8b7f045e16cc5458a911512358c6878d69000a348c41c951b174a2f7c18392632416176c06c84d1065a0a2425d8815194a1d7484288e3111e3b3445644bb91021f0412f8bdc81b300645f084c317c631e400b8b9315ae07dc0f78b69002a03642cc84ba8bb7246453845b3802e2e4c00c858f17c115be00c8be10f6a15ba2b2cc79003222e45f044df884a130c5f18c79123200645f080171726137c40a80650aca2f6c68181f508a21c745d28643162d15962b2856f9f2e2dfa2b2c4c317c631e400c8be1002e2e4c3da8fea89bf10942618be318f2246400c8be1002e2e4c56b8881110e1eb41a384c516fe22e4689894115161a9c5d28d0f1ad21c749aa88e50c8615f43e68bdb045e482c91489e91f5628742f989208987130c5ed883b0f9a506a261c4c3123204ec00c8be1002e2e4c52688f7102a20ac6c38bdf03ea1c8c26784d10e3a0ebc1a3864316fe131e56a87b5045e39c2261c91900322f8400b8b93084a114c6648ba50daa210426388870f5a0d1c2628b7f0e3a0f34117864318f901f616482c300fa00542b2856f122912ee2d2941f0f3d12e63f987f50e5e16042ce8d470ab904ee00c8be1002e2e4c1db891900322f8425c8be3027611d400b8b932852222440a87ad181a22e43538a89107223f447f86df0e320d3495392851f4607dc6f28cde897304ec23a9429149a361c6768f908657125469b413b9c460d1c5bf8345097212cc25d801917c2005c5c984a115ae1c6c38c864326be1a9c98a8be3178641045458d0f11c6081c40a899911022f6c3db813a851b2f0c63c801917c22b5c5e78f63204e521c7f6417d97b61ebc5ee416380322f843d987b517ba18045ed4017923200645f08163109623ec47e8c170dbe11d45d2844d06822dfc00b87b306562f74438917d167d005e48c801917c2005c0b1884b11fa11d460b8ba5089a0d045bf88fb0dbe31e445c8a8b1522343c623828d02fa30340f78e8086830d1c1ec84cc86571eb4226835f1232005c46f801917c22dfc3d987b517ba2f6c0178b3f0e6621746c5804f03de4bb43b895692bfa1c6436e824102da3fa2146c16300322f8400b8c7911720cac1468b7e86570f641a0428d80322f8400b8c7911722a446238a8b197e058c42588fb0dbe305c48c836b094205f40f787190e361a9c32c866511ce2f3c5e18c53007105f68858b3f0b65058e195828d00322f8400b8c7902fa22e45448a8b1a1e130c3e584df06be0fdc5b48a91188e246425088892852205460688e502c62f6c79087b710522dfc2d9cbdd1a922f7a0b1c1951ac60dac56b85b304460b9c58a844716b6275c446888f0e4e1c944bb87d102c60404a6a80c08b6731b43e08bdc89871094472881528510a9641085dc851b0d1c5bf833f068a00645f08c7902fa22e45488c4712320a34b598659268e1c6c5ee81f503de352403b801517be159429785b2851b00645f08c7902fa22e4544802f09be0fdc5b4834716fe35ac41c8a91188e2a2c6b1891915ae2f3c324828d11021f043e68bdd17b62c3c152428d80322f840178b69179e19241a38b7f068a005c63c836b09422b5c40a8c0d180a1a9c0ca828d00ee3ec4681857d17be2f6c58a822d09850a360fa8f9100fe1b7c7b18e8882fb246400b8c7900322f843d68fc9068e0cfc5bf87b30f6a2f745ed802f1bae1ccc3008e4d224e013c44092ed178622ec5e7964f1ec657f4681882926f22a241468de72aaa05b47d484b302f90cae00c8be11e9a124c5e788fd11fe212c36f832b1f920d1c5bf87b31b4d0cae00c8be1092623fc0e088fd10963d345e781af18f222e454488391e0a) (q (ReplayFast.packedGroup 6 0x2f7600c945097b7006488f4bd7803253125e7c01929f92f2e00c9472978700648fc43f580320fd25c3c019170d2b9e00c8ae6977b00645de4bb580322fca1f8c01907e10fce00c83f2975b00645fb4ba580322f5a5cdc01917952e4e00c8b9a96e300645b848b1803222c25bfc01917dd2da600c8be8969f2ea479f8ba69683358c30384fb26692c3e11c922495af00ac56d8adf159e2b4c3d79374951b1a1434581bd258129c62af868a948f00645fb8baf17d657945c44141803205021cdc019073528de2df9208942f1c943938b4094231f64ae949e98fb20134338921a93af00649b2961d177926be00c8bd7175a38fc5b8405595161de41a68dfd00aa27ba4aec01917ee2fcc5f484a312b9266674695df1516297c3f98b8517ce42445cc498786a615924b3c0d10359250627d8b4e923b0d9c70b407d901601f440440e581ca033a48ac05b14ed244e32585f50bee036c61348df80322b9c5d68bf302ba05642b247f5973e2e2c5d78e1b0b651dd61aa923a87070e0c99747698fe6355c3f84751914a259a177c21305dd1c3670182b28d2b419c6a94675a4e636ea32ac21927821062022c5950089191e4048c070ad234cc03b463999fa2eca312c5bf2a721892239c1ab08e50d963a183648c5f4b2cb154225844a20ca2f9c34f02b62604a9245d5804e00a41bf437d81c60df22d9c655175915962ad855507b9152e4db81d089e30f2438644c38e8635ea051c95106a6028a253c58716610b6605990c480df11ec51584a71a76177416c910c800f34fc1aa806f000e247a23fc6630ed2538a231c65321cd0fae95a87a887d322343a88daa86db0d4c3ed433b8baa500a126c44d06be0e4c1c783d904990b5640f84351809072e57c8c16837f118c31c416383be041409c4083837e070c8e1403598e610fc8b1401785aa4222001c01917c200d400b8bb5077a000c5c9816311762a2441c848101062f8c6f98c59112a23445d2933d17be0d5479a884b1c0a2154953825517ba337c97f929d0e462f6a041c017176a000c5c9848100322f841de803502c622ec54a8937151220e45458d0f0bbe2b5c31488fd19ba34fc0e5843f0106184c7a68c530986285c09ec3131cf5020e00b8bb500322f8401a85df077a000c5c9816311762a2c6878a95126e120431481cb087e34fc66e8ad7179e04f454685a50bba32c44d786ef010618ba0e5c4ad11ca12ac4738a2d08fe28aa0b1c03500322f843228bcf002e2ed43258b69123a2a5449b8a8910720ef41b6848111fa3374425934717ba071466f806b038212bc4b28067065a2dfc12a83df2229000e001833b17c5000e00b8bb500322f841de803506da2b5c0018645179e1204674901714aa2f745fd88c08007005c5da843d069a00645f083bd006a177c45d8e1b180a2a2c35a86b31ad209c472285e905d2000c1f4403597860db400b8bb500322f8456b81cb17ba0ef42e88be32c96058c5458a951a96343c49b8c451c0a23f45c98bdf10960fac35386cf262a239c692882f084a2e9446c835f058655640e8880d0e8200d21f5c01706da17445f18665176a119438a81dd095a10b45d281991fe5058e00b8bb500322f8445c83eb0f5e058c2e58bdb16fe44f46208d0309e24c52076c0ef2c4a03b2278c7d31da9072e3e0801917c2005c5da83bd178618045ed836d1d422f3c3bc866515ae072c5bf816309e22f8c8f78a8b15222a2454a8d4b1a1e348c41c89371d7a592c6748f4d11fa2b8455c8d3f1726212c1b1854b102a208440b88850f222c241968987215e45a425781e3025230b22a5c01917c22dfc00b8bb5077a2f8c8f78d4b15ae33a45c98a8b1a1e2b84b258d631786058c66c88e5115a10942c28e4123f113c61b685d083970db40e585d117c5072e00b8bb500320db47508bcf0cca2f8456b964b09e22a246a5883919d223f45c9884b09de2da4b278649014e019c44882552bc6072a278c4f10032005c5f08bb5077a0db47508bcf0cca2b5c45d84c10c322da42778b932b4233a2278c0172cb5130e63c801917c22f3c56b854b0c8a18a47f6446581de589469643eb98f200645f088b907d628421d1c2c90e6a3d5a1b6c0171b2a2ed219dc017176a0e8c62c8ba485731f34444417d9be6227415c40d9887a32441a693708147170c4f7401781b200645f0801717262b5c48c80a3102a114c5f18c7906761a9c26187191f221c4c0f7817d1f62340c3218b3f11722f7c5ed8e8d180a370c5ee8a8b06ea291cadc88ad06da179c882445390e224644208d8719921b5c0fa84d10e320ca40ec85b100290cee63c80d9014621c440a891900322f8460688e31542352c45d864302fa1c74b19871b00ca424c9c784d082fb028c06c801917c207d40f78d03167e05f2051c91901b2005c5c9801917c2527c5bf83cd08a61a9c19d87ad0f66058c5ee8bc3167e07bc23284c31c22028c33a8ccc8987373406c44658b6a5aa47b1433b88a61a9c19d8be3293e246400b8b9308ca2a2c65f8d0f1ad200145d284f109864c541a2844f11c6222c3e68913010113c606c884b1a2e45ba261cbc300322f845bf83cd16d2013c33a8e0d0c9617f44488f6309f623b432c854f045e1f345ed446580322f8400b8b93293e41345bf445380322f8400b8b93293e2dfc1e684651172114c5ee846512324a7c19d8be3293e) (ReplayFast.packedGroup 6 0x6417a87c11115006644a88a1113a0e341fa80191b952a7e20083ff02b605643f182af0b4a2414373879e930b16cc40a898521123cac5de4985848e09041248bbd01f216cc0d38b9b176a3f147c28bad153e0d8c21689850bb21d443ef8bf29f8b2ef423b8f24930b2ef412383b9048209242d98477034e2e6c5da8ae70e663e145d6881f103a10b454f92ed00ee060407585dd130a3d5c5d285b7203a03fc08493d5019e3a74355816e9eaf0ecc7e24a9f975a205476487b7177a0ee423b8ae70a1e2a7c03b8ba5030216dc3a7901d021a3d5a80ec7750f331f7c60b439188ea134426681f707e5073632186510cd22e941c88b70834f20543328cf717c62da42e8890d150e1b447318c59113a227c4508d2b0e3a182c0d385b30a2614240e682db1abe003c98181f92d120bc417b8bbd172603a45c382211116221c3cc8c7ca0330e3c1c9824707e9405e27d91a89f930d9c46b80152b3a55e47e4501592fe1f7c47d47bd8f7a21944ca50138f9e222a805c3432c0540166488ff5982e16ca60cc3db071203143b8889d1831292e5c383af077e1a245b8844d06be55941c78a4b25d93fae6488c169e63122c7984f2f84be549a386c7391e5d1b36186870c8a231cdc288876e88ff1f3c1238ab308fe1dda365c6cd0d953f761c7838d018a0bba19dc5d70c7642a419d4fc982f2108a7ddc5d31f893ea67648f249f4f32447cdc80511f93e5639992ec9f070d345c94f638f5a1edc7b14f75a0d2023a7b4c5510d351b2e365807685df429c71882ee9ec735245bf4f5ba33a2ed27abcaf911f91bf6487952a80f71f0403d46fb8dfa1bec00a4f4591a623c447786cb19913cae23d8bb51e4b46745bf4f038d3650540014efb8e7e5222214c3ff080e10a477d4efd82b605640924efb82b61ea2779cbd9175a36745e64ed581021e3267bccf71da7568c7dd4cf79eb63d1441f8cf69d9b27b4a9b8a7d06b2159450b4e93887e1772711c6450ffe22da085c10b1065369e398872f197e27b47398e7f0776473c0588b348ea316e49268ca687730ef41dc8b86854735dc7ee4251869e3da20ebc7330ea1047e5d98bbd0c86355c324860116c60e5c02684ef0a9e144c11b931500ee07cc6d3871503ae457408f833d04a2388a11bc3970a62013475e834305460bf411b888501d235f459f4deb91a637ca643c1f30d861c5262ac6bd0c0d2a365d98d57176216dc8824647911a191a106c88f0419173e37185ce8a4b1d04292400b8f62002a50bc8911519195e44786569213223c76648dda2962da23ddc7bb121101f6261807c876322bc1d848db915e321a37fc0711da519de33b86fe8dbb19dc46e46a38cee1b7200dc6770035007633b801c8aeb19dc2ba457b8cee15ea001c6a300051a6e34d80028d3f1a7c001417982f2000a0b7c16f00051a3e34780028adb15b400146c58d8a000a364c6c900051b3636680028d271a4c001416b82d6000a0b8c171000505de0bb80028d331a6400145678ace000a365c6cb00051bf637e80028deb1bd400146f38de6000a378c6f100051b0e36180028d831b0400146bf8d7e000a35ec6bd000515c62b880028df71bec00145638ac6000a2b9c573000515ae2b580028bb3176400145d38ba6000a2e6c5cd0005234e469800291af236c001466191ae000a323c88f142d021635580848b9f16fc62a45258b9e191a1f0c48107c1002e005852482a70f7c0a943a198de0e822a0c6610a81152e46c854a851b0edc1464327884e0c9a1e0c3c11bd50a563e18294969f2d3c2d94e2b886a38aa03dcf8700f50b7e48c82de842f085c5d64909926224226bac0731ae90f1e1e38e929d73192cb3a4aaf955e2e4a750c7c124dd3a06af88b9a9cf756d45d640e58bae039256bcad715cd01f646c807c85b7199416d4e71915e47a2726c7cf227d0eee2dc8f2482c70eec0b14dff8f5e451a6d0c0271bfd13be33884ee826b161c09a45459b4251721cfc39f0a8931ae0148c6a9c83244495741eb8f9207aa613c02b184d388e3e495d8969b00a45a64e1780ea56a259ac02b1669384689c8ba49c07184c77e4db18f8236c2190c73906410ec639e93ae84e30ec413843e786be0f9a6fec5cb2c250b1604b82c49bcf194c75c4de590c6475a136c89904d914e63998538834b01940d24dd58f76532a542c8631509321e39d8c869b9b19949e14dbf87b258ea6ddc7bb2bf936a63328f829b4f19a477d4d9591b244a219bc075066d21a639d886894d72364aac44c391b2130a231c5cb08c524c61ef8930919f233c5b44a3994722b9a48bc91716fd20d641a8a6a92971be44a54c898e7e32226c5c8af276935ee6c392e29adf1ccc8914d57ac3e2ef26a3d44d175934de6d48ae69a5f4af45d6411182222ef268fd013170d34266978ae69a0f142c8f8469d8d3a000a352c6a500050f265ce8bad07922efa66ccb7f1ef62ed2614d40318510396a0180e499630f0c5b6401980323e52648c01921d931f600c8f9a98f300647ba48ab803222aa620c0192b951a2600c86888eb300643ac4c2d8032526207cc01901f1231e00c88c697f700647fa40bb803202ea5fbc019225d054e00c815297e700649fb4a438032290a061c01901852fbe00c8e4c97d30064a234be3803256ba5f0c01928d52f7e00c909894d30064534480580322012251c0190945))))) (q (q (q (ReplayFast.packedGroup 6 0x84c00c88d706722a645d68919176a2b9c40a8425088a1d3c3cf859908ee07dc036801502ee1bd420e88a70d3d11de48c8477002a0c2c0f783f3099d11de19f84cd20260fca238c01904260ce40ce88d715322eb41b988fc883f246434487cf24c10f162da888d0b7a16ec34d85510ff2488c1028e248673084c0ce8019102a2f8c36086fc842700641098c5917c5084e1098c41100a2ed400c81a717361d1c19c8b93069a2ef4573881f103a128c5808eb5181e26e4850801301be2ce2109c19d100a006440a83c517c6084c35f86c3083e01da109c213102a00640ce83c517c62014965851508e10ace18182b288e33ea45da444b8f6e4f22109c815003206741e28be306be235c225821308361514210803f064205c40bc80770ace143c2cb42138896205400c819d078a2f8c1af88d71f4e4224764821305de05c48f081788897205400c819d078a2f8c402841f976a09248448f24878b1b04225419d8032067419ccc5917590bb6176833903a106ae0368014833b069c5cd85b900320fdc5da8ae7102a020440f86ab033a2e1c0d58919078a1d3c4bb8471083e07d40f7862d16fe097c7668a531aa61474445839f068a426a20fc1ab176a069c00c83f7173616e4040881f0d5606745c383c515ce1d3c4bb8471102a0dcc20f862d08ee2dc4b3d8fcd174911de48c888b068a18b4090804f1b760d9c7ca84970e664d5403b84cf02d20fcc60c808f1fd1107e5da83f70b721aac5c3847112322b9c5bf841f04be3b349aa8a5300da354c52587cb10d616c4b19916f0c8619645b88ba50dc62c2a238cae70f6e3d8c5bf8ecd14a50f160d5819d010220540c083c508e201dc23b87cd083f24644458881067e44ec00a85b10b5e107c1cf4477923207bc0fb804f0f9a14543e5888b0a920cfc2d7801488e324641a28a0e878b06040d589190102006440a87b70c5a07bc1e28f5300ed0f167ca808086e72464040881510960f1464841ab833a069c5cd86ab176a02042dc8ae7102a2ef440283b91f36324476484fb03561d3c314844115423a74774818b0bf506ae42a8cbc833b02040d38b9b0b7200645da8ae7102a1f3c0ce8ba5035632443ef87331ade1ef46db8b93002a2ca45de830b8f9e24641a381ef1b122d1a0d5c815293e3e6a0cec081034e2e6c00c86e3033a06ac5bf830b17263c84402890486171b8c35585b915ce0f847438905177a2dc423a91d083571b8c5cd86ab102a35bc5c98e8716e2241423a91d1100906760d38b9b0d5602042dc8bb5102a32443ef87e11ade1a145c9955d145d00665da856f175a207440f80f90b66069c5cd8ae7091600643558477061610dc60b8ec51a7e1d3c42a86e90f3d00662b78bad17c6006407c85b3176a20540ce90050f6e18b43cc81aa839702c42fd41ab835e2b9c44989d50ee2122c20383ff030e072c3a7419d8ade2f8c2d981a7173616d42db8ba5033a22847ab8fea833b069c5cd85b7174a1bc444685b50b66122c2b78bad17c6006407c8bb515ce20540ce81ab112e22bc5bf8c9108e21a6c34f855102ae1f8c1b981810e9e2514158840714ca1fe21b9c5b323f60dca3f1c58b27f61dbc5b887ad0f9e2e1c1df8f3086e7122c5da807709e6393431f8b870cba0dcc6b88b7088e3122c35f86c300ee39341a28b8706e630e46b883af260a2dc21b9c9c3138e00146238b931ec655a20d5c5b7174a1bc42da891903561a9434f86bf0d8601dc27983450c8218dc6ee865d2a6a540c8e541ab8b6e2e9437885b5123206ac03981f50d861c5c34d865d09e656ca0d5d1fb1acd06765cd85b7174a1bc42da85b309162eb45da84250356055c0ce91fb0802274452a893908e219043f1863b17261974738837316e22dfc6b88b8688e3225c97680771c9a0bec40c41ab8de216cc2458bad176a1a9434f86bf03564de4279847117260bec00289c314a61f9444b8e4d1033319c3f3cf63170d1f9632086370cba03fc5b883b5074d13ce27991368fc716cc0ab91fb1aca18ec4e8865d13723cdc5b8456f8032246407c85b3034e2e6c5da88150ade2da45fb8f45091616e444989d5103620645738771080e0ffc0c3815b039616922b7c81500323fd4425856f19211dc63f18c1688ef16e485089810e621f9c3f28b0513a50c2e4e88a9e803300646208b930b662ef423b8bb506162f8c5d68747000a278c28fcbad177a2b9c580919d13720362185c815121a0c2c46986c111dd0c2e2d98bbd00322e4c2138c4108ee03e40d38b9b176a2b9c40a85b91b960c2c5bf872918f21d642f9825113021dd483f8a53136a034406f89d101fe098c1308e4517ba0ffc11182e902ae1f8c3b888190eaa36842d287890a3e1e7a3b8cb690f9e1c343b888a3114a1cdc067430b9b9609e40d38b9b0b7216cc5de80191726109c620847701f22ed457387791f8a43e44c0907f136a274472283ff05d20c2c40c8a9e9f8b16cc5de80191726109c23b80f9176a2fdc3f3913107fe088c8ff89d09b97069c5cd85b90b662ef400c8b93084e11dc07c8bb5170e05044c28b7f2262088c72289b5139a583487c49858e5255320a0cb87173616e42d98bbd084e2da45fb9400803316cc5de847701f2069c5cd8bb515ce20544c28be316d22fdc4868deb1be6206440d85b9130227bc4e889c3153e109447b8f432d120ee40a0903b04aa) (ReplayFast.packedGroup 6 0x1b8c67040e9938a2d8a007c6d1001e0734334890d18b2174438e81f303da361c73186930bfe2a1c2368f2905e20bec2848a130436221c074910f284111a607f81ed029907363688665121a484438e81a103464724305400f9992003c36c8901114e332422c854308d611a40e687e305b634c420447e391a2003c36c84590b9a15ac78187e2914f332400786d908d611a4289866505b6327c2e69211003e23ac2cb857b0b5202640fc8dcc8fc7173446986d90c1e1f8c2c993628ec732dc3b140ef914e30bc0774d2b8006420434f4a4b91221a2a2b6c56d1495347e51887a699a3327c03b45ab9be616ac664cdf3113e398c421884102f531be6988ba4985f0e4c1c7823907e930a67e58cd5072507365de86d1121a31646f58df30b66227c0e694dd1cda4842554c5cb278d27165b08c7516cd240607a8513185d237e1dc840f1779220e0fb86690f7121960e189c48fc71734305860f0e0e162c34d470f91722a2c5488d63188e1d6c3c48be48dfb2e6c2dc87dd00322b9c4af8981120a2534517848f0fe61da435684e689bf49dc2d9445b8a66196445788650f82362cad58eff04da1534614804e87f705044868f8f0dbe418a0a0c3fb16fe3d0c421890d09be116c2d9848b07f62dfc36086d11e86210c4868141172611a447887c1076622045d2884b1ec905065cd85b901f21f745fb897f136a26045308b690b660064573836b0dfa02fc84b814110962cfc0d787688283210c486888328360d0c0a0445b9e86210c486845a8dfb1eb43e186d5a72a2e1a1fdc3fb18b203e21fdc77906962ef47a1884d0e521b043688b9b0b720b5c3ee801913022744530959518b21f7400c87f10ab616cc23d890105621ba446f434b96fe1b545b887dd00320d2c1fd8d8728f23e421fdc19b170e243493888f70dfa084c3f18b93084a16cc5548b6886972dfc36a819b009e2e1c486884d0fba00643948ae70d821b447a19351149a2e6c1a28843227616e444582130f5a2da4664870f19a221ac181832906460c041118c6d148a31bc62b897f1972456c3f89595109e0d2c27083fb1c7616ca668cb690fba00642d7854709f633447ec4cc989a211d49d680152c6619643cc46d5921a213439486d5199221e45c392b31e86347c1a288431c41347e7888b9b03ee1b0472085b907b63a645c946d5921a1b5494f4d079faa10045d14c798f2228d2628c8d311de23cc17f869b0d3e3144a534c658ae21a6a0ccc01f06ce23647f98c650596066422885a9245a1c62619c01f1fe63194039857491bf16cc5da80190fe60abc3f88ae70ed2156446f842b22c2231a595c7350e862caa26ac6bf078a4de41a2882f100e1352150c7d9054122961b18ffb01211e8645287430e821e8260cc8a71ff603ba5f1c6610ad6204245ac6ab11692ce646b844d0fa6387c195801502ee3b0a344c171163a3fcc0bc40bf98821a2405f949e963b19842b9874110110ed62e983b495931cfc6194a99914a1d040bc84208d2719b469544bd858612f419586931ff128de2b8832a93a728c48db87da931f08ec134836492c323642b886ff1de22a62455ce1f0e76198426188090ae215cc2b5832b002a1f9e9aa891c8fa71cec4338ac889971b7c34d41bd83ee19c40de43b783d602644e943b59fe60df444b87410cdd0df6330880914d615ac03b42dfa9da3d343d440bf8fce1a2462083af017e0d1c05442a98eb61d8c39382e7169908d6355847683e328dc5d240a9809a1f6405482fd055102fe41480be837b01347b58db31f8e52742968d06817f06f434480bf076e572416f8c4103d649ca0dec8fd0d121f4c05f83b70d12122c5c595c905be31041d7804d068e340c0f58dd903e21144b1e40bf85be1d1c3448c41075e2e4c1a683b516e20d1c41d8d03107a20a45d681f1099622ac0c08b7115ce205413c91d1065616cc2198dc9277a585447f8aa1037a0ab415882af11fa34fc4dc879f0f521fac4b0898f130208d44a380bf06f905ae0b5869e961701343e98e2e85bf1a2462083af068e1f3c5858b93076a0b7c5b84b0b8d1231041a383af05be5722265c4750916132c9aa85b2959315c44044a9f80ee05c434f4a99878a1764532c57114971bcc34d49e78ad61a6a4e9c7d9068e026cb528dd892ef05c400148198d7a173489e43cd86d60f3468f47e7ab922e4c1da8b708fcb0cac20e47e387a20f2c5de927117251f8639c96048fbf235c0bc869e8f333d945d2477199ee2e6a2d5c4690701166662c85b289bf1edcaa3908888e34cc458e407180ea01c4351441f862a32f21e2c6bf0d8601da1c8c54d0b5e486a1b9c1ef167d084e54c889d12321f34976888b1592357a0d3c5b11101067648c927a815f246426f4019902a00640ce8213067202bc3e681a7063b1afc361968f13cd069e3e6891911ae15bc3e5888b063a005437984770b56132434d8d050bb102be1098019033a235c19c8a99175a24641b98bb5102a2e4c1a6841f015e1afc361935500ee0d144f387ad0f6e1f3c5bf8b8704be0e4462540af97260674109801911ae0ce454c8bad06e62ed440f83f7034e2e6c573881508e24acc5b88e291376311c4a6856f0b3218b45bf8729052616d42db8ba50de21a7c1e28ec71aa6147405745998f9e1f9a2b7c9190a1f1bd493d44778de61c62238c19d08e2124c24884751726)) (q (ReplayFast.packedGroup 6 0x24345b481c716fe1c8462c85b3084e31f45c388410b72260444993390eea0a4c2f989d119b6098c5ee83ff02fa3c640ae810f238226a44b6417d8dc6241442587d91101004e02a8805001e2e6c5de8ae7121a00645da8141002620ec62c817d11de16cc07c889d11a616e40d18b7f19221ca44c284df0eb226045c386e9136a29845598769212e2e4a0d1c00f1736243441d814111de234c2dc88f7084a31642d98bbd15ce44c410d822317263c644da89cd13d643e45098f5107fe1cc4397815d055a1fbc66786e712e9004e02a8bb5001e2e6c5de8bf700262dfc6488c590b66068c1fd8ba4834716cc0a0890d0b6e534426f8b710dbe581a009c05516d22fdc5da8019100a003c5cd8bbd15ce1de462c85b301f2004c5d281a30b7227bc4bf88931302270c4da89d514c20ecc6f98b93017e109c84b9445142638a43b4815d0223214c48f401381f216cc2db89ef12fe224c4c489c3136a27544c681111bd62e4c05f8427118236d484b8afb288a0ffc0099103055e24bc4bd41118b6e03e42d98ae70dc6137c1dd885310aa10a415687ed09ce1a34356815b1c11015602a8111118a0bec046c8d11be620ac486800f18b21cd464a88ef011a3d040e68f4285f7015417d88c5022223446f980bf10562434007869317622edc5dc8b8d0b721c841a689ef138631642a18c3916f21f64b4493891e863146b5990628d27015417d88c5022223446f980bf10561f74486800f18b2150c0aa8783017e27845448e812bbe22e474d82910d26401c19692ee8f0720e4408933d1a7e2cbc0e29575074a1e9c13087870f061dfc63d83a0838f2344415885d0e76202c046c90d011a342c0e3481190722cbc13dc5eb1611044613d8110824b212c3e5411185f63a3402a88c518b2150c0078111017e20445658bb117762edc5cf8b8d177216e487c884d0f5e41fc52289b5120a25e472c8263212e1b9c37481249023055405f8e8d0a86184c3208e8111723a6c2dc82910d2627bc4bf8cdd084e270c4da86e70dd20de499e80d7123d04466f98811077a0442462c90d0d82174c3788c5090230bec7468c590a8601540078df31bd6227c44a81110c823a0445d88b91d3616e432192e10d2519062a18a8b28ca4cf42dc945f2a290bee62c82fb00a90e665bd8673118a24a217dd33d1fca0bc642586df268d068e457890d11a637ac36085d30de2338434f82f109e6068ca4142f19e823562148d2fb1729068ea2c864080ab243400781a311a220ac6f9805518b21cd464a88ef1e823d0c36082f1039b0bec82a88112cce15d202ac1a311a237cc05f882b121a003c148839918b223446f98a8b1ad2003c05f8155297e150c69f8841039a34c45e08bd30b720152420c90d0d8202321ccc8bb2bbe22e43218bd70f5a01341c888808523068c4688df3017e20ac3ee800f0ef2217439d880b05560a442a18399121a22e43d68d4e8733055405f8a8b1512273c41c933d1a7e0e645d88d6517650e660aa80bf073236246af4399974233945c742918e76217441588d1121a387c5358f4311ee4a845fc87c3073105f605f817d11bd068e0d1827b98b220ec48696550f95086e0be8f84834724340078291017e39940d18e8d04f62a2c42086c118b2234c7df81550dbe27bc2da821a84f73a0413d8f4f26b5210605f8175215a1b8c3738ad317822f4c2dc848100a909ee13d8e8084371c4c38c95230d3d068e1488c590a8621040d1821b1b8334c44794ce797921c8c5e248f39c222f420d1c6c111a6243447988ef1b0e068c7ed8718908331643e08291017e003c42088bb04363702420c7c1121a190c5eb8ce7009a0e5c59f854f0a5a2204420851a84372a2c54489cf04363f926e0c90d11a61b0447988ef1b0e068c23b87190dea3702673c7c10c862f5c026839703da153c2968de90e390a560bb86f50d3d0a4662c854305220a5447e427b91723d3c13d8068852b31646f58e631a6254ba148cdf3113a225448687c12c020a4467393a4852337cc44e8895121a1f044508ce7052a1e8c440888910820a44963421b843642b2732cbb117762edc5d995fb1719398e5e98cef175139165e38b97251e2db268dc04d1a3539065e08c75174118f6545863d11fd18de2e986f10c6d38ee12a8066966712bc59984ac8773275c97383b89987399466192789c5f20146984e2580b61a0c8184e21a4ba2f426ecc5d3182524a629995ab2d6619ca31ecd69139e24a473544a589fe0dba191c7251b41032629986590ce632243e486f92d663acc31e95ab06ce032419184a50845107e2d28b190dc6107a6e6c3bd1e69372e2db80a09b6f0db494e4db38dea00526c5c16f0d3d14062dc850122f536261de828b85163606376810d2379359e165891c9acb40046afcfa3122b245442d4d078d5a59b2670c6f10d8233262e9869a996f00843d34c8da0d2031480f47df8bb21f7a617c9c31096273c9a94a8788f6109c1a7936b065a3234442436d86a20db2509c15b29e127161a78a31160a269caab869091d714746c048a78b4e15d23f1c01112351b661148a1c8d272e9c5b091ef0f5e2ddc7c38ba88d13201447f4683801213845554537915e520c31d85371df6500a2ffc7410ad220222e8c56b000611b63448177221511ae3e182690f49086e3718bb317464294213847b21f21a0c68341cd9722) (ReplayFast.packedGroup 6 0x2f5c62088bb1526357402b8a891516343c5ce8b8d172a2e645c78b91036f2b840cdcf4b02ff53b4639403d91ae05dc2b792270789003e13a8eb906a20d4c6134001801e000441d8212800300046f5800f122220dc01e819b170e06fc6f78df30b5616cc5b88b9b069616e4061817f07662e9201ec0011bd6003c4888837033606fc6f78df30b5600f45f38bc5174e2dac3258b8107ae16e456d8355091605fc5e883a7117a2a2c54495370182415c41c87db1ae640ec94a825b0f4d00f60078911000220dc0df8df31bde37ac0cd83cb074e3ffc01e8b8516f62ddc5ae87230b72192c975403d833600046f983cb074e003c4888837037e37bc6f581b717562e845638b610e4616e43258ad51516358c65f881b2a6e390c4898263007906de0008df30796003c48888371bde37ac0db86a71e860b5c22c827d0b722f241d9845288b3030c22c8bc90c962dba22cc4530c9627f45b6445393fa2f1a13ecad515162a245498cbf266e357402b968d17922dbc0608912836f066c0008df307960e9c0078def1bd6244441b84a124e220546c381f508b22b542298a8b151222342dc8d6310721d745678bc916ca06dc13e903a88b3190c92d445380020f2c007819b1be6244441b8355076626a21e5c001001e37bc0cd84531ffe0f2a229c0011bd626240078def17ae244441b81bf03362e145bb8b5d16fa1c8c3718e3e879700040078def17ae06fc6f58911106e2b545448d6b07962d845d1810904110f2e5eb898906aa30245ea86e311a50e9e3d695bf26890006000800f0da20e9c0078d15113e1b4487a891111ee119c16d43a798c2361a0a0d3e111d900060078c1f00022da45fb86cb176a2e6c5c9819b170e003c0a083a707960c8a1d3cbb50b72066c5c3800f02821664117834f21f226d44768323a5662dc2000c0010d950bee39188bd1516358c6b4968505f6408a000c00f1222066c05f800117022e145ba8b7b0e460d342dc827516ba07dc959867106464d4436b8f43149a361c1a2963310d64eb426842758c9603748f24001817e09d45ca8be7178a000462c8ba6874b0cac00a81ef099d000624589fd17ca0004191c67108a5000600789110336013c5b580010f5a475454e8bd084eb3164007827503ee02fc0aa83a517922e645d5848b0646190c8b78cd31e390c8e11785b90f6a2b545458cbf1ad25a14811850120ee0c8c1bd43a582aa09d405f819b074a320c5d089fd178e0e9c3218453801e07dc48892b30f823c747a1845321dd0e9e60485b500f626221d2c723017e2e3c5c58c950b72122cb46907f0c8a09545c889f3108109d613a8c59074909d605f8bc917322dbc13a864b1ad22a2c56a43a582aa066c02780bf0e460e946418ba12a662d944fe8ab5178e2f043e08a9c874b2e3c5af8b8b0b72192cb464001869e037432585b91c1a22f435686a9151632fc6b490570bf241dc1bd800118d506de2458a8b15222a246b18d231072206c6b985c50b8e0d540db83a5074e096c12b81051a3d06de2448487124a2c440db8832837f003c0df890f11aa116237ec6fd176932565cc8b75171627f45cb476f8ede47143bb49a9a68a26a2641c5b9045e1ed43918ea904351bf65bf8c910e521bf2469cb6f091625a2421cba516e204241a68b9b17ae03742db89ef11263b044608a1b19b6219424590d31e5a0de416e86cc8c4b1b8c312434b801e0d2c5da46cb801e243c4698f451086361c3658de08337066c0074c7d8656134263dc6650a9d31960008b348dff02fc45d44bd8e6a12f42b886fe987713cc4bb4c398f4e28c44664c2386ce53d2582c5d30df62bca57dc6a70d3d2bce632869f02ee005256ccd6b1d8a2b6208ec11d019d1fbe68b869a81830d542dc815d0202035406045598f4e1ea43ed85dd0d5243520dec3e5037902361a786e3197e35a44e789ed2046255c046907707761cc44ba85dd160a15643f78925080d2ace3f487eb12ea10bc1ff4a71838620aa51cc34d2209284e3788dd8940b16d42dc86f118252756afb8bd0935322f48648a8a931b2e3c2db8b90931316e47d940a1971e2e4437180a092df58846e2496998763a22460c96f0fe5052665f88c121aa0522087c9690f52043c6e342b782be1a32107c261056e083a4c2c88f11762a2c6b48cbf0a0213c490387251b420dec1f4c74b07d125e628e839e92db0d7c1fa8fdc925f16e465f85f509fe17dc641850113da27bc1aa88ef12f628147298a708be71ebc5dc44599aaa11641af85f31b0e518c0cf82ee921b25b408748f1969a2cc46ff48ef912237dc01048d1907209ea460c5b9197e2302462d41f119921063e085330f4906e60dc87452771206e391881b108123064f685f71ca6473a420c22d0eb920ae57993ce8fdb206c170875c8eeb00ac013802925b22b0a360ca3915851a4e6848ad28be7235422c88f089cf534c5d48b97161223f41849006885302e462143fb9ad255cc4f742fb9cb225e484b89450b490a4e1a98c2718461d7a131c8151b0e1d6c0c08c26843708bc2dc8723117a3024545835106a6358c65f89790ebe023461341cd87a6476a0e3c64503472f443d78bd282fb2f44a038fcc811b16e4356946080ab2e449398fcc802754b4a88400f921a0154402801311a220ac00788ef011a1b02007c8d11be62e4c1a680bf10561f740078b9b177a))) (q (q (ReplayFast.packedGroup 6 0x30d48d4411380822fdc00c8b9b17262da40508001174a16dc5d68ae70ce2044c0268db1165207ac5de411380021f045d285b7175a2b9c5c3822f069a2ca44af8bbd187a45bc3b086df09f625e478d4041814201ec00081130c8601045c780bf179a2f1456780a102421f040a0873b10ba07fc02683971f2e153c2968d571432146c75a807304aa430c7f841ff80022f345c78acf16f63b743da858f15162a446a58d631a1e35a4691920b24c63e7c6748dd0828300045e08643179a2f145678ce7010242445bd804d1b6207ac6ab84811652185447f411380822e3c05f80a103fe2e3c05f88bb1a962a2c687800110ba2f3456787c119d22ec448c92b32a162202020c0a100f600040a08645022602fc020885d1a8e2f44569826d16fa3e5c6ab8639069a10f467485ef0bca363c4c0874b1a2509b63da822f0b1e2a2c6b18d0f1ad25a14905820724c6589c2d28c2706c10506050807b0281086e45d8a891ad64ab47f641418282044c05f80410142048410d826d15b62e0482083dd1a960d2c13ecce9176d086e05086710f82217439d8121009a0e5c2a7852d07ba086a136c121017e1b0445d83dd15162a246a5834b1a1e482c103825b19d22eca12dcd6b107216dc62994ed255a177414687a8828300045ec94690002010408980bf17d6217439d80a102421f0433881411f2e01341cb95f7177e153c29689850437286428d81bf8cc23d720a0c001069a2fac5758d2f17121dac45e8a8b151235a44f7962715fa24ac49d804918fe096c16f4113814206fc0008b9d172a2b0c02080a102421bfc5458a8901fa20e43308113115e197437885d305f614dc07f80bf2a95044e4c680bf00022e746b58b91255a20e4561812101fa372c36f885d0e761f743bc86710696321c7848fb106fa23f458481551f4501060508141008201ec00086450c8658246a38bd1214a205c8488b7d009a36c40f58d57182a2a8452a834d283e0a3424088b519bd01060a080bf01420484136865d043602040208adb11762c5c5458ba701fa0e9a020c0a1028202fc136821b0cba22bc090827d0f86044c02082fb07bb22ec36083cb81fa2a2a10dc00117ea3e1c10d42fb8de2174c31d421b80022fac575865d1a5e2e2417d821b175e0e9e37885d311ae14da136c26d010205040508121074e2b6c5f38bd10b6e314c45d8c0515162a2422184451a1e297c07e8d6b29da17742d284bb0fa90e9e13681410102028413e83970a6207ac602843d1cc909f604088bb180a2a2c21e8d631a1e1f5435392b3177618245bc426d800205045ec95c52bed05060508141037f19145c8807bacf61f0403d8b3f04d9050605086ff1516343c0df8b91131a00045ce8b99172a2b0c5458a891a1e35aca7687d5255a1a9c9598b8d15c231ca050c0a1101e00040a08b9b17262dc406e8bad15ce02846078bbd04fa190c3e085331d66318c2a6851b009e164ca4f427d800205045cd8b9301422eb45fb834d04f90e661a68d0f1ad2390c4f7849b1e5a16ec1ee427d915e1f0429986590c6e318c2dc86ab202d0506050827d0282203c0008bcd178a339c0409091073107fe0008bcd01022f14673909116f62fa458b843d17421e145d841418142203c000827d017e050456d8beb17ce2dac040864b01ba22ec58b8c05043a2a2c5448443088a343c6b48a5f10721f5424d8e27283e0a343a285a515f226ac47d81ff0971050613e80bf014222bc1d380810282190c325853316de18dc1a687231169050605f83a7010222ec5458d0f02810e9e00095c516e60d34502827484fb02fc0508b8f16be192c45d8a8b1a1e203c0dfc001173a02040a0d2d71425003e00785a48143000405f80a1175a2da45c98b9b16e22e9454b8bbd037e21740a08f97170d080e2288c7c828300041a68bad045e0504355834a837f0d345cd8ba50b6e2dc45b48bd700322ed45fb884313de3b0447c92588143000405f8bd70ef206fc39d885d0142080c5678bc516ca2f345e0810916a20d3445d8bb115162a2448c8005107235ac5d0897304121e1453588ab08ea0fcc5bd83c5105a3ec47e08cc526aa07d44b342038002028405f8bd704fa2b6c1018bea84fb00040508779037e217405f8bd704fa1b0445d8a8b1512343c6b488391ad6081c90583cb01ba0e9c1a68e270c720fa494e43cb96ce314c6c086472bed0e9e5eb80bf11762a2c65f8ae50697198448c885d0e761f047b08bf916460cfc03b83c503ea3e4423b8db284fb00045eb8bd916e6042413e959b1cb656c213ec00116e603741a68001198a3e5c5c440a18ef206fc05f8bd715862e545c78b5f172226340849293117636048de851d1512028436f883929c22e2c13e8107171a3c2471d904884fb1cec42e8a6b078a246445586310e3106fe00080bf17ae06fc13e8acf178a2f246738b65179a2f0440b84c716f62c5c5d08b510f0a399213ec0bf17ae09f404080bf180a1b0445d8443088a2a2c68787d50d6616941a5820396d62f442db810904050d2e0078b6f2bf62d9a007c8bb151635a465f80dd1e5a25142fc8909001d09f60008beb2b8a2dcca34834d04e906fe00080bf17ae2e7456190cf17322e3c5af8b91131a06fc040810918a63ae42508c0511764a749498a8b06aa0d641ab8a5f162a0b74131cff70fed084e0008bb717d6020460a41bf8002) (ReplayFast.packedGroup 6 0x20e490583ef074e1ebc6de88b8876b481c9108d0f24160dd400289ed0dc6398469885a512862aac3e884e124a90e9e44883a7052109d62e085c304e90e9e2228d130326313213ac0630b4a27dc3e885030db109b63d78a38831b1aac56b81fe821f1a7c050c1711f6211b2007c001001e2fac0208be515b602840c687ad268a043c32c826d0c962dac02683970a9e14ac6f4851b2566164c5db827513862c941b8c5e5181d09d60008bb717d6343c00282131dbe2e9c46c9389160909b6000810f0cb20104050800f031a4d143d68beb17ca2b6c136812104ea01341cb88bb0a9e14ac5458de90a36343c00280fd2566164c5d385d311ae1744109426d80022fac5b595db01ba2a2c65f8d0f000a2b945d388d7037e1a9c70d87d503ce2eda087c00100820284007818d268a1eb45f58be515b62f44322810f024219c413a804d072e284445d83910a9e169c806852915163e5c6f4851b1a1e001407e82130d3a164c2368ba6821f00045e886450b6e2fac5b595db079e3ae45458c53197e343c6b4917313aa1cac396810e831b00045f58adb031a2f44136864b16d609d445c8a8b1a96343c0028ba719d22edc48c916f03ee1bc4b598ca7084a01b2136c00117d62b6c45b8d4b04da04840ff86f122de09f2136c00117d622dc5458005174e343c65f951d15b62dac1e780dd15ca235c0df86a7078a30343ea85fd05ae1f747b641bf8ba61bc432c90630e2a1a7c48c9520831b00045f58be515b616dc322932d2a3a2a2c65f8d0f1ad257dc395872d031a2dac13a8c531cbe018c6d089f70a0a17e20c6d32d151635a468786452a3a16dc1e794bb18a6043e72f8c64801f0284020800f0ce209d40c6810f04da1eb49a287af0f6a01341cb8adf037e153c29589b91a9613ec6f488bb25662ee472582710eaa1d2c2f2837084db0104050800f031a043c13a804111722a2c5488a891a96358c6878c471072331c905820704da06fc1ccc72107de0a46a0f8942837f19c45c187d9009a0e5c2a7852b1bd233a49598bb8821f00045f880010e421ebc575861304ea048445c8a8b15222a24b428c4710720fbc1a689ef0b7a251ca0f810e831b028400782750ce201040c681bf0f5a4d143d7804d072e28445e9854f0722403429486450a363e5c6f488bb0b262ee438a8a95110a10f40ee89372bc109d662083cd04a733ac8b741bf8ce222e45458a911512352c6b18d0f2d0a311c663920b04da094c390837507de06fc58686451aae2df448c81f71f2e58cc50842538ce22e0c5e987d9009a314ca768391161a3e5c5dc418d8002003c050818d075e0f241e68a3d25660194a4f418d800201045f8872128d2351c0508dbd27e9003e0508041017e063400793450f5e2db456f80dd069a303c9c0928f17722a2c221844503ce3a341cc8bec801f063445c8a8b15222a246b18d0f188e20e4663920b040e507c007864b14e62db20c6c00115d62dcc5f8864b01ba1ebc3909387069a2a2c549827520ea358c65f8d692d0a390c6ae85bb297a251411782310fb624ec025818d0d2226f45ad85fc841b1964831871d0e165aca007c8b71516343c9058cbf2a3a5a140df888d111e1c840288e5d001e2db20dfc8b71516343c9058d632a3a3ce42d28945220a0d4c6139021143902860008b9500820a445cb80a1173a2b0c05f88b911862a2c5448d4b1a1e0dd441c820d037e0b7c35585b9194e4b5c17582530c520d8675785a484a700045618b9d171a094c0a242df817e196430986f122de321c7848fb111fa337c42592a7076a05520dfc0011a1e358c5ce8291294a2e5404087d5037e0a1e2f6875a841b00040208291294a2e7405f88b91522311c5cb83ef152635745ca8a8b06ea343c0508ac316be192c0df820d04f2079c5c68cdd15c218a401294f91285079e48c949f068e3e5c40a8fb11096442c0f38c48841b010414880bf11722a2441c8a91188e2a2c6b18659172e52945ca8107009e2dd455794f3123202ac28e884b1716151c46c84fb266a20544438c07067e37a462841ff879622da0dfc001172a2e5c5ce8291116e2a44623922115160dd468794a51586020493987d51bfe239447e88fb129e1ad41738948814300045ce8ac317222634322932d21a22a2c5488a89197e343c6238d6b290e4ab44a188231d5a37fa020c0a100f60102089c001175a2b9c0ff404180822e6c5c98b6901422e942db81130c861f0405f82870e7621740df800117362e942db8bad15ce2e1c1068d57100a32aa106c001170e08bc42e873b069a1f045cd8bad15ce2464959916f06963d845fc88810d4e1b7c19f86a3102a01940cf8235041a16cc1d6826f26761e8c19592c4841b10cc583848b1372083211ac97f148a26d411a428780020d345b48bad15ce00645fb8b2912fe2ef45228a9b136a246495986a711d2109443c8b87045e08d67e8876083d71a9c11a4113822601045d28b9316d2028414380bf03d62e1a143c6710f82217439d81bf809a0e5c7cb854f0a5a201450c851b1a6206fa0f5c001174a2e6c5d68ae703d607fe4028cab177907ae000822f069a19c43e0885d0fba048448c92b322de0d2c7b08bf90d4e1b7c03c832d0d4606040a087270e4a2bf40068875127628244be804903d6266c50d8287262e3e720f5c5b7197e27b40028051010a39ca0a0c5b7270a)) (q (ReplayFast.packedGroup 6 0x1a14371880f17b1011e0008d2f11722a446918b89001e0b8c147804709110ad6000819115d61d142d289ab13ba1f4422480b10916101c47e830f0569062e0548335031602041b787b50e922de455f880f16fa16fc594436f8ef222e45458d4b1ac635a43ba8ce911722a2441c8b79051a0a220c5c001066a02a400785df15d634bc5c4876b177e22e45238a8b152a0fdc6b18d6913da24dc1b7818b00022efcacd8a2c86df017c2c385890b061d7c96c888d0e4e1c94821868b12f602c43ed418b800222e45978a95126e2a2c4f68d691ac62bac1db84c7087648a449a83770ebe02cc0c2818b11220d4452584ad0d0e136c24186e706dd131e0008b2f15d62cc42d283f395f2590c65e43b780022bac1f983b6866b12ec0074289904622e45458d0f1cc220843a289b3066a1a442ee8817151220e45488d23045e0a247a3941f04ae23843d48a310dce2b4225dc815096f24643e0823521de4c52244c7c118f50fce0c9819506fd0ede63c86ba81530edc5ca800f07e602a47848489000217343e18b9d0bbe1af4509866517223af411b8b5f09822a2c25b8ee2846f19942e687c3009a08dc2a78513299d12de0008b8d15862e745458ab91a1e2b84a188cdd11fa24845c586df109615f446b87df0d361a7c23581711fe613ca244c001173a003c40a80810e76217433088090ad61f4c2e687c30d7a3f0c9c48343002a01dc37a816a815300045ce80a916be34e424488e31542352c26087c48913119c007448788ea3e321f9c00f07e62e34b2f90ac87e700041db87c3173a003c1f980a916be119c4718aa11a9622ec260864317223e5c6448eb308fb326408b8b3e88cf1a9c22cc07f06e63e5a1fdc1f504050fce00083b70f862e741e5c8150102217497a43b780022e545ba91ef15122a2c6878d630f6a2b0c5ce800f0bbe0f2c2e683b7171a3c245708cdd11fa34fc55c86df10960fcc60688e50d4e530446b869f02e209dc38f90cf1f6201f21f9c84b001e173441c8779102a020440b88210e7619842d28a6f10b60c0c2f5815506fa1b2457943cd89164a9c13d43cb876e42b403d8106876f00045ca8b750f6a2e7400783b706f70dec60643b780022e74040885d2d710dee353823485271f044654277832a1d745ad82e7124108d63e08665256630740278b3f1b623d8419f8014839338d454541199a9633a2054c0a9076d003e05f800e808300045d690f30ec1003e0208293001e2da45bf872117362e4c1e581c90f622e1c13b949f023220542f18757046909de0008b93175a2ef4251827706f245044da85e112fd09de2f785e5249a381a08cc001001e01045bf8b690f622e1c14986430e422e6c5c98bad1232527c1a38453102a2f5c5b880dd06f6088c1e685b90bc21bc4389871b0b2a01941e286c303de0bcc1f984330b66235c06584b706561254150938b023209da065c41b1ff2226c0658f7c87e70de46c288e8879b1ec45c3872107e50dee1bd8cbb0ec1072600083cb001e0104149864316d22dfc3908b9b17262eb40e484fb0bc617c42f689ef12fe294c54d89b51c0e0dec5de822f170e3e5c47580d2839300041e580410526190c0078b6916fe1c845cd8b93175a07241e68b870fb201341cb84530a9e14742518a1909da1d444ae83fb1bd2146c3308a5300ea164c3c4938910964e0c26185d90ba1114e054949e879b1c84117910123b229142f2897e839300041e5800f00820a4c3218b6916fe2e6c5c98bad15ce2f5c5b880dd23b22e1c0e48bbd100a300a0e4c7211232527c7cb88151096466c78f85b90a3a1bc4069863f0e261c6c6f481c92a690a4e05f80010082003c5b48b7f0e422e6c5c98bad07960a4c411844304620ddc4dd89b5137230f44bf8aa10ec2179c47442938796003c0208b6917360f3414940a9868e0f9405443cd80022dfc3d88b870e422e6c5c98bad15ce0f341f985b908a62ef46078001177a16e43098bad0bd2381c550880514aa4a9c23e8cde88a700043788bad1232527c7cb916f20c620544258b710d4e0f1406e88e311fa20bc58f8aa115462ed44dc894d11f6316caca8f2d0386167436643f380022e6c5c98bad12fe2a6c4da83cf094623943aa8376879f2464a4f8815116a482437886a720c50f360008bad01be2dfc3908ae7174a2f7c2db90d113de25fc4b88a1b14a6283495680510bba009458687a9177a216418a88fd0dbe0c448b7879316e218848dd43cb801e3e0a149cb7f17262da41498f8300022e4c5d683cb00022eb439083e91726037c57383cd177a128c1e785bd0b761a443ed96850452294c1bb83ef13722c321f4c6b31c010f3e39089ef12fe26045298a4515362c041f78f390609037e22286b501be45021e6c001123219643098721175a2b9c1e685b90b7a16ec378906322de1c6c3538b7103ba380406e85dd0d2224f44fd87db2d0a25c4529813f0016012a1e6c0010e422eb457389ef12fe270c5298a4507de2d5c79c85dd254e1ea21e5c8230793110c1189238852700045d285b716fe1c845d68ae721a20a4c50d8a53255a2d5c3cf834d17be25fc5508a452416081c79c85a4874f214465c42939ac632fc687968513de482c1038292824723640c08e61088a3ec437885d31a2611b457d400f801e2f140208bc702462e3ca8480010f5e2f3456788b915162a445448d0f188e) (q (ReplayFast.packedGroup 6 0x2dd45458d631e2e2b0c1fc8b8d1e96250c7848ab887f32a2c5c58ac307e616fc4f78aaf1e9a0d641ab895087e724642e686bd052a49f403f86f30e1600521f8c047268a2e5c45c8a8916ea20e40554369a2160a3e48c828e866316fc2e085c30d7a20cc93e892519d90976448835d255a254402d87a91f3a2824419856109d5096608f8047001e177c12e825885f316942b289a32c4509760408e8d268a577c8488a8b157e2d545c242598102011c9a28b9717322dd493988b9196623ec4cc8a8b04ba09646b18d0f14be4cd455888e518b623f41fc8a06854f083498a86cf105e0d1413e8807168e442a147c20d26b209f6690820c823f00040238bf10e422e249a2800f2bbe39ec5458a91152a358c6b48d23188e24dc15380010fba2fc45c4876b2202161c39083ef16ae20545ce85df023e2ebc46c827d177e0a3c7a58b2f17b2102435e86f108da1a7a147c05b14da209c21c8331166e2b34071812f051d09f60008b9d17122fc43b591010b0e1f7408f8aeb094209f208fc00115d6047c83b8b30854f00045f88721285a394211ac6650f8208d425b931505fe0be44448b3f03de1b1a11bc34f19c9047e21889be815320e4245846f11fd011e054811f008e0da400785cd0d7a0a5459f87c3046e199403786f3002a09ac19e95ab1bc60fc4153853f276d0da61b4800e822f194408b43698f8608dc332854319da01be35e85cd0e2a548434f869d113a22543308c3f1bf6181a030c001177e2bac5d794a9069e109c7358e9f1a7e058480390df095a0c2465789ad06660174030890b21fa01ba14ac8d7052902a6000811f008e02a43bc836915b62fac5db83f3182a2a8455389b9126e036624080d887e700041f98bea887720541bf4369823e011c1b444078d922c121b4ca130152003c2ef836907e6101c3da8b7916fa10f4602848128ae3c3a203c8b9181a2a2c6b18d0f24ae305490588e516f2498c45643f3902a0204330837f8e76217440587c123ae221443e92d486d3000400786bd0b9a02a46978b890ed62efc5ec88b9148e2a2c46b837f1cf632943b1888f2b8a109427d8cc506d203447d8861102e206b4384869e86ff00045df8d2f11722a2441c80a9148e2a2c00786bd102a0da4ae2959b069a3374a56928486d3235c42e87d3163a387c2618db30fbd047e08f8047056f003c35e845884fb0d341b4411f801e011c35e8234808f011c08f82b7001e08ac138ce21176d060e6cf8f96823f011c007822b023d049e60a8183154229244dc8126823f0adc13888bb0c8622e43d6827d008e09e4054800f0bbe047c21e837f182a2a8454d8a491372049c1f98183982a2a6c597843d154226e42ea8aa7126e27ac551894d0e460edc4c189ad0306328c02f855503c6316c3fb813110aa214c58f8f2d06661b34870437f84fa02a413888b90f5a0adc02388bb023e10f400785df102a020440b882310421d547e1832d07e62a6c4f089b51cc212c42ea837706fe1a441a9813122650fce3bc8839165e12041468b08856f011c0078919068e3e5ca4f845910962cfc03288fd03de3c2a138c27d008e02a45458a891a960fcc007822b04e1045e3e18eb3115e217483e886915924e74b5981170c7509c600289ed1ad2343c00787c3241639846b58271182a238c5658bb3023e1abc15b85bf1f9a34c44328e0884e3205c15b802704e22b2a15bc7c3241639843bc86651d7a0adc60a8bb3023e0f2a15bc779010220843a2879114ea25f415b86df0dc633a48bb42b791f60c547f295132966510442d85bf015a167c15b43f384fa011c5458d0f001e0dbc23388e2879735ac2df86e31f9a0ff4956831512290dbe3e183ca84fb0004023800f06de09f41bdc00125750dbe023800f00023e5c115884b12050cd648e801484fb2f64115c7c30cca3af4644847d1251062e3198c990ca625ba023c0010152003c0238beb031609f4a19800117d62edc60a8c050c86343c19a836e81c70174115833112aa0dfc258835303c6258c071436f97a2102407dc8af01f50cd692e8bb684fb09f43d68919046a12dc98a8065068a3d844258b3f1f9a377464c8bd084fb00041bd8bea831700045f58adb0ef2003c40a80810fba062c3d6880f17a216fc37184b7176e0cd413e85890b0646b470343359f862edc5c082d704560d245438e1f174d09f637185bf19ea209473086b114ce2a6c7e68a6f28822b420c5c00117d62b6c00788b91a9612ec13e40478152003c2ef818b008e0cd43d687b5157e19941b78b79087a30546028aa115362a9c52489b91a9627ac49b8b2f07e6260c4d681271946060c02f81e30262303a093c2d704622b3498a921301a2049c3b043f396f20edc5e7880f24ba2df20c1c9ad144a169465186b103c2060c32685bf0dc61a1a1dbcb2f07e50dbe48c8235096e4c5403283451ec2212c59f8fcd1bba32645be43359172303454586a71a1e305415a823516f10b8e48c8ca12d650ad660686b111722a2c6b192570d5e343c90585a50bba2a2441c8a911a4627b46b4822f21220c1c4468afd283e2ff43d480b10dce4aa2023c001031602a400785df15d634bc5c4876b1cf622e43b1888d111e571439187270e4a2a2c27d8cc51ac635a44f68ca503220b8c0238bbf09e21a444fa8f54808f000469788b91516273c250804705690b8e00085850afe) (ReplayFast.packedGroup 6 0x2f9c0408291268a3e5ca4f84532276490c8ce8f7b08ea1b7c93e8fa5284a1b3c03282f30197032c20c8ec71efd0a4645c88fb181a2a2c33c94ea84f7011c007827b03864d1213dc001123200cc5f58b95001e22e45458005054e2e9a107c9190066011c5f28b95001e1af41079345037649f4a3c8be6841f000435e891917d622e45458005174e049ca038cff11f5049e46b85cd0142049c51b8002821f2464087412791b2047c05093551ff21074161836700ee15cc364800282470d3439086910e8a28c44d58229041d047e46b86c5105a1742051c0a1083a38c419586fb0ae21a92019c0a3023e011c007812300661ebc45c8a8b1ac6331c3d788b9151609e42ef81270b9a1af413a8b8d000a2d545cf8bbb11ae0a54050869f00061b7c379857311fe00541b3840a84eb1ebc45c8a91188e2d5c54583750e42358c68782b5152a24dc136806b090a2ae46dc8b3284db1ebc39083ef16ae29cc044844113663bb468941278f5e22e45448a91188e1c841f78b5715160dd46b18d0f056a20e423e8b8d1cc20a42019c1230146047c023800f172e2ee401989e3151622ec32181270d7a09d4378826c84eb1af43218bb9122e2844379826d8e2a52dc0ee93b2824f011c09180a300662a2c5dc89e3172e10f486f88bb1386047c13c800f024e1f74a5b834d04f5049e321843d0bbe02040938bec8067011c5cb8bb915be003c2ef8d0f241630547038821006624840c98c0e8067011c5cb8bb91a1e30546b48adf001e09d45e9865100661d5472540339a1e482c56f8c15104239843c8897d006629d434885dd1ad210f49148e47000a27b46b188b91b2e2a546a58229126e311451890df090627bc82d835306da1b9c13642759a1e482c60a88211cc21e444be803314ea1a442ee8d69087a48a4723800513da1b8c2df89ef06a60db4136c8fb2882057c70a85570d19048e13687af0246047c13a80a2856b208c47282e70eb90a663d788b91522311c5458289086e563a144cd0f16a61ebc39083ef06ea250c4918abc84db048c08f826d05122a2a136c00f038609b2144c0a3008e2e5c0918919023e003c0028ba9054e079c136427583ce22e212cc91910f2220c9aa41838002003c3328f97293e114c06986110b5e490c5a1853a8247028c040800f0306172c32881230f5e303445c86a716822a2a091c1831232003c087804717da2e5c56f800f0306194408f83471232028c2ef812313862a2c45c87ad1ec2114c4258b6d11f61b7c374927d1f4a1a9c16b8f1515422a8c4dc894d069a17ac62d8fa11969048e74689191a1e297c5aa87d50f5a1a9c7b08b49109621ac62d83030cfa048a0c1c0a30102011c746800f0bbe060c3d78c0d11722a2c5488a891ac6343c6238d6b198e31b45ad88e505ce22b43d783ef00aa0ad45aa8bd48307047c1a380a3008e003c2ef8adf172e2fb45e9826d151609643718315030509b602388bb08a6245a12cc0811a1e297c5aa920b0faa23943d688ad1ec216044258c5a83073a342df8123151622e452b8fcc824702046878a5f000a481c4f7920b0faa39841a986af05f1043e35e86f124f9028e000804717e21c843d78b9d023e09e400788b91522311c5ab8123030600045df87dd0f5e22e45488c47151635a46b18b9d15d609640518bd9081209b435e86610de2043c030426d80022efc39087af07de2d5c5ce8aeb165e1e9c5188ea681471c843d788b91522311c1f78b571e96028a12cc0010e421ebc575835104523cb4278837718da1d7c0c884a681471ebc45c8a8910722a2c39080a31e7e0d345a289ee830700045f887af0e4222e45488c4716ae048c0c181c3923208349ac949e830700045f887af0e4222e45488c4716ae048c0c186bd037719947cb8c1d2215060e000818317b1048e0008bf111722a4462383ef15162baca168c1111f623f40e187a7024623341a68f811b31048e7c080a2823f047c1f88259008e577c5458d0f24164d146b18cc7152a24dc5448d6b10722a446238005001e06ec144826d04ea2ddc5bc8123087a437c53942758ca2343c90580051ad2358c1178d97173e048c1cc426d86ea1c841f78b571a1e482c2ef8369045e0a6432186691f5629cc1368bb3078e2d9a136c72104ea09b21b4cd0f24162df45bc8f4b1c0e250c3cf877d11e90a666b48d0f1ac608bc8808d9709f62ecc15a85cd18a90a265dc8b830532381a0ddd5df15164d146b18cc71522311c48c81bb05121c841f783690ca2343c90581af03de1be44a187171cc21af2183c91922162202144c1bb1232577c5458005054e2ea20ddd3452bbe2a2c6b18cc7151235ac5488c471a460014144872107de06ec5bb8b7d056a0fca0ddd5df15164d145488d231ac6331c1448721188e0fbc1da8d63045e440427d83751a1e482c4f685df060e398453985a50d221ba44fc89f511fe002c77781bb14621a321daca8b1ac608bc88084fb268a331c5448d6b1522311c15a83078d7a17343b342b58e4216fc4f7835307690a26250800517062ea4117830707e60a2415a43f184b2047c0239345001e52945cb83f117160fe45c8845908d911f675785a508df1104ac7446d971a22e45488c4715120fbc9108b751516358c78b883915861f74784810729e6337455c82df0dd22a0a22cc00f0893246415343f991722a4462383ef2442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24647cb949f08a6212c05a8bb5022e44ec23688fb233a3f3436f8475174a1c4c7d286cf019502d6a4f881507f20fcc0e181bb0d4e07c2038c07100660fe42518bbd17262da4573800f0bbe08bc2d980b50ef22014089834d1d6a303c5808b87191e292452a87c304520b641988019176a2fdc3ad8b551652278c26e87e286632b9c1fc8c0f01a23ad412a873b10ba13a45358899115e4e445d2830996a22dc205ac03300e22ef45c98b6907f22b9c5bf8721016a2e94402834d07c22c042e08a551272256c59e42318e8215d205ac03316fe0fe45b48b9300e2128c0078bbd07f22b9c4028113069a230c75a8c0f07c2323c13080b504620c242e28a310fa226c419990e113c6343c4728e6110421692184c6510d7a3b3a117c34f000a11ec4f188ff21c223f464790df195e0c2411782310ef9032e179844f2c361c1406542598cca01fc60e92b324fa07d402786770b5a3ec479985e68307217ca14411791ae045c00786bd00fe49f4a4f818303ea1bcc284851300ee0cac6114117821e003a038c03300e22e9408b803317262b9c5b483f9176a00641e48bf704b21b8c2df8d311f9a0c544258c9110a63b143ca8b87045e546c91c90b5148a11141a8835313d6159455542599232003c2ef803317262b9c5b483f9176a2d544cd801907922fdc25085cd0d7a096419885b3052a2cfc3ca8b87045e546c91c8a45187a315c5518f15115a16043f887f710aa214c9ca8f4d0b82170c58891b5118d0cc648c8cff1d8909665da8b7f19fe3dea08bc071022d048e3308a64822f003c48c8117042a08d208bc91900662e945c98b6907f2003c5bf8721022e0cc42d983f30dc616fc09186af11c642ec550857f2869048e0198ba5001e2da45c9891916fe045c19885b307e616fc39086d500662e940078b6917261f7448c8b7f022e0cc42d983f307f20f245738259293e2dc47d8818102450cc61fc872115ce0d3c00284331b92294c91c8aa112b608a41988980822f00cc5b48b7f0e422e942508b9307f2205441181170b7e527c5c3822f069a32b22f3c9190cca49f403f8c1d25663f9c0fa910b009e36a453c411780660fe45b4882110461c845c9800f0bbe1af409385b3069e0014529895b16ae34e45c3822f160e122c71b89b511fe045c4bf861b0f1d045e1fc8b930b6610cc1a78ae7124244640c489b5139a25fc58d8bdd0b82170c102848f118d01c6038800f00662e4c5b483f900320f245fb8919022e08d4262c22b001d045e2ef8b9315ce0fe45da8b5514a600645bf810f1922467471683ef19722d5c7bd86e913421e9c4d2834d09163e049118a31118101c6038800f00662e4c0878b690c121f742e583f915ce10cc262923916fe08bc08b8b86898b1c841a7800508663724529923915422a6c1f78b57046208a45248981139a179c5ad861480e3003c32885cb00662e4c5b483f915ce205448c810f0bd25aac08b873b10ba2e1c2f885b31c3e30cc03e8a6b2d6650a40389315098a1c5a2f8c22f000a38dc245899b0d6223fc47e8d3f008e1ba485787a88bd3003c01983f916d2043c41088230fba2e4c5bf87210bd2112431041238b4a230c1a687210bfa048c4e18a530be118865c983f915ce16cc5e5834f1c6e2a8454d82291302273430ac5c5138917a65b48b7f07f220844118ae70d62011c2f48609889216ca2fec89312be272c62385f1a52a0fbc3cf45e98e42001452983ef16ae248c55e87a88bcf0d3c9048a31100238ca2f2caf91f9e1e7a1d8c0051386305c3bf903a80e3236439d88af0caa1eac46d83b1273a0cac48e4001800201c228fc0010a3d178e00086dc8bc3000435145d180023bca2dec0010fe916ee000863888e70004239424f8002093a2d5c00116b1167e0008cfc89a7000426942178002085a2ccc0012b35163e00096488afb0004a344557800257122aac0012ba11546000947c8a6f0004a38452980024c7a28dc0011a8d140e000949a89e7000453444f1800250b2270c00128b5132e0008bda898f0004a5744bb8002512225bc0011a4d12c600094a8894f0004697446d8002490a22cc00115d5102e0008bf487f300045d643f180022efa1e3c00117390ed60008b72873300045e6436980022fc2152c00117b1084e0008848841f00045f541e780022e220bec001175d011e41182a480670004023803317ca2e545f5800f03ce2edc1b4820f280e3a345f38081042639ac5518ba7129a1fc40be8f7b0aa2173435e88d709950dde2e686bd0cc21a6a02ecd0f1c0e30542c4800513da35a45448a951a9635ac49b8c4521a23d2c0e287a90f3e280c5058a211306209402e8b3705d21adc0f196370c92310a1b4c00100662fac0f39433176e011c5f28b9515b6184c10794071d1a2f9c040821315462a6c553894d126e1fc40e28f7b21be16743d388cd0ab61a041b6897e841f00040198beb03ce2edc0238be5172a2b6c1078a8b11720be624082e799263ad213dcc0302624eca107c0010fba00cc0f38bb7172a2fac56d8d0f1ad2381c60a858911ba392c0c982e919e9079e0198047041e09ec0be8047001e0b9c45c81e715150b9e9a282a7a93e4d640dd41e7800200cc5f5820f04f62f442df86e3008e2f9456d88b911f6215c0f38b811c1e3d3433389ee84f70004107891900662fac0238be5001e194413d94071d1a) (ReplayFast.packedGroup 6 0x1fe202eca8902ea2a2c687820710722a446238acb17764fe41a6828d09363f7c53e894903761692025c1f105be235c229800f0e6a20a4050896106fa052c00a804b17a62b7c1b48bb9178e19147a78e1b1a961a9c622829508ea3e242ec404b801e20a416f896111ae1cd40a58015035e07c41be845300ba0fc41cc82a51e9e43445458a93197e35740e2879b0f3e28d449d83f1001e20a44b083310a360e6413c89e900960ed429b84b72196161435c405d8e8e1f74414896100ba12a412d405d959e2ec45e0805d117607345eb89e916f5052e430814a84b7096c25ec8b91e9e1ecc5be425b9516352c65f869319d22a2c6878207197e1a4c5448bb31aae2de412d87b3144512a63e6882912c24e2400a86f513d22f5c45d80a111ae2a2c6a58cbf1a1e1a4c2548c451c0e11d43538f890bb22bca254cbb316c612a48b9405d80ba2a2a1bec82901421cd446b86f10ba61a7c35286c3078a15cc1be82c306ce212c70e842283e30b7c229800f0e8e045c0f88adf06d22fb45e3846717a616dc62986451e9e2a2c5448cbf1a1e297c6b594ed040e3f7c95685a500c63fb457c89f711fa0c3419b8b6d05cf45cc63485050e5e1fe20f8c45305be003c08b8203006613cc3a3833717ae07c41da82a50afa079c278840b01ba1ecc3948217117a2a2c5488cbf1ad227bc62384b719520d4ca868585166907c600782df022e080c19b804f08a613cc5eb87cd006624643a385e9197e35a445d8a9115122a4c1738c471ad635740f887b3195245345ea8b6f0b6e314c73991730d4e13ec57485490206147459a8d9d2a1a1b7c0928f911a0507c6019869316fa46940f84337923245bc0fb92b30de61bd41e28337002900ce5bd8bc90f6600ca08bc8d70e6a20a405089610656045c7c4910b0bb20a5435f84bd0789080e3e782030d86340c18e42df88a6003c16f8b9316fe2e6c2d9850f063d16f62ce88cc8b03305c9538fa319bd0c7e1fc800513c610cc1a78ae7177a037c590847b1cd6437c2568d3f10b20c7a287c3f908660d3c5bf84670aca2e945da80190b6e1ca45ef82511542037447496a116e10ba645d8a95126e2a2c6878cbf298230141728ac3171e2e5c5c68b8b17222634a4381c508f60ba2172c00503690b7e16f8453001e1f3428782e5078e0fc41cc82a502fa12c47a784270c790b96a6082e515862e3c5cb8b8d17162e444c6847b0c8a3d3c55c8c05152a24dc7fe82e9945a086a172d4c1001e06d400289e3151622ec3218bd71aae11ec74f8e6b09561b7c425832d190e4e820dad4c1173e2ea45638ba31742314c3228f4f0b7a43446028a8b152a352c35a8b0d05d20b946b4893718e2196c0da81c5063d143e007850f08b20f1c1b483990afa05f428d834f0aca13c4205872921f2257c50689b51512253484b88bd0f66079ca4f88151a061fcc3f886c3055a4acc29b85811631159648c87cd10520c1c50781ef0dea0d142b2450f9232003c3e685e9197e343c2ed8ac3171e2e5c5c58b91131a3d3c3229487151235ac9568ffd1fda0b5c16a83c51732143c18345db800a176a2f4c919151622ec5eb916f25661b7c36183c511f6340c42591ca8bb7505c5d48ac717462e8432281f08acb0f1438c42df89e60b7c2b245c1945a467467a4565878e018413c833085bf13cc22994c10aca2e3c5cb8b8d17160b7c9398e6a8aff1a9cad242df971619842bf8b750f6607347808a890d4e20e40df8ffd05bd15fe007873517161964378861302aa104c74d8b5f1616321c28a8e4c882711ec2098ffd19bd159627994c10c2617042b284dd1172170c00283b113c62fb45dc94d31a5216b22b2c5c109e6184c229800f0aca15fc2ed8fbe8bcf548438a45db800a270c1a785431a7e17ac462457f8cb2174c3788ba10afe4e0444b87370e7219bc5b045c189e653043ee8565117217042e1800513c60ec45dc90df09cd170e5cf8ba9039a2dda2e0c4f308a6159445c800f0e6a1f7432c86f10afe00144e189e307622ee4a0f84e68b5b437c66f457f97424e049768b61190e39322b2ca8b1a9635a40028c9d2abe2e7a279c467001d13765458a91000a311c5d48b77229a2eaa233c9190de2418c23386c31a0513160028cca88cf24643789063141e0d141e2445399ee003a1f9cbd31c5a2f520d0cd0303421c52101c3471232404c68181f508ee080a183c829060d070e0e18a8a87931d3c1b8c28d283e2be48e9879e86df1d3c3fe85a483931aac2dc88bb03923332085d53702150cd6300800e866735e4576908c8663166427942e79522311c06e8e8f056f45345ae422f86e20f82114c40b0b32467210ac399000a2e820f8c8bb151235ac9568a8b1a1e081c6b488c32bee397c7f641c3997e1aac91580fc837725141308d52822f02847c488d9101620241be8b1d059215c422883348227235c05086a50ae615c41b387e481f7097c75a40b5973254046228bba80e31b2403b40338bb622e2007c0b500e21eb40198b9307f2003c08984a315ce0fe45b48bbd045e16cc402834d06622c0400c8bf71302305478788ff0b6a343c30e8ba50ca203ea089c03317260fe4007811306de0d3410a84c517ee0adc23381f08227246411a40b580662dfc0388b9307f22b9c05a8bbd100a0b9a05ac03307f22e4c0388b7f076216cc1a6800f16d219943d88b870e42)) (q (ReplayFast.packedGroup 6 0x3f32086c00f19ee004432c804b021a0f1c5c58b8f171a5304355847b1d3e07c474e422f800a278c1a78bb1159e2d9423d827a821b003c0258659002203cc086819d869e33dc3e6836907e212c41cc84270b72046480384ad065a077438a86df1ef6102c414910b110904664f28d4b130222e43bd8e6a821b0044007804b01e60d3c67b94c1000a2a2c45c810d0dbe3a7c47d8bb917621dec3a8410d8096196438a81dd000a278c2a184ad07622ee2079c00f19ee05f45d48ac717422e7c030c5b907c1012e32c891924b61c4c0fa96b31a060cfc5074011801e012c03083f915ce2e4c0088a13023603cc5d28309177900460308b93001e012c00883f90b6600144f18433069e1edc5098601174a2e6c08686a7078a27c45b88119177a2fcc23d90e110960cb4b01410d8c022e6c50986f507f208bc5b88327033a2ef2008c0611726003c0258b3f07f216cc00289e3138610cc3bc8747224e2e9424594e11e0a40ec5b8810d02322ef499e851f1a7e004448a422f87f200144f181190ce22ef423d8e9f276607c636f95a480c3003c025806101e607c40bb86f50132003c08d8a1311ae18045eb88bb151632fc68782070d4e1afc36183c50a6e239c6818425261e1764352822f009e0dfc6dd8576845f1edc1a182451f8637ec3bb420782ee1bd446b87b70e660a5434e88990bb213dc9768f931052263c1bf41f181e62cfc3db8733044a081c0f8422591322a1411241f1967e235c3db8733045e013c6dd92ed0666347403b817112ee07c434f422f967e235c11780150f7a56ac4148d03107a30ea117c8d726761bcc2b682690fbd03ce08d80f303da05dc37a809911ae1edc3388dd5190e1c541b38d030d7e0f141018fc30aee1a94add85d8844b2264ace85d8840f34741e2420385ee0bb2079cb3f0236235c3db87330ce237540f280f311324bb468e8333078a01dc643897703e31bcc2bb40f38e662a1407941e58ce21edc1cb804d0a62153c00a826b0f7a0cf43b68a428237284c19b81e503de1bd424b8177007a076c08d836683cb24643db8b3f03e207d40f241f192321edc59f81ab03cb340c44041ab92321b0c22884770355058648c80af26aa21e2079c7b70e660a8c7e440618096003c3a38061078e2e2c50980f3171a5304300808788f62e441e38ac3171e314c3228f4f180a2a2c5448a95157232fc6878937010e28b467a40f397222e2c0078017173203cc5af864909822a2c5448cbf1a1e1804043cd6b078e0b545c88ac3171e2634629808681e704640074087a9da521c9568fed124641ea030c04b0ef2003c04381f103ca11641f882a502fa12c403084271d3e39ac7a5834f1a7e058480384ad065e32bc5158b09130603cc1da864911762a2c6b489571e3247cc11240f3854a048407981e30732146c66141e583e2012c043800f2982080ca60800f0c022f5c45d8a8b1ad2001499340f3a036173435e866903ca182c8448c3701e608fa101c1210f6e180433880d9105219843e9837f1f861ef41a18015078a06c637a8a3281b3036400289e3151622ec6ab960908f6401c2568e6b10aa34fc19681b110963d7c9de40d9958e2e845d18b9f01b22eaa0f8ca130095021e0078a13010e0a9419a8399123204641da84c723a9046648c916f25661bd436183c5167e3eba043ca13001e0cd42f483351426003c00b8747197e343c52f8005042a1a4c1038bab282e2e8c24d8fdf0c8a018c10d89f7010e215447e88fb061a1b7c8b782e716c1005e3db8d7910520b4c00b404b88a6012c1fc8ae717262dfc5cd8119177a07c45d285b707c107c602583f90232128c5de8b7f17260b7c46b800f0c261bc42e9837d176a00646488729182a027455189e3129a437c47e88fb0fe2120c2de411988a6012c5bf8b9305be003c08b8c9104062e6c5c38467174a045c5da80190e8e0cdc5b8811913860d3479741198b6e1ca465f8a5f14fa45cc91587f106a20d4c2c280b589b62cd204ecd0f14be238c3f886a71ed1012e16f8453001e012c5618b8f078e2e5c04e8b91131a19147a78a8b15222a2454a8cbf1a1e311c6b58937290e4ab405a8b8d038a3fb421f8c051e1228b205acb97022e2e64101914d16e9027602582df001e13cc1be86748097114c00781f10096027405a8adf06d22fb45dc8bc717a610f406ccc530c8a3d3c6028a8b1512352c40f8d0f29da0c1462240b5816a0e641528119081502d605a822f04b622ec25e864301b22f5a12dca8b1a9632fc3498ce8845f2ecc5dd81198e5257da05acacf17622f045e480b5117607343218bd716f603663e689e9072e013437985af247a321c8058076816b10f45458a91152a343c6b48c47126e30547038fdf21a207147a58589011224844d98193031e0de4651835106a61ecc1d3409d83e2114c0078747016a2f1c5dc836915be046445d94b71602303c4dc85ef013a036208cc36915be046205ac04b03e202d411441bb8b3223f205ac00f08a60b7c0f8804b29ee02d445c88bb27021ecc0dd8e0515c608ba0ddc6590f9a174c37888d716c62de46438397009a2c2c297852b247a37ec03b86a5048a05dc0bc80150e720b1205ac45305be07c402594f70c260fdc5458d0f040e2a5449b8a91188e297c6b48d4b02ea017421e8c15038a437c2ea8cdf119a02d447c859d0b421ca47ef874f0d2a) (ReplayFast.packedGroup 6 0x3c008805500ba0cc4007801100aa01740908cf7000a020c2dc80e311721ecc5bc8abf07c1038e3558a8b1522343c6238e0725ae2de440a914d1f7a1cd446c8059221645d2041cbb1159e2dec21e87b3039a344c5458a950d5e35a449b81c5165e038c23e405d824233dc3e68613072e14bc00a81b500ba2fb456f8369178e2ee4a5b86ab087a2c041a68c0f1d3a23f452a80d70366044202ec22900ba22ec04186ab045e009caa48aca845f16e41f085b917761ca41a680df112622d44e583c881072ec4567864d07c23ad451285c70b8a09843e8405d9516352c68780831dbe01720dac8292711020e5d88acf19d101560028011001e020c1e38b97045e01520cec099001d052665f8e3515c902be37c81ef123219443dc87172d4e2d1a041c919000a0fdc008800f0f9a33dc0ce845906d20e6404c82a50a361b8c0418829060e527c3e581af03ce212c3d988bd15162a445448cbf188e45b48ad950d0a3a05241cf86a709f64acc25b4083801e026415286e319ee146c1cc85b906d21164278840b015e079c3d98dad117a1a5c5488a890a4614846238d6b09c6020c48240af923202bca4f834726aa340c0fa84d108ea12ea04cc0d9013106760078cf7000a00440da80d9033a08be06c8497001e0c2c0f787cd1232070c25e8a8b1a1e329c96b8425102a13443e58345227623647bc891d0496142c3bb41c399ee24645e080330dc620a467887ca836b33dc04c8055033b2b7c5e3819d17a5015604c87cd060e33dc48c8055023212f45458a911a1e311c96b8815024a3f345ea914d16f9046648c80af293e0d1c7cb93551a06212c24388fc81331f3448c804b01320464027803b01e64d5425f8e6e8233012c32c8cf70f9a24642a6923d0a5e178400a833f07f503ce48c916f03ee01b4b5940998096196467b8919015e0d1c7cb85e103ea58cc1fd40558f0a00ca002c00f01e62e4c5bf85b3000a0c7c3b8400581e6015400885b307f22e4c00289c308660d3c5bf8099001e33dc06c8b9b174a1aac4f88b7113d240dc5c340f383860f1c07981b507e2109c1a784b106d2116402a8011001e33dc1cc85b9251e08ec08c83b50df2196425584ad03da045413d87b303ce013424c814d1c26076a0e1c0f3036a0044a6081c3171a11ec00787cd19ee2e3c6538e6b154e212c939893710522adc25541c381e606d402a81af00221314a60800f19ee08bc11b81c30c261b8c74f8d56846f00144f1834f29822f1c5dc94d309ce1aac3a88e6b0fd618d20e1c4c5069e3ff48f1879b145219343558ca722822a845528027051903ce0da801101e62e2a0dac055002206d456183c7172e2e2c2298b8f03862e4406cc1ef123203620e1c6ab18a63d3c69890d1151638ac68641b580aa004400781c319ee08dc1b4845903de24643e680d9054a146c37181b5069e09442178431123207bc06c82a506d2146c350839908b24acc12283b50fba20a406e949f03ce1ecc6d788bd0d522a2c54485a51ad227b46b58a01195225d4370855e84a324640f780d90a360a943e6836908b209440dac6a7036a20a4a4f87cb03ce212c1e04251923207bc06c82a50f9a0e649598245076a1cd44148933246908ee67782a4846f131432181ef123249d438d41c383de24640be8ac708a62e8406c8ba3033b19140e18f4e81b31be46ad405580aa16cc007801117260fe4219834f16fe1f3467b8b9b0d560c7c1838bb50032324437e872914b9015602a86a70022003c3e68cf7033a03641e382a5036a0c1c12841b582fa0d3c15286e30a360e641b48245081619c4394814081b300440078cf7033a0154353874701b22e5c5c58b91171e1b8c6298d311dae3674246848f021b434429083ea81b306740078cf70f9a01543538011021a0ba40da822f01b1043667b87cd060e0914086916f11761b7cb048f7b2845067632c800f19ee1f3402a8011033a11641e3836902fa0e641a785b9046e0fc42588427023212b4255928f03ba0cb41da827b0f66079c1cb804d0a5e14ac91e80150bc206a468d82670476575a13dc5b9069e22e46268a8b01ae408c77c872d106628aa11bc7cd060e13c460b419d801e33dc02a86a7002206745cb8b8b171e16e411b94c1171a539c6898e6b15421dec5474237801e33dc5c785b917162b0c3e686a7060e2e6439482370f662dd40aa83ce846f22e46068d13152210dc6238ffd19c50676309800f19ee06741a784c508663aec71b91411a262a8454d8aa5044600a44e6827b00b23efc374822f0dce0a345e38bed1772534c3a88e6b0fd608da146cffd051a1e9a117c1210c9608ba146ca2712d610cc1a7914f0c9a254c3a8872d13a501663e6805884f710cc1a7800f19ee0ec4722916f04d71b7ca11419d801e03cc67b8ba117521f34183810d11724e043d98b6116ee0f9401d410d951613746878f13293d021e68789370b821e3202ac00f0e8e33dc0868055033a0f1c5c58b8d2982021a0cec055021a003c67b8011033a2f5c174825b854a09462588d30833b19c4090800f19ee1f3406c819d02f9036600782e905ca06d4a608d5713c6036423d90e11052442c55b4055821a003c67b87cd00220c1c9598055048b2f5c4c4823f069e131422c8369054a0ed41cc84f108161b8c06e8729270a09444c089050a4610c42178a2f0776248a11fcba32a2a))) (q (q (ReplayFast.packedGroup 6 0x1bc41e2805d153d027636f809c821b123c55e410ba90e086a07dc8af0ce614cc22e406b80d6325a042d6630109037e05f80dd85860f1205fc2950246005203ccce301390196376905e80bb174c4f34005817e001202acd030cd500463ee8cf4800b019402e8011000a003e7178ba4800b019402a83f708a6017400287790022035c007807881af0dec152400f8242003c04686ab07ba190c6ab86450902167c5c884d31dd603440f2804d08d102365e0925d1761019602a83f708a6017400287790022019403cc07907f22e4c5b88b9b2b0a2e9203ccbd71312043445d86c10dc62a2c54489ed1ad60ff41e592ad1a620c541048f9d0d06042c3d4406580aa004402e8453131200140078161066601945c98b9b00322ed41fc834d174a1b8c35590bb1d2e22d2032c989001e1edc3bc874700ca11641e382a50a360e6420586e3069a19c495986a7028201e439787311b4e003450d89ff1f3a139428e859b073e28bc27d92e880cb048403288bb0d820f745458a89171e2f2468788391fbe39841b8836e80cb07dc48c89890c86582492d916f0d4e1b7c046864515a62e441a6806501be270c47d83710e9e42ec3f488b4811b26245c78bc1069a3f3442591d7102a0f8c85d40659a1e27b446489ee80ab114c02e80050ef200440328121011a150c637810702aa053402a86e30dd21b9c6ab8ad317462e445e085bb1602305c06b8a55123d01965eb806501ba0fe2032cbd702aa262445d810d15162a2437183cb1a1e03ec41c901525ae0192046c00f000a005c008805d08a61edc0a4812102aa26248b7867125661b7c353808d07f22b9c5c985b3173600645da8433091623a44188fb5153642844828731139a27ac559408d82aa26240a68459078e05f4152851b0732079c263840b011a01e40a089c314361cbc398903b2b3235cc6a8414d829a01561ee8055171d053674a86451695052600281bd001d04364c48ba5054a2e445b38bc10d563a92083cd31054903ee10a8b8e81bb16cc5c98b71216e2e6a041cfcd18010196263855080bb003c00287b700ba1be403d80618cb214cc339939880bb322c0074055898a22ec563808317410016008800f000a01541fc8b9300ba2ef425180650e6a20a446c8061174a1b8c2df8cf717361aac7e68edf10962a6c40489eb2755018639a8b7f15ce0fe406e80611735037657383f90ca203ec7678b870d9e1b4c726406596fe2b9c1fc8bb5003232443948c1515462534aca884f0fe22cbc7bd919d061a156c33c87a706da297202ec055000a0044007810708a60fe45cd86ab174a1b8c48c8b930f9a01945b88bd701ba48ac02e8a0d10520c1c4f5949f03de473c0ab814c80cb1f345d285bf12322dfc5c992b322de07dc0b08149092e074c0a68bb50032324489d872911020194086414d892e1f3441488d91f1222fc3bb85150a161f9a0a4d16f25661f345d285bf0dc624645bf83070cee2ed400c8c91034e1ca46818065033e241423a810d88320aac1a688c0820f00140ce801080bb0fe45728a0d18ae16e45bf8ae7176a006464887291be225fc3f88443088a0d444c340598e522a2c6878a5f11c61fc433c8f7a80ab016402a8011001e1d1c67b805d078e2e5c5c68b8f17221aac3718c531a623b5c6ce8483090a043202eccf700ba11641b483f1054a0e643718d3121a2174447d8483090a14843c08db70f4d017667b810702922f4c5e3864500b9052667b810719ee26240a486ab1dbe386c550864514aa2b4c592414999ee262456783e0820f2b2c6ab81c91761020e0a48a8a80bb1aac70d405980b201540028011001e1f3467b8083172e08a411d805c8107003c67b87cd00b201540088083078e0fc419883990b7211640d7823b076a4e043258ea5069a2a2c356928f13de3be465f84390e5a478c0e285588107003c67b87cd00b20154002801101062e340a6805d020d05365c785b90d562b0c3a3823b16be3a6c3258eb9151632fc68785f511ce238c70281158b0e10fc67a4083801e33dc3e6805900aa0014008814d087a020c02e822f0d5616e46898ea5046d017632c8cf70f9a1be404b81ed1296045490187150c7e0004239805d0a8a14fc57691350ee61ce416740838cb233dc3e6823b0106091435585b91d4a06ca122cacf05f1020e21e88b91a261aac041423b8cb21be40f68115009a1c54000805c829b196437c858f176216e47528b6303da045438a863f00020174026853f16f21dbc3d98111902a303202ed23d082e053202cc055000a0fdc008800f19ee017456183c7172e2e345c786ab0b7201645ba87b3039a344c6068a8b087e110465f89ed038a478c59780e388fa1ea42c385831a7655ba02cc00f00ba01545cb800500b22e647028b8c80bb003c67b8055000a004402e822902220cc40078cf7045e1aac2dc80e31d4a22e411bc7b316b908be5d88acf1d6d08a61b48bc717722db4355864b1c35044602c8cf702220fc41cc83b508163a6c2dc87291b7906d626c8d528223044435585b91d4a2d8c0d9cabb07c1044602c8cf72895016632c87cd0e6a20a446c805922164e244048885002a169c14d854c81072b3c5458a951a1e24dc7308e07182a071475786a70d5e20543a785a517922cdc9c481dd2d661c5202ec00f19ee0154008805d01062b7c1b48bc717722e0c3558c768107) (ReplayFast.packedGroup 6 0x2db448b84c11a62386460281a71046040a095c8b91e02072454581a71a1e2d4c3c68d3102072084490405d80fe001c39087af11722a2c5488a951ac6343c6238937198e0ad4910805d02060a6409f806514e6276c0d38bb082072e8c5cf9417174218a47a586451fd90176002807f0f5e22e454487211522311c1f792211516358c68782b5198e2a5449b8a931aba0dd44e7800702560a642e6805d102e04fc03287a914e6269421b8d130d4e064c0c4818f29ba069c5b186490272040c0d988910c3e530c20282051afd06ce6b589cf0e4227bc99b820b12a2100c3c488f90c45069e23d8ab8827f2ecc216847b0b5904ae00285df00fe1ebc45c87211522311c1f792211516358c68782b5198e2a5449b8a931aba0dd40038ba3173e069c7a5847d0f4e29cc2e689f50882344c353819311ea063ca6e8b610c9204fc14282810ebe54ec5a7407f800e01fc1b4817d041e0a9439087af06aa22e45458a89147627ba085d3370f5e1c84623895b06ba4ab459d8ffd074e129412e407f800a001c03f8ba717a20414122407f800e04ac731812b00fe001c39087af11722a2c5488d63197e343c6238cc7056a488414c810a825701fc003812b175208ec5e98bc71b020d5424588bb253a2a2439188d0825701fc00387210f5e22e45458a911512358c65f8d0f139e311c66382b524420fbc08581f900ca250c21b81b311cd042e5d181e5282e042c5d0407f800e01fc7318005000e01fc3d788b915162a246b18d6b198e0a645d180530dc628fc5b0407f800a001c2e686bd29ba01fc5d48bd316da04162608c1b29c101fe00285cd0d7a001c45887af11722a2c5498d6306ea3574663807f00ba02043308fd3010d01fe00294dd000e2e8c5b086490cca01fc30581dd01a23b9a043c0050cca1192008c00527ea192c01783b4800f004430981bd020a150c0038be5176e2e9c56d8bc5085a021c1aa87ad268a04ac5459167082504ae0028bc511763a6c12b8b6a800f00140de81050a860044125800715be2ee45e3842d03921eb49a2865904a21aac0958e1904af054c1cb4251977210b430986f103f22a6c4f0886d049f15fc2564007837a041412586130f5e22e45458a891ac620e466380068497150c5d48ac7173e1ebc0d388b9184a25945458a911572311c94d8a72820b0044309810517ca2e9c56d8bc504962a2c5448839000f001c0fc424b800a22ec3258245805e2daa0fcc48b06aa20e42c041058022184c0fc8adf17522f1c11d88bb15162a2465f8d0f03a62d4c08280fc847700145e3864b005e2db20e9cba909160d5441c94230bd634fc0e941f98f5e22e4545837504761ebc45c8a8b1ac6331c1ba829903f2017211dc19d1ac61c843d78d0f056a331c65f84a100222e840f2822f03f2303447286b5162908be0ce8ca709fa2b9210ac0050de224640fb83db0cba135438b41f9800a1bc404089190cb20364106871b0202132426a41e5800a2e84325802f16c1074e95388cc810f22e47808a8b152a2ae43598086839310b445c8f0115162a5455c86b31a1e24dc5a98e9f1cd6437c6b084aa820b192c2dc86ab15ca4cdc06a891282032054040910b110d01763d788b91516358c3908d0f056a2a2460688e5266a10dc45684ff0b4a52d42384011802201741b4817d03ce131ca83405d80224d1445c8a8b1ac6331c54488391522311c4e78d0f0c2604042a18fe500ba07e400381e510da10b433d8f5080bb001499e884b1fca1b7c9a285cb0ca239b430986bd29ba181c27d81050392198402e817b08ca3dc4127823d178504165d48b77174e2e7c5b0922112ca041466f410180224d1445c8a8b1ac6331c54488390c2608540e9810d000e2e0ca118f0d06aa305c81d8f050dce17ac48a8257020208a63d49057106508560028a8b1ac64d1432885cb0c261af437896690c0e13ec0e981c90cc2017434f817b08ca3dc4a0e823d05821d0c87b41d381b2074a0fcd3451516358c6638a91188e2ea45bb8ba7173e0dd49108f1708f9074e0028a91188e172c3288e6d17522ddc48c914d17563ec4885827c802300440dec369041e1c843d7817d08b2184c45c8a8b15222a2462388391ffa0fbc1aa8ec520764a9c4f78261187104de002824304724c5466840a9800a0d1c1ec86510b9630841a08d350d9e011464081ef1b9e50a488782a0802300142e5865103a606f473680a90f5a0b6c16b80751bce0d8c2d182110a8607940958be500222a8452a903b0efe4cf2008cadb1a4a1e3435886af00220202095c42d0f5e2db41aa8137117607e44e189e31e0a04ac25641f9885a343c4e78d250f1a10043a487c6826f2a2c5448d0f026d07965658bb905322eda054c8b91516358c6638a891072343c2e5865103a606f4309800717ca02a41aa848b085a04de7238810800f043414c91e3284a0d54245903b000e3be409b40a9800a172c3288bb928460f6448c80a90dbe317444d947a83a7001413c8ba9158e2e9c13a87af173e22e41a38a8b1a1e074c30386a7262a30343ea845f102a201c43d41d38f5e22e45458d6309f634e499a41bd800a172c3288e6d0d7a1bc4a6e81bd1ee206fc38a80951cf207e20e4c0811d1a1d6ca5541bd8d8a47b20d9c1891ea1069e5d48ac704ea2e9a0cec36b00090586355808c82ab113c7d6414d857e10620a4c8d90ba6)) (q (ReplayFast.packedGroup 6 0x1c740f48676827700143e087332ad24bb403b86c302b104160028007005e040c48c804301861f0445d8a8b1a1e041439983ed2ad24bb402780771b7604ec40a88e30d4e3e4436f81590d563a520acc0050f821cccab492ed00ee07d448c856f08ee2cfc00a833f057104ee00287c10e6655a4976807726f20a740fa89190f9618b4844884b04820e240b381ad01060f12082c005000e00bc48c8043018622ec5458d0f020a2a4c6ae80570206128404087d5180a1a9c0ca84250256013c09d8435027e06bc2b786ab0d5e2f242d28af9010504fe3e08b3f0c5a3d84236833f068a01dc00a85932c7d04ee0ce8ba117462eac5bb8ba718a6313c1168b14825700147cb837310f5041648c804310ba0d2c8eb88151f62238c0fa86a70d56420c38c41038f820364030845b2d65010e00282350086527a05bc00517562ddc5d387b515dd02ae0ac86ad0856065a03fd3d3000900de3c6858e802710dc4744007800a004c01b80070996249c278933c8027004c01b80070a8601fc5d48bb9085a0d5467b8bc7194e1d447358a9b139a20443f58fd680ff00dc2a18013000e01fc05b80ab085a040c09d88b9027e2a6c65394648207001405b842d0e8e1f744938103039a2dec1aa8ca70f062a6a055c005000e00dc009854300fe02dc0558279124e2eac3948641031102de0028b9f06aa51bc8ce8b79124e2eea03fc005006e150c0098007020a01fc828813b117222ec3d6813f0c862a6c3c68d25102a1a9c28887e11a5901fe0828013000e01fc09587cf016e08fa082c005006e150c0038b9f06aa51bc5bc87cf0db62d8c08280b7176504ee23d8a8b152a069c68789370f1a34948f1919d021a3ff451685892af904ae0098037158e54545d585c316ee2a4402c87b3188e207c40e93e508f9040e23d842d15162a540d38d0f126e329c3c68d25159e04aa055c013006e2b1c5d085c316ee1aac2dc8a8b1a961ecc6898c0d197e10fc22091e3165e071423e879b1c72161c4be81cb02bd01fe828800680d32f1c3258b6c807311e43804013807200dc0098ba917722f1c03f8bed01562f4c034968b18a619146c0885310aa069c16a905a815700dc0098bb9175210b42a186130de2074c54d89e1151221b425688bb0d4e0774321871480ff00140098ba906aa00e45e380370a86001c3a387dd124e2e0c03f883903a64cf469f8d6480ff2ee45d48adf1536278443689db0f1a051c0814013800a00dc2a18039000e04ec0de807f027e2a2445d8bd7126212f4009407f837a00e403f8d37015506f609d88b1006e001cb2a81b3800a20a43308735163a0d8c45485d90482439209dc0370a8600e430986f1027602ac3d9813f1536278454480371176150c0038659031206cc216824f1a4906ce0028bb116f2192c4ac8b62831300145cf8ba116ee3a6c4ac8b60827f20e499e93f90efe3734a8a413b806e150c00387351052049633086f10ba6184c99e8fe51a7e212c42c8b1d10162024466856b0ae206bc00a82c7057a0f146c5807680ff22e45488c471516297c6878cbf007200dc0038747015601fc7df90d1109a1ca465c8e2d233a1bb4a88950d0c2e0c4402d849b290e2824671855d0fe102ae01b80070e8e22e45488c471f7e01fc3948e2d233a0fbc09d407fa9462eac5dd8ae3031100e640c8006806f001401b817d06d2001c3fd81e70f6601fc05589fd1396102c54a88bd0326146a01bc005000e00dc01c807f12321fec0178bd711762a2c5448d0f1072020c0d9884b25ae20543e540cd8d262b3a01cc005000e1fec01c80cd1232159460b8125043e340c3d986c304d63e42066c005007222e454489191072001c3fd8cf70366305c425812505722054681833f181a07d43618f9103d636ca025c0e702a100de00280cd006e1eb400387fb016e00bc02786590096064c91e854f037a1784285876d03520d8ca2a40b7800a37f43318462806f001409f803711722a2441c8a8b1a1e001c3fd80b7009e06cc96b8193102a06f648c87cd0cb2283c3e5854d067e493a0d9cbc72a66519a0c9c7cd01b20c1a05bc0b7000904fe45c8a890c2607e401c412d818a1a7a088c02f0009042e3e6851525da44d438f85490a3a32e490a878e806f001400385cb0ca239b47428075000a145c701803708c500e60ce84a1000e044445c810b15162e8c65f8d0f19ee2e84629812d1c4600e4653412d822222e40028a91188e2ea43fd8b77229a15945d54111800a2ea43d987fb16ed042e56384a111722a2c65f8d0f00fe2e8406686ab194e4b5c2dc82eb03ca08bc2c38ed8819b119c003407f99ee001a01bccfb0d4e0442003c00700fe00dc22c836902fa083c15283f10e421ebc45c8a8b15222a246b18d6b1d3e39ac12d86df109613c406683990afa146c085929c819b001433085cd0d7a0ddc2b9856b02f604b44178cd522b2024202ec00529ba021c33282db0e860334908921b10e6140a01bc00500fe001c02e8be5176e2e9c5e88adb292206249a2813f11763d3c4678bc5006e084209fd49115b62e9c5db8a8b152a069c6878937027e50e20c4c8b91e022a2c54a81a71a1e24dc09fc78d233a04ae51681038b1233d202ec07f000e017456f8ba91772534c5e9842d02564d140818bc70c8a3d3c50a8c05152a069c0238937145612aa081c005085a2f4c56f85df09de) (q (ReplayFast.packedGroup 6 0xfc425880c71a620a948fb9126818f00c408380070c020e640be84590ef20d5450982a51e9e360494e8ec515162a243758839018e17ac78289570e6214f2060c0050062041c0038601073205f422c8779020a1eec0f383b51e462a2c5448839027604342dc84c706aa031c06095371a7e17ac11441078062041c258817d000e1f040ad8d31054a01ec93a806082bb001433287c11d7a0d8c64d822b00f653ec616415b8062083c0be80070ef2056c1cc8a13054a15f47a78a8910720d548c680c682b7041c003814f832e01ba083c0050062053c0be800702b600bc2638103020d056e1cc834b1426155ca1382a4829f001c021c919008504b62db821a820b0fb400240ef84aa147422540138d62004a074c0c51b7d031e1aa83cc816f19145e840ad9eea001204dc7c90a6632242eb8e8a80cb00142ec8239018d00de33087d28063001408280070f8203a40778dd70136205401880c3009e0fd445d8c051516109468788e300ca3cec0568037036d02b600287c11a0636ec14e4065800a041404d8815000e03a401880c311762a2c68788e30d4e2a2441c8c05084a03bc1fa85430f82203c0af96530cc2095456c84e90dbe2264096942a8063026c40a800701de03a4082854300f619c405b8065006222ec5458d0f02be238a018c989000e1de46ab9609037a1e341aa803127762a8454d897f02ba3ba452a8d4b0e5e1cc406690111ede22e4141891a80cb001408280e901de001c04d807b0ce202dc40a80651a0637540f980f1190e1b0c36f80ad180a10940d6808f02dd01960328d57037a02b43c68aa114aa352c605861911e502de40a8543105202dc0af81c911c502de7d88fdb190d02b66ab8e9f0379026e00280070f8203bc6eb80e9020a03ec04d80c307ea22ec54580ad0bc600dc7648d0509f643744c4815f02cd00de6878081016e00dca4740ad800a041400380e90136030c07783f5009e03ec3e08a1300ca1ccc97680bb1b7634147f28077078a17640b786df0d3e1a7444a8f928137001c08280ef01f603a42a187c100f6026c05d81e9015902ee00287332ad102b62a1808100ca355c0de8031065a3952032c08100c9026e0028671000e01ec090810501de03ec07485430f8202ec39992ed1d9242246ea807709f609040c080ad03d6262404d86a702ce355cb0481bd029e10b43c6835527763a74550920902b63ba4397873103c603341d4416791762a2c65f8d0f0bea200a0a7cd572c1206f421683551a4a2a8454d8981139a583204dc00503e6039c38a80970692221459f92dd02ce053c1c281ac812f026c04b867683d70f1464385d902de1bd43798d2b167e005444a96308177150c05d81e982be523c0e4caa11a96370205dc081078a02ec032c8bb180a2a2c79d8d0f00ca238a05dc0071aae02ec38a81ed167e22141968031037b5a0c5d040bb8dbe1bd43798b3f002a221418c832d0f4a00c428e80ba81f71f0439d885d06fe3f0c44a907d052656247f740ef800a03a408280070f8203bc40a81c90396030c45d8c0515162a242128f3b1a1e20e447181bd000a1a9c2a180fb1982594c0af850b04aa23fc1b1933b0dbe40646fd80c50d39072e002867112620f7c02695bd0a9e164c10941c9800a03bc07481050a86001c3bc87dd101e3ec497380c311764cf454488392ca60c4c5848f4d05162f02077c00501d204140038d6f01de02040bd80c3117630145458f3b1a1e523c0dec1b70b1e1aacaf541b7800a041400380e90186284c032417b800a1f0433883df009a0e5c9eb8db10a5a069c0738d7c81df00140748105000e1f043bc87dd101e3f0c1a180ef018622ec5458a891a1e3f9436f817b02d70f140b5417b8796057ca02416b9f860d0c42e873b0cc21f4c4058809034e3b6c2b584e900ee22640b540ef800a1f047e18343271219c41ef804d27ae153c1668da481d3001408280070f8218043328ebd06c606dc0de80e908da03bc02783f50912144c73b821281df001407782fd05fe350a077c005262a240403b40e9800a001c08281b7037a01bc2f1860101021f043328ebd06c6150c0f2804f07ea1224b4085390a2614cc0bd88850f3a22a4204860301de1094602864901d105ee00287c10cca3af41b181cb000a1f0498a81c902f507963e08e5503a7001407a87c10cca3af41b1953d262a4e440e4c349010e22646fa406f800a1f043328ebd06c6173435e8e6d010e537430382db047a0fd4037851317864b1c37a82f72d4906f600287c10cca3af41b181bd03920dfc7e1838103970bdc17a8bc28393001442e873b0f82199475e882d1f6239b444c84e9150a15d49b641bd800a19942e686611cda3ec41bf41b7800a001c3e086651d7a0d8c082933d109606bc98a824306862214179932b2212377c04841af800a1f043328ebd06c6021c39f826908d62b2444c865f0c0e05ec29f8eb0834f2cfc4ca8014832f00143e086651d7a0d8c10885cd0d7a01bc3058e6d010e1bd4884813705b609a459f822106860bcc4424189800a1f043328ebd06c621740c4808701224c54a9e932b1f850626002873b06c609a456482391132197c11082c102f50196602819511762a2c65f80cd1512297c68781890f1a10d45d98bb100ca16dc7f6831510aa0abc25c4189973e2e845d181b7174d057e2c786ab1c810566332927d2422) (ReplayFast.packedGroup 6 0x103c003835f2bbe2a2c68781b70d4e4c5436986cf0faa115416188d9083607442a28421007e403c00e8574836f001c04396690dc63b82086d345022204840d68ad7036e07fc45b8fe3021a2ec45e28bc715162a4421f84850882311c53941b7835a4d140db8d5729622b5caef8c0d1a2611045458a9105d6311c59781c514e611f45e28c5317a106b69a286ab0b1e1abc5678b7b178a06b45e38c25038a11f205bc04b016e044420788bb1516343c003810711ae037403d822111c610ec3ea42218222103c45d8a8b197e033406e877915122a446918a5f1a1e358c00386a700060204602822103ba08a40bfc40f0f6a2de45c28b7d15c205fa110c1950102044420782130d660884114cbb717a22f9c21f817f9b0205fa110c8390222103c09080df15c21a44031893f14ee0124240815311fa34fc5c2916910b5037e0a98bba81bb001420788bb1516343c00388d7268a037c7f187d5084a028406e800281bf4d1420788bb1516358c6638a891a1e001c35380032816020474694f7296a2d6c6e1875b056a1ad480486908007001446b835f000502de0258111081e001c08380df00f61f0410280b7181a086e40a80fb010108160ee864526ad07765bd87b5178902de3538007020e04446ab84810ce222e45458a89152a358c6878a5f107224dc66e88fd0dbe212c38a8c8703ba12b425788e1065a22147d896090426054c05b40df800a103c00388d706be4d14aef8a8b1ac6343c10288e70faa109405081f91c62429c2ec80de840b001446b835f0d4e0814001c0a103f2000a102d40b01023a3414394f681bb037485341e9888229ca0a9c19d0e46238c0ca800707ee495c7ec8b5b056a018c3a28b15141226ac2408cdd1b464b244ce8a50820f001446b80f50b9a19b4a6e860d0d921b1428480770eca08f40bc8e1680970014003835f0422054c08383df022201343ec867125ce0e5c10d95bd0a9e01dc276840b01ae28642c98ef10a0e012a0e3c3b706dd054e0838153000a1f64338804d0a9e13ec041800706be084408881ef038e1aac8aa8cbf151608120a9c005000e0d7c10887d90ce201342a7839709da37a40418279022204840a988b715162a4454a8d631a1e311c49b8cc701fa2ec45e28bc7165e2b841de826c82a700143ec83df009a56f497380770ce2153c2c9839709da020c003835f042204440a981e91aae3f9c1c888b90e2a12044428a9503ba0cb4aad4107800e041c0e7840b043704440418599233a0da2109cdf9178a339c13b41cf800a235c1af802d014207e41e280038bb2000c05f856b1165041e002800706be084446b83df009a1f64041867125ce0e5cade854f00ee13b41e28a19042608844f48fe7020e1f7c0e7823902a20e340688425000a02043ec804d0ce2153c27d8083000e0d7c108821b03de071c0d185b71b0617e2110c6f11991071e0028083000e0d7c10881ef02a6071a10dc0831d1a1f6402686710a9e13ec1cb851d043622dc5458d630eb62f94a03894e843700140418e8d0fb20134338854f09f60e5c28e800706be0844088815303d25824a58884d0e1d084e00287d907be0134ade92e700ee020c0a480a1020e27a2105c8bb1a221f520fcc005014207e2102cbff0be62eda0fcc2cb075a1d0c965882d17c507ce65f8d0f045d028e00285d311ae11341af80a283df2f1c3d78bc4839700140178ac51b8506b60d68bb082f72dec1eb8b64820f1afc37985630d3903a643386610ae22bc2017cfb7116d007e0028661024615c436186bf01d21a92003c007005e007c20789d7010700143e192e702f63ec40e5402f800a001c0178107003e0014095949f1f2e4de42ca884b167e020c2b741ed9d9600120f5cb3f1cad072668c8004824b079c1eb83b4803f0014003801f081e275c2a181250392256400383bd173e2ee45db87af0e420d5454641e9877a355a0e4c00513ae13bc2074125800a001c4eb840f075e197409287cf048e1184ab48f27072a319c29481f31ece23fa092c007077a0014003840f13ae07240f481eb0cba0f0c5cf8acb17722edc5d887af0e42317c1aa81ff220a2a2c1cb87d91ac6343c28394b527f20bec40a8897024907ae4eb840f02a700141cb87d902a507a6002865d042210543a6889b06c613b47b941c9877a0fc20dec6df190d06de9a786451aae06b61e98b7a834b2ec43258b62831b2dac1ea8bb682fb2db41ea8bb882df0fc41e981e682cf442c7d88886803f007c003811102bf0f0c1da401f800a001c00f802e82b70f2c5e941038de636ca00fc005020e001c3fd801f022232c49f987af293e025c40a8bd70205025e1a389191f2e1f6433282a7008a39bc5a48713012e21aa086c8ff031a1b8c5e0401f800a1fec1a381071232001c1d781111a721f64086801f17ae32c462f93f2808b00149bc8c2110f6506419486e4803f1af42e680050cca527c0438045003e168a086ca8b1a1e2394212810c820f00140038107005d0436444809f0999041e00383af020b24647cb949f109623ec47e86df08ea069483140a9800a0d1c48c85cb0ca239b409b80a905425064aa28d77003e07bc3dc85a2820722dc5458a911ac6343c6238cc711c64b5c3588ba1178a0a245e340c78f9a3dda060c85f110900be0178ffe812700141ec8092806301ec0814007800e041c018817d0182))))) (q (q (q (ReplayFast.packedGroup 6 0x198c00242bd9bae001215cd691000903ae07580048123024400240e781ce0012153c36300090a8e7368004853739d400240c38186001214cd0a700090a4e6b78004851b2fbc0024095812a0012145d64100090a266df8004850f3cf400242859d420012141c50700090a06317800484fb06745a6427ba6560012136d56b000909ae973800484cf067458a4261a8560012016c02d0009097653f800484b721ec00242579dea0012128c4110009093ea3180048497537400242498eca0012123cbc3000909169bc800484874f640024241833a2bd211fd2cb000908f627a800484774b340024239a03e001211ad003000908ce7e98004845f2bfc00242299d860012110ccc10009087e679800481ef03dc00240f581ea001210bc38d000908161c380048407067411941e9872600120f2c38f0009078e1af800483b7115400241d788ae00120e9c44d0009073622f8004836f0e2c0024191871200120c3c249000905ce11e800482df09040024145848e0012088c239000903861ec800480ff0f7c002404987b6001200ec1110092038400e807b01ad0076002800706be007403f804903ce0da43d980e102220fc406b81cd1522311c27088290095038600e800702c20014024800706be007403f81e702220fc41b487b3039a2a44623800506be01fc07084e101e322c4067c0cf000903965e980350b6e4ab201acbd3178e2fb42db83fd0069033e0fc85d91dc901fe00283df048e118403f4049800a001c088801d0ce2012400287cd12620d7c39980bb1baa4bb4965807701e2023c0b686552676038c072885d15823bd444f80ce81cb001439992ed25961f3405d92ff026a225477a40e3800a4b2c1af8f4926de4bfa025c0050f9a24c41af8735106a09cc09a92ed018e55ac885807702d20392024c931000e012c08880e300923b4c02f86ab14f6103c3e6812107ee2cbc69f88fd109604d410f89c90f662fb41db885513061ea469d8145154e24dc0a3817302de2a6a0b9c1812506340c55b416f93d620e40f18cb5095e285c1418e3c828b2cbc96b881f18e504d600288d910521cd40a58835231102c60ce86ab0b72001c1fb8a8b1a9632fc68789ed1cd24b5c6538629165e0bac05840e3890229ea02fcb7b0f662f1a025c005009200744988111081e3b4c3a3812111722a2c65f8d0f00be033404680fd25ae329c0258d57102a0bac2408b2f01f634fc639960880bf0014088801d1262103c45c8a891072012476987470242184c03d804b17622dec0c38bc68097067445c8a8b13da343c65f8d4b0222048400383f70b721aac73492d7194e0bac0258b2f0c52017c058cd3f18e633d471c85870b0617ec82180b12065017e45c8a8b1a1e18a459792d7194e0bac2dc86ab197e39a44f6800707ee120ca5b91e301c5012e0ce8a8b1a1e4b5c65382eb0b721aac65f8e6913da352c00383f7177204d40a288c323c6017c37487a913b2111a024c005000e007407081611162235c338893102221f341af804914f6120447e88ff10961b7c0d98c870096340c39b8739110a05e4101834906360c5c21141618f9a1ccc05d804b020f0f140014049800a001c00e88d70ce224c4088840f0f9a0d7c45c8a95126e041c0028111003a24c400388d70ce21f341af804911fa23fc42586df190e340c442820306920c6cb16807700aa0e8c1c292ed03ae4fe2024c005003a24c476987cd000e19c4088840f117205845458cbf1a1e03840b78bb3290e360454494ed0b6e2de40668a911a460484248879f1fda24ec4d682d700920f148b28003073a012c38f8a8c82df001454a8937000e235c088840f003a0d7c0838d5682c3001454a8937000e235c088840f003a0d7c5d881078902337447e86df1096321c6818885065a080c25584252c59038600288d70ce21f3437885d3190e150444b8f588097001446b87cd25da55a4965807702e203c40478ef4803b007408383990222083c025816f03ce47bc54584a707e204842cc8d3f11fe038459780d70dc601ec1b481c50e4225943cd8e43121903860ce811102de079c8f78a8911fe1b7c47e884b07e220e49a6867107322a5449b8a91188e2a2c65f8d6308b20484643816100f6146c152927902e6085c73f82d909fe03820b9c459000e1a9c001840b1cb2206c20f4161800a079c08883f1000e0d7c1b484e112ca07e47d880a1163a03fc2ec91b2820f001407a8111003a083c025816f03ce47bc5488c47094e001c33681070b3234c447e88ff054a102442586df02ba0b4473684e114d63fcc44b833a821b2f1c59781e8816f001435e85cd29b9007602580b7003a0444207810d00f6058410d8c0d11c60814705410d8222103c09093452bbe06b40868a8b15222a246a587d70c26358c6918c471072020466387dd02e62edc5c08be5030f097c59788c323c6120471e80670f360d6448641738222103c68982eb13da32fc0908821026a2cbc220804714e624f4a5b8b83161201248b488fc826b0674175800707ee2ec45dc8b150b72230c8f181450322061c37485fb0d1604d43d4401d800a012c08880b70ce203d400e800501ea012c0888671000e0d7c3e081d31d7a06dc98a86cf26561d94442888b047a2cfc388870303ca05cc96e847503b506de00280f50ce20d7c48094dd1b8a4b2c3b28899113e364c192401d800a) (ReplayFast.packedGroup 6 0xfd40e5409d9d1a02045f28be7280e02747bd411d803e00746a6811d176d0556086814b8056007c00e84a11ffe22f45488c4727fe047645e8a8b1ac6331c6878e8d0102007c00383f70fae00bc15a8b5b032a099a086c5cd000e235c0158e8d0102007c00e8643021a353418286bd037e233a086c6430b9a001c46b86bd12320a8c93e82db05fa040c15f849505cd03562e688d903c6074c458833b063e364c0dc402b8fba00ac06a8105003a2f5c45b802315122d9457b8bc0820b001c001c8d90142000c08283c481ab00ac3ee801f003a03546a695df15162a446b18c47198e04740d687d71a260bac0a58023176204345e2414b803e00746a681ad1a261f5c17595df1516358c6638a91188e06942208149023e01a600e806882930074952411d800e23640508149020b076c161829881ab007c06a8101803a3ffcaef40d5800e074c00f802b05c6246406a8191003a078c5458d0f11c6036432c910b002a040438d81992716132414340d58d4e2464106402b800e007400f804f005604141fa80d50d4e04744168280823f2cbc539411d8cca0bf4261910b224a0e42038c8d903c6173408f80a1047e01c414c41058056001c46c801f03c6172c32882a31f6209cc06a86a7231e0bf43a183650596052c0db81d081ab007c00e83f51a9a001c46c81e30fae344c40a8425063626dc0e880719b26091a028c5cb11b2078c08f80a1047e38c414c8b05058601c2015c01d003e001c46c8fff03c600ac4588fcb010a442c02887d7102a130c048822f049a50440aa405191620144353891904b102160e988d9059e125c6b34051800e23640f18fcb03a600742e680a103f2044c17c811c8057112400340238b721aac00383f7116e056c7f18ed91516110421f802b197e343c4f68ae511c6161c0318791141225f482184db0109007e06a8e8d0102007c0118279003a275ca048c0d1516358c65f8d0f198e2394a0581fd020a0654a5a8051056a370c19e910481ab1f7400f802304f200740e789d728122a2c6b18cbf1a1e331c08286ab0b72329c47182eb03fa03f40ad8ae522aa18a406a858719ea244c1ab8e5c83fb041400e81a50c962dac13a8b6c820b00745b28bb1178a0bdc5e3401f8046007400384a10f0a04145eb801f03e73a34040800707ee22dc0178a8b1ac6343c52f8cc70faa1ad435981f2803f001c0c888d9003a008c0828bd70f0a038425081e302b6019405f8103078a007c195815482b722dc5458d0f0d56056c47141f384ce0ad416e8be517ce501caca4183843e0d1c1d281f51f62060a082c0e10209064646c849505920b9a0adc5b90d56001c1fb88b71fc63b6454582eb0056161c0f94023846a008c0c8827902b63a342ef801d13ae50246068a8b15222a246b18d0f188e331c472819528162d6c15a875d04fa07f4100897f04ee16fc1f9415b8fba08d40118279003a073c18489d728122a2c5448d6302b6331c1a74235800e074c070832903c608d414582da8047172c0c8801d00460aa474682d50682275c328830486833a3400e8be7280e06341484305981a22e43538a8b1282181a16ace8d0046184c0c885df04f20074a0489d7151630346b18cc72816343c47281951ac61d7415a8b5b04fa1e442e4820113dd0aa6011819104f2007400383412812275c5458c0d1ac6343c35786b111ca0aa45f28bb723c62cbc0e295e68553303435886af0d4e172c15484fb22a1008e0c8801d000e078c17a809505aa088c18c8e8d06924fcc6e1875d0c8630f41828aa300450d2660686a70ca20c1217bc3d504e90646040801d03220d2417b89d6861300745b18bb30c9222dc5448d6b06110d2600e831913ad06461a480810fba09e445c8a8b1512358c6b58cc703220bdc0ad8309069f09d41384309803a2d8c4838bb282b7007448b815a85ef0204003802d11b20b4617a82d5049a22c4184419191722a2c6b18cc70102001c016834911b2205418c81911772120447e884b0ca24c54261852505ed06460038081117200b413c81910b962a5449b80810fba09d42408ab9145a33d432882a320b1064600380810b9622e45488c47151620540f18bb723c6208c390834d1286060435880771a26109432882d1026e085c00388d903c6064418f88970a960b2c048850d0ad217fc73e84f8869b1ba424988fe8633172c003802d03c6074c07082f5012a093418d83190a1a15a4a4a43498102073e0e780068683173446c81e3005a047c050823f00ee38c4203433d840209f20c3c6c50d9209240c380768677078c46b85cd1151039e77880e683731d0c54c4005877200120cec19d03710cd60ce88f0866725b400242a9833a0aa2198cb2b00090cb664680048653306400242ef85de0012193c47f00090c9659c800486431354002431f9852001218dc7a100090c664528004862f4064002431195520012186cb0f00090c2e593800486130e0c0024307924e0012182cc9f00090bfe1a0800485fb119400242f999aa001217bcd2d00090936126800480a7014c00242f5932e0012179d10900090bb6190800482cb059400242e99a7a0012173cd8d00090b966168004811f023c00240a5814a001214ec29d00090b7e3fd80048423084400242d98f76001216ac79700090b4e4238004859f0f9c002408b81160012166c83500090b1e20a80048583)) (q (ReplayFast.packedGroup 6 0x2e405e855f0bee04e434686a70cb207c2015c00700061f7413c802a80df001c1fb8d3108520822015c01d076a0fc474d8a8b197e192c2808a95126e0f5422c859906ae23bc78386ad0669004600f802b002200741da80290732192c107806f017e079c0928ad5151235ac00f801d076a037e4838031054902fe003807183a604aa037c919003e155c205801d076a00a41cc864b041e001c46b80df02be079c45e8a8b1526358c7218d5d1cb2206c5098cbf003a0ed41cc864b08b20a942be953712262c640c780db1dcd00ae008800703a6007c00e83b500520e643258191116e2a246b5802b120e0a94b598c132ce6175c76383ac80571cec0c888d903c600ac19280bf20520f14074832a8023007c1b4806f09e200a41cc820f003a057c0088a8b1522358c6238b0309c209540708347108a0a82037c007003e083c0e98029073200741da806f02be00445458a891ad6241c03882a4814324640c881d301c2060a038c01f0052001c48c839903a601bc1078721003a0ed432587dd23c60d3449786a7041901be46c81e301421efc0834029803a007c1da807107e20f5403780290ef2001c1fb88b915162a244f68d6b165e044c15285bf0dc619246988ed107fa0c54712411380e20574014406f805201c40378029032e01c60218029805201c400f810d87e203562788da280e3001c0e98071003e0da4014820f003a0ed40f18235009e13845298a591ac6262c48382a5081216ac15182db021a0d1427d85090aaa4cd4111881503d20c0415f809080e3007c01484f100e206ea04ac1d30b9a1af401788d705ea0bfc0bc856d065501c600f802909e20da4107801d00e2079c092909c80e3001c0e9801f005213c42e688d703c6038417a809503ca1b1404885670fdd00a600e801f076a001c0f188d900a201c4014815f054a1924751890680e3014400f801d076a0da403883f107aa22e45448d6b01aa079c08989070549044e00e83b507e20f5410786510b32337412f89650dbe54c479f40d580a2001c016931501aa0a9437194b3010d0356003802d262a172c3288599054623f47d8884b09860bf2038c01f00e2079c003801d024a014410783b523de2a246b5890708920a92038c00711b200b418c82d080a3001c0288071039e173409381d301aa044c364868f1501047e09f803d892e00f206fc00703a6078c3e180e1068e07ec1d28863111102760cc8c32805f235c0f18e3102061a7a015c1d311b2176416583ad1ef21a64409832a80470ca416d401f803e007404e80230102037c06188b7005e2a2c6b18d0f1bf21f540ca802b0d5e163c355843f179203761db85a48057047c0118081003a007c06f80c3116e2a2c6b18df91a1e1f5401782130d66065400383f7013a03740158d4d010200bc21f88b71516343c3ea86b3032a358c6fc8a95126e2a245488d2314be007c0948be703362f42094c02f087e17744fd88390ef252d40a9801d16de2e145ea812d29da120c19788fd095e45a4094812f2512149c6d5411f9426007a06ec023003a007c06f80c3116e2a2c68787d5010200bc6b1827904261acc0ca809d1426275c06e843f004a020401788b71516343c3ea81951ac637e4359843f0d22264c2d28a931aba2a2441c8a5f003a120469f811f16d62f9c03585e4823f00740a98aad29c900ae5bc8bb700562eea06fc11f0046020404e801d01be353445c8a8b1a1e23942128c0d0d4e013c00f800703c612240c584fb048e09c41118762823f027406f806f003d037e0118081013a007c06f87c3003a001c0f1822b0cca275ca048ebd181a2a2c3538d0f035e021c4728863022209a439f8425023b05642bd81e9232621bc07b82db00ee180c2cb40df803e02740cb40dd813a0074a048a8910722a2c52f8d0f1ac6275c011808101be2eda011c01f0ef200743ee80dd018622dc544811d00460f2c4078bc0823b007c003873b10ba29ac08340dd800e007c04e801d00e2037402781018e76217453593150cca021c6d88c3281bb062400f4071800e073c038409d803e007400383f70942027406188b71516358c68780dd01021f540178df9032a040408e815b0d5e2f145e4802b16f5047600e809d01ba0404027801f018622dc5458d0f0faa1a9c2b7813e8203007400f80c3010200bc45b8a8b1a1e1f540ca8d631bf2001c0e984a107ee1f0c07087850392056c35988d704ce0b5c12b80c502ee05e41308b3f0e7a395c75f87a30a6a35dc17340dd803a007c04e80c3116e2a243bc80070fba1cec42e8a6b01ba041c01183cb17810376407801e813b010c00f402b9036099a014c73b115e172c0b2830a803f00a404e802b0102007c01987ff020100a604e802b1d1a020400f801d01ba052c6a68341023a22f43eb8c051b862a2c54886af0d6210fc0148c470b4a047c1db8bec829703740a5410d85460b6c05781d30a8e1834295852f01220cac00d814c81bb02740158e8d0102007c00e80dd122e233c086801d1ffd0436321801d060a102432486e31ccd03762e58643013a00ac7468081003e00747ff830517ce501c148409d82aa007c0158081013a043406e4155803e00ac040809d021a12840f98033803a05ec0198bc6821b001c46b801d17ae06fc3538fff0fad027600388d700563a34040801f003a078c2e6810d02aa353445e8a8b013a) (ReplayFast.packedGroup 6 0x3f2c98a8665010e1d0c165830d03a208fc0eb8c2b0a26217c29d80d280f3001c01688d903c6172c03c87431b2a0b2c186855303a208fc289858d22a501e632985cb00121eb400381e301da01e411f8077033e34cc71882290a1212740ea81ec80f3194c2e585130c1a379c0484011801208d49a24009803a00441da80bd0732192c0af88bd151235ac00480790f6e01f41f88cdd0dbe028c03080d68147002400880bd00f200741da83990c96057c45e8a891ad601f42cc88fd10960fc43db80bb1072001c0f188d71f760a9408489c1078a019c9448899052a03ba03ec01d076a037c0494079803a00441da80bd0732192c0af88bd152a24dc5498d5d151220e45488c47151632fc1b484590012001c0f180a307e216640e28e0519ba01e447e8d3f0f4e1ea4205884b0e6a20a4183807d0986079c12f934d28de2594ab18143111e0d6401080ff07420a944ef84d70bae5972051c01d00220ed405e83990c96057c45e8a891ad62a446238009000e046427080a3120e026415240bf9f9a212c3e681348127046c003401180220024037801d13ad01be003801d02323ffa008c09300de0354067801d11722a4c6ae800900220a3402b8a8b1a1e32fc3a380bf08de007e074801f179102fe05f8bb081d30edc1b7874f15b901be0498011000e002425080d5003a0a3445c8a891ad601bc04c80b081ab03540088009019e1804004800703c6235c7dd801d11722a4c6ae828d00ae1de454a8937151235ac41c8a8b1a1e32fc3db80e901e234a40858f4b022a18a4a768106822b0074004828d16ca553c66b80a71b46019c448811390960954906410b803a2d9c03c848119bd03c600e8b6f17aa5404084807911fa019c1898b0881d3007402b800703c62ec45dd8b63176653b4a438d810bca1d3c4c188e52aa610940748ee681cb007400381e30f6e02e480d80bb07ea08fc03b80f703c90356008813b0011033e0048011000e033c3db830710ba04d2067c0090022016400340b1803a2f044838b6481270044300800880b3078c04988d90e6635e43db882910ba086489a832510121e947dc8c07114d007e3558ca725ae04548aa40118022007c02c80b1003a3a4445c8a8b197e1a4c2ef8a891ad6343c06a80dd01ca007474888b9151632fc3498a891072033c5ea9501014e042447e86570f0e019a067c8b91a522a2c68786291522311c394919d07de121408340b1803e007402c8e91002222e45458d0f197e002400381e31162033c65380f115c9016600f8011117200240588058820f1e7c3d4874f181a30143598e9280f3007400381e3020d016630988b9152a24dc5498d5d1516343c004801d000e078c02c88d70ba605d436f80d50c5203743258057022634a403c94b7021501e65488c4715161ca442680788227007406e800703c62fb4a8081c50217337c083d0df02c603c621280e981a20c5a06ec01d273e2db206aca91188e2a2c5dc8acb17764fe43948e2d07de124c415405991722a2c6878cbf00121d1c35585b9194e4b5c73482eb017e18a402c864b22aa161c06e8cf480b300745b6805916dd02fe2ef801d034a01ba058c5df1516343c65f8747003a001c0f188d90006329c212831701a20314572841d0c96069423a80b0803f004400f80bd29ed01664268058817b33dc00440b9828a1f3c19385191a0602ce07b824880b32a4462381c519c6016200fc01111722a44623801d00120c1c02787351052001c1fa9051178e1f3408580c7059a08fc14e8076802322e42508009000e0464008801f003a2a4c6ae80290c96015c059806f1232074c5448d6b1516343c65f81e301722fb45e9849b290e53b46c095930bca1b7c4c185a52aa60b5c77383c501a21c640f281f50992340c50740b99522311c54580b91ef61ca4716919d07de29c205cca891ad620e45c28bd504be564c3c588f9028502ce00384a1002222e40048119003e00a4325806f08cd007e00880070942002400f806f0147028c078406f803a22e45498d5d00ae2a2c6878cbf000e0fdc35585b9194e07fc60691551d7200ce2c38240802300240038119002233dc019402b830e183a008c009000e04640158bc70022070c08b401180120044003402ba0a20022014ca91188e00745b682b716dd007e00e800720a22f5c008c099022d002e2dc864b1a0d002600f820f00520e6400e83b500220fc474d8a8b1ac600242058e5907aa192c22c806f03ce206c05985a501b600ac2dc800a816702cc00f80110012102c57c81ba8057007400f802b00520e641da801107e23a6c54a8937151632fc1ea864b14260a942cc92788167007c015801107e22cbc7a58a13054901be00f801107e200a41cc801d076a3a6c004840b1a52083c5458d631cb2155c54a8937152635741ea864b08b2001c1fb82790b3234fc47f87ed00de1e7c4d685a503c22cca037c45903be0704206819c8057007c00883f100120352005c6ad199900263ee801f00520e6400e83b500220fc474d8a890c96001c001800907960da440782a48013007c0148399003a0ed400883f11d362a2c65f820f0c96001c00185010b722a2459787dd152a24dc5498d5d1ad62a4462389ed1ac60f5422c872116ae0fbc757805b0f4e441453389ff141201bc152802b03ce002c00487db090213fc7838827266900262dc80090166))) (q (q (ReplayFast.packedGroup 6 0x7e00d80090f5a004405d8733000e0464976807703a60074027801f1b760a7448c81f500da00c40f18d6d0cee4cec53184b31b35009600d80090f5a004405d8733000e0464976807703a600740278dbb053a24640fa806d2112283c0b79071096605b4071401f8022024c00dc0070022074c00580090256129a005c027004a00243d6800b002202ec39992ed00ee001c11f801f0036007419983f5112a0a1414e402780121eb4005801101761ccc9768077030212840138031003e262400e801b1ffe0044005828d000e0fdc45d8a8b151232fc6878d6b019a02c435585f50066329a013c00b01260042012c00b003600440038059013d002e00d8009002200740058081003e030c0ee80251a9a301445d820b15162a240ca86ab142632fc68780cd00aa05fc21f8bd117ce34a409640258036002400f81dd003a0044061800b009e001c0f18fff04161aac08f401f8036002400e804f00221eb400381e3003e0fd433284891d7a144c11f823b03ca03dc301809102e60b6a00fc0430021002e00d8009003e077400e801101863ffc005401f8036004400e804f000e0404028401b800e006c08c80110526205400e828d2b622a2c5448839197e051441e824901a2078c39980090f5a319c1278221060e02e413c850b01d63224014821d005d006e00f802700360094040801d0022030c4eb95b10416301454586ab0b1e1ac421f8d0f159e071c5e440258036009c008801f101e004400e80c313ae002c046401b820a0204013801d0022007c061827913ae56c41058c0515122a4c3538425032a20e46ae8057003600a43598055087e018c2d280251482007441c848119ba23f469f806900d61bbc09e879e80d32dbc5b3805f9e962be202ac01d13ae082c35995b11526357402b8a8b14be0204602819500221de400383f7176e2d8c5d98bbb04ce04242db872305ba54dc9498e4304c500a600e89d700221de45b28bb117922f04aa78d291e96029cb268d3f01120d5c132401b802200243d68007115e174c6448533003605dc0f58178804f001c0388010803f00a400f8235002200243d6801d000e078c4eb80270416190c0ae8ebd00aa017c3699315026e07a4179809104d2464a02fc05500121eb40088ebd046a007400381e305fa06bc39f811104d2218c08e4055846a004400e8007047e076c0eb85131aea1b3c09b861101da06bc102826910ee5702014c01f0d4e08d400880090f5a0074003818b004e199404381af1d7a1cfc088826910c615ec8c9815910de15e40598076804f0624008401f846a065c008401b91ae078c71882291a821a7a008c0110012001c00d83690f66079c08c83070219006e014801b00221d1c004801d00aa353402f8a7b00de16e4355809f00d222ec6668e191516009c2208cbf1a1e007a034c00900be0074034864b046d027e00487ad003a001c39a82cd10524bb40638075847e01dc1fa829c80df00a402a801b003a004400388d7020a0ccc003823f0d7e007402780090f5a001c11f81db00de20f491e816f00f255dc38387de805f007400388d7037e2f5c00180090f5a078c06880c500ea00bc17785b520f20b4a03ac1b700dd015603a8011060e0514014801b003a001c0f1806f13ae07a40688055013e16e466681a50c96037204fc01100520c1c00d94f680ab004400381e3028a01bc0f48075060e006c00487ad0d4e1aaca968fcd1782196402a87390e1a0b14b5981a080ab00440a280090f5a01bc169850b0a2a001c0f181e9060e03aca4e8d031c9a01549c5889d06860aec435960280eb004400d800711ae0c1c0a2802900121eb400e81e300de07a416980d1018a38c41148075007e0f14435900a80eb13ec00388d70052006c00e81bf17ae56c45458cbf29ee3214695406f80121eb400381db03ae0152014c01d0036002400880070232027c04c8bd700be1aac2dc807500de12841fb88bb199a2a2c014802701b632fc687915511ce00ce01988e2813f001c0e980090f5a00740f1803d00fa340c0568079063a17640bc802e80fb07d40d540798e6e031a03ac0090022001c08c81d30f5a1cd40c882cd04e620a4976826d018e01dc14e808502da005404584b3018100ae2e6802a806b03dc1608d030535006e67b801180fa01e403a8009003600440f7801d000e22ec5458a891526343c6b58d5d00ae002c04087d525ae301435388d7037e068c2db94ed255a00d43d78be7176e10fc639403580fa006c03c807511762a24004801103de2a2c687800b0faa1a9c00e800701024b5c46b81bf034616dc6b592ad1526357402b80351771002e00e88bb1526357402b8a8b1a1e32fc00480070fba000c35580fd22aa329c96b800b0b0e1d4c1758cf480fb006c008800902921ebc034407980124d141a3800703a61eb448c8f61013e0bfa00dc009041e1ebc1b44011802201d4004801d000e01e4040801b0346199403e95b1180a2a2c54484251a1e35ac3ea940b0d4e1ebc5b68175120e1b7c2e685e7005d01f6004801d119e1ebc48b4075801200740c687af02f9006e0088009268a1eb400385cb0ca60a8c6f382db026e01d412e824901220afc00d889d112a508416292f9052e00542a786051cf1006e00382bf03b600740f1930f03a21514763830d0036225c17d4079802200249a2800703c6236401680791162) (ReplayFast.packedGroup 6 0x54200ec00716fe000c7ad401b800e00345de85b308f6009c5d28d31000e009c00d801d009e2e1c0068bbd0b6600445b4866100462e6c2e686bd0246199490d82a31f62484443f805c804f001c004801b170e00345de801d16e20f445bf81c50b6611ec216861317c20e6c4e18a551a1e273c4f28d251ea200e433f8cde803b001c00d85b3001a048400e40238012002c0038ba50b6e2dfc3d8872107d22ef40e285b300221f740118bf31d3e349442b86ed15422a8c54d805b17be4cdc504835d12a2231c2b084ff09d5008e003800900162dfc3d8872107d22e940e28c250d6a177474f86ed0dd61ea200ec009000e2ef45bf8b87038a11ec21688df17c2368c4e18a5510ae273c4f28d011ea1006e00385b3001a2ef45bf8b690e42006c5cd801d16e2008caa88ba48047001c006801d177a16cc0088b7f16d209e400d8b710046001c33081bf0fb20f145f9882f06863a0a011c0090016001c5cd8bbd0b6611ec21687210ea21aac2dc8ca706ba0d6c5f98e9f15422a9c42b88590dd23ba449b80ab0f4e1ea44638993008e13fc02085f50bf6080c09982e0803b001c004800b00362e6c0068bbd0b6611ec2168b7f16d21c8400e8ba50b6e03e43ac8bfb17be2a6c37686eb13a21e3431483ff267a011c18787a8803b001c004801b173600345de85b3002210b45bf8b690e42197407c87510cc2174c37887d9072e01342a784ed143237a434d401b800e00345de85b30036007463a8ba4803b001c0068bbd0b66004432885cb05463ec400387d905b60d0c442884b17e5006e003800d177a16cc008801b0cc2173435e801d010e22c4119401d8d7a06fa00dc0f5058e0844334824b27222284153860d256e0ba2008c0071e5500360038b6916fe003448c801100362e1c3d8801d1736008c5d286e3004e2ed4648802916e2352477b95928053074c02481f722d6133a013c00700122e943718b9b0d562da40128b7117ae173cac94025832223640e981e31232012494f916f074a00042d885a906623fc403980a48047003400e80110036001c004800b173616e45bf8b69170e1ec40e983f70e4203640798659009e008c5da80191922352467c8a5306ae358c52f8f171fc21fcc27d84ff0a8e008429789a705660052011c65901b2074c48c819105c6083400a871b000214bc0fa80770b22151a00ec00700122dfc5b4800d0022006c5c387b107ee1c840298b71003a2e942df88b104be008c5da80191922352467c8a5314b60d5c6b18a5f13963c5c3f9884f0286124c366402383c6246446c82591f964c543698085068a059a00ec0070012014c5bf8b69170e1ec40e981e312321c842248651015e172c5da801919220a8c6a48a531ac6297c8518fe10fe6088c27d82ab042e181c98a86cf2692032c19584b51c91006e00381d303c62464050825b10f20bfc64881f508ea0cac00d87990dee038448c949f2716418c6bd823c803703840e9828b004500460038009001600345bf8b690e4216cc0088b9b0d5616e400d8b870f6200745d286e301f21d6426f8bdf148a215c42c8a2f1e2e3ce477e91ce803b001c00d8b87001a00445cd85b90b662dfc5b487210916097c012907e8037001c006801d174a1b8c00d401d9232006c36f8f97293e418c2ca80448037001c7cc84de8023001c2d9800d16fe2da4390805316e200445d285bf00362e1c07c848b077e3b0200dc00d012e0046003805316e216cc5bf8b690e4203e42458011170e1ec46b889c7188e35247288bb510960a3a008c0e101510036003800900162dfc5b4872100222e6c00d88d700062ed400c8c91003a2e1c3d88d4914a6358c52f8e4321463f843f887f3044e13fc155800d05ce282423a92c91209007600188d703a6078c48c80e1068e096c43c82ff03f607d4032832b02061f64a4f8ddb065a1a6c35f82888037001c0088b9b12322dfc5b487210b6603e4245801b170e1ec412f801d174a16dc67c907f19220ebc1df8321064500760038b7f04be2da43d8848b003a2ed46488c4b004b0ebc1df803b16e100760038b690f62122c390821516e235c44e38c471ca2212c48c820d23ce0f1200dc0070b66122c07c801117362dfc5b4872104f2006c5da8019192200745d28bdf0b6e29843ac88c1120a1fc452282ad05620abc3758b131322280c101927f0ec1007637889191f2e418c35f80448037038448c83210ade442c7cb4011800e24645b48b7f00a6043c5b88ba50022235c0018095176a00646488b870f62097c6a48a5314b6297c4e5959502860aac23a82e68023001c35e891916fe16cc0088bb519fe3e3a008c10f11621af42e686610466021a005c00715cd00261fc8007803a002c00d83f1002200243d6800701ae337436f8060800f00740088027051a002c00d83b507e20f5400487ad000e078c46b8fbb054a166407281090afa009445d40278016006c0088009000e129c2cc80271a620a941d980c8804f002c00d80110012129c2cc83f1003a0ed43d6819714260e6406182a50afa3a6c0848025951220e46b588fd0226019a00fc84b262d006e00880090f5a001c0e9801b0e66046405d92ed00ee24640fa806d004a007c44a8a851ba60cac1fd8169083221c410c92fe803f009400487ad0022006c05d8733000e4bb403b805903ea24640e9801f0e3206a40cf808f0471)) (q (ReplayFast.packedGroup 6 0x14cc04d939880070024003801b174a0044371801317361aac0058003176a16dc0008747001a0b645b89593143632fc4f68da72a6e390c73f83bb016a1a12008c00102760032005c0010026003416c80c2800700040068059002d00060038001177a000c0088007000220145de800d19ba0bc447e4001800e002c004800300362e94371801500262e6c35585b916d2003400e8bf700022dc44d79593021238fc0e98a1b0c4a04ac65f89ed1c86013c57288ef0d0e04fc0c2897b0c5500060048007003a2fdc00687c10006006c5d286e3002a24640098b9b0d5601249598671000256040a08ded01f237940e983a4803b0024003800d0f82000c00d8ba50dc6005448c801317361aac2dc885d1f2e3d845c3833f003a2dc4ac9829f143616cc4f6809d0d0e09bc0ab933b0656022a00ec919001a21748eb882f0f823e5c15e8bf90485005600389190026000c0068643018601240fb925b0f8245bc00086df002a37b431691d703b2212c26781d309bd0056009800d0186012432181f724b656048b787c104a62464001885d004a2fe424f82b88007001c0108ba5002a2dc4084801d13ae2ef4009800d01862e6c2db8b690f82009c01485b300062ed400f802f0045007e0038805154229546c883ab0c4e007c7cd402980123e2ca704027800e002400687c1003a205419c821b006e069c7e180030dea0d0c0b540238012002c570862909361692010ca1300190056004800700262e6c0138ba50b6e00745de8b69001a1f043388083170e086c40288df00522ed45fb802d006200843538015114606c41124021800e00240058bf7176a2e6c2db8b690faa23f466e8aa110aa214c3768e4e802b001c00488df170e00343e0801317362e942db86a70d661ad4011829509f613fc1cf8531002a0c0c003800b001220145de8d3f1e9600bc3d385a5004249345704031800e00240058bf7176a20145cd8ba50b6e2ef45b4803109fe17b447e8cdd2412215442986ed196d00c6003800917ee2ed44028ba5177a2da401187d519ba2a8430c8a4914aa09fc3ad4023800e00240058ba517361acc35a80230ec208b42d2802f800e2ef402f8f9a8047001c0048805174a2ef452789371f3634fc7a5814710aa008c3d4402d800e00245fb85b301f2493476a4029800e00340418671177a000c07d85b31f6206f474f402780f6003200ec007003a2dc40098b9b00362e942db800d0f820d2c5fb8027170e013c15e83bf027e00f42d980f91d55009e006834b02563e5ca4f81cd167e37b42b7401d809245bc95995810205006e018800c802700343008007002600745de80110026006a00ec013029e003200dc15d0019004e021800c802349745d2400d800e003400e80110026006c5d286e319b20c1c05f401b800e004c7d3800d002220a4183873500261f349768079059a012c03a40138012001c00e801b174a1b8c0098b7f176a1ca400682df170e009c5cd86ab0b7200440f1874704be00a441e883f04862dc45eb95931436287c65f89ed2a6e390c62385f5077606d459a40298012001c00e8013001a1f3400d8ba50dc6246416f802717361aac3e58a0f22760cfc00a85b10b5e45bc1cf8b7117ae13ecac98c3122a9006e00e800d01320042009c011001a1cd441480132216031c04240139232267a008c0070012007400685b3004e2e6c3558013177a0044692830715422e1c52a8be08027001c01385b3003a004c5d286e3003603e437e401b800e003400e8027002620a439a8ba50dc62e6c2dc85b30f9a4bb403c82cd01f2091403b82a709160a7412183af16e22f5c4b44013800e0024005801d004e2e6c2dc85b316fe006c5da801919221ca407c875909be260454d86e914c2004c3b4402799ee003200ec007004e00a400e402b847e235c1148171018a094403b4029800e00ac013800d16fe00a45da81d303c61f3419b803d00fa3dec68180ad0dbe01e418e87de8057009c00687cd0a2e00d40154027800e16cc0168bbd23ee001c2d9802d177a009c008402d800e4014014c5650019009e0068027116206ca013c007004e00740038027177a16cc0088009000e009c5de85b308f610b4006873510520c1c3308b8701f22f8461788fc804f119c006401b83260036003801b174a00a4371800d0d11008e004800b0d661ad42ee401b800e0024005800d177a2dfc5b4872100462dc4014802d170e1ec461281c507a2006c5cd86ab07d2120401783608037001c0068bbd005a008c00d81e30ca2172c1518da3109632447f9802705ca02443a08a6a805b001c0148023003600345bf8033100a3d6c01680268067001c13c8b71177a2da43908b9b13ae201466e86e90dce230c004800b0d5600bc2dc87a701121ea44d98047116a4b5c0108aa1154e13fc7748b2d126e17ec0988b32805f4b9400440278ca2172c98a82a30c0e3ec403b858b1de20bf2011c0070012006c0068bbd16fe2da40118b870f6230940e28027173600a46d18857000e002400586ab0b721c841f481210c26337437487a70f52289c2ee864f0c522cb45504029800e006c006801d900a0072013c00703c62ef405b80f50b960c449c886cf03b609ec1248da31b26212c6488d450a96203401f82308047001c00d800d16fe20147ad807f03c6084432e87d9072e0134135854f050614ac7d88a1901ce) (q (ReplayFast.packedGroup 2 0x400687b701760f140098b9b00162e942db8003177a1ccc9768077000a00445b8828d0212005400c801f11ca1e3421285b311ae05c4015820704ae00fc1764015800600040068829060e03ea008c007000200343db80bb0e664bb403b8003177a19c40b08c87125a16ca005c00d00021edc399807b0cb2) (ReplayFast.packedGroup 0 0x1c00180010016003a000c009000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458691 : (runProg 6 (evenMask 217) (s2458691,get4 s2458691 0) p2458691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h58 h59 h61 h63 h64 h91 h100 h112 h120 h122 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458691 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2736,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3661,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1451 u61 61),Z2147⟩,⟨⟨(R u7 Z293 7),(R u120 (R Z2906 u104 104) 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z957,Z3839,Z957,Z957⟩,(R u63 (R u27 Z1541 27) 63),Z2287⟩,⟨⟨(R u27 Z477 27),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1105,Z3951,Z1105,Z1105⟩,Z1710,(R u112 Z2462 112)⟩,⟨⟨Z633,Z3467,Z633,Z633⟩,⟨Z1301,Z4041,Z1301,Z1301⟩,(R u6 Z1914 6),Z2606⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2770,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z840,Z3722,Z840,Z840⟩,Z1479,Z2188⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2941 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3876,Z999,Z999⟩,Z1587,Z2326⟩,⟨⟨Z527,Z3320,Z527,Z527⟩,⟨(R u71 Z1150 71),Z3973,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z670 70),Z3515,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1336 27),Z4079,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1976 7),Z2641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2793 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3757,Z880,Z880⟩,Z1497,Z2222⟩,⟨⟨Z391,Z3095,Z391,Z391⟩,⟨Z1037,Z3906,Z1037,Z1037⟩,Z1625,(R u112 Z2358 112)⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨Z1200,Z3995,Z1200,Z1200⟩,(R u100 Z1839 100),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z704 7),Z3572,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u27 Z1384 27),Z4113,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u57 Z2078 57),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2836 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u27 Z913 27),Z3805,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1519,(R u100 Z2258 100)⟩,⟨⟨Z442,Z3178,Z442,Z442⟩,⟨(R u6 Z1069 6),Z3928,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨(R Z602 u5 5),Z3412,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1251 121),Z4018,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1876 u5 5),(R Z2566 u58 58)⟩,⟨⟨Z751,Z3614,Z751,Z751⟩,⟨Z1416,Z4137,Z1416,Z1416⟩,Z2118,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2747,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),Z3670,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1456,Z2165⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 (R Z2910 u104 104) 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z973,Z3858,Z973,Z973⟩,(R u27 Z1546 27),(R Z2300 u61 61)⟩,⟨⟨(R u27 Z484 27),(R u112 Z3302 112),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1120 7),Z3957,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1721 100),(R u112 Z2468 112)⟩,⟨⟨(R u6 Z642 6),Z3477,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1309,Z4046,Z1309,Z1309⟩,(R u6 Z1925 6),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2780 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3729,Z854,Z854⟩,Z1483,(R Z2195 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R u121 Z2945 121) u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1003,Z3881,Z1003,Z1003⟩,Z1608,Z2334⟩,⟨⟨Z532,Z3325,Z532,Z532⟩,⟨(R u71 Z1156 71),Z3979,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1773 100),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z677 70),Z3522,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4084,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z1999 71),Z2645⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2804,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z889,Z3778,Z889,Z889⟩,Z1505,Z2233⟩,⟨⟨(R u65 Z405 65),(R Z3101 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z3912,Z1045,Z1045⟩,Z1630,Z2362⟩,⟨⟨Z570,Z3378,Z570,Z570⟩,⟨Z1210,Z4001,Z1210,Z1210⟩,(R (R u100 Z1848 100) u104 104),Z2542⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1388,Z4118,Z1388,Z1388⟩,Z2086,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2845,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z928,Z3811,Z928,Z928⟩,Z1525,(R u112 Z2262 112)⟩,⟨⟨Z451,(R (R Z3183 u58 58) u61 61),Z451,Z451⟩,⟨(R u6 Z1076 6),Z3934,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1659 1),(R u63 Z2398 63)⟩,⟨⟨Z609,Z3424,Z609,Z609⟩,⟨(R Z1263 u91 91),Z4023,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1884,Z2577⟩,⟨⟨(R u112 Z769 112),Z3619,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1420,Z4150,Z1420,Z1420⟩,Z2124,Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2751,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3710,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1462,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2928 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z3862,Z978,Z978⟩,(R u63 (R u27 Z1552 27) 63),Z2306⟩,⟨⟨Z501,(R u112 Z3306 112),Z501,Z501⟩,⟨(R u7 Z1127 7),Z3961,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,(R u112 Z2477 112)⟩,⟨⟨(R u6 Z650 6),Z3489,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1319 u122 122),Z4053,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1949 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z863,Z3739,Z863,Z863⟩,Z1487,Z2213⟩,⟨⟨(R u1 Z373 1),(R (R Z3050 u91 91) u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z3898,Z1022,Z1022⟩,(R Z1613 u64 64),Z2339⟩,⟨⟨Z540,Z3333,Z540,Z540⟩,⟨Z1174,Z3983,Z1174,Z1174⟩,(R u100 Z1778 100),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z688 7),Z3547,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1376 27),Z4091,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z2004 71),Z2651⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2819,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z896,Z3784,Z896,Z896⟩,Z1510,(R u112 Z2250 112)⟩,⟨⟨Z421,(R u121 Z3136 121),Z421,Z421⟩,⟨(R Z1054 u69 69),Z3918,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1637,(R u112 Z2367 112)⟩,⟨⟨Z577,Z3385,Z577,Z577⟩,⟨(R u57 Z1225 57),Z4005,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2551⟩,⟨⟨(R u71 Z726 71),Z3593,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,Z4125,Z1392,Z1392⟩,(R u121 Z2100 121),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2889 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z947,Z3820,Z947,Z947⟩,Z1532,(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨Z459,(R Z3206 u122 122),Z459,Z459⟩,⟨(R u70 Z1091 70),Z3941,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),(R u112 Z2409 112)⟩,⟨⟨Z616,Z3433,Z616,Z616⟩,⟨Z1277,Z4029,Z1277,Z1277⟩,Z1892,(R Z2589 u122 122)⟩,⟨⟨Z777,Z3632,Z777,Z777⟩,⟨(R Z1424 u91 91),Z4156,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2132,(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z830 65),Z3716,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1475,Z2177⟩,⟨⟨(R u71 Z312 71),(R u121 Z2937 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z988,Z3868,Z988,Z988⟩,(R (R Z1582 u91 91) u127 127),Z2320⟩,⟨⟨(R Z521 u91 91),(R u120 (R u112 Z3310 112) 120),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1142 71),Z3967,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,(R u112 (R Z2485 u104 104) 112)⟩,⟨⟨(R u70 Z661 70),Z3505,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1327 27),Z4058,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z1958,Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2788,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3750,Z873,Z873⟩,Z1492,Z2218⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1031,Z3902,Z1031,Z1031⟩,Z1621,(R Z2353 u48 48)⟩,⟨⟨Z550,Z3341,Z550,Z550⟩,⟨(R u120 Z1193 120),Z3989,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1789,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z697 7),Z3566,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1380 27),Z4096,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u57 Z2070 57),Z2675⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u63 Z2824 63),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z902,Z3791,Z902,Z902⟩,Z1514,(R u112 (R u100 Z2254 100) 112)⟩,⟨⟨Z433,(R u121 Z3149 121),Z433,Z433⟩,⟨(R u6 Z1060 6),Z3922,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨Z590,Z3401,Z590,Z590⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4011,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1866,Z2560⟩,⟨⟨(R u71 Z732 71),Z3599,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1412,Z4130,Z1412,Z1412⟩,(R u121 Z2107 121),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2896 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z951,Z3830,Z951,Z951⟩,Z1537,Z2278⟩,⟨⟨Z468,(R u63 Z3231 63),Z468,Z468⟩,⟨(R u70 Z1099 70),Z3945,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1687,(R u112 Z2415 112)⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨(R Z1292 u58 58),Z4035,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1903 u69 69),Z2594⟩,⟨⟨Z786,Z3642,Z786,Z786⟩,Z1430,(R Z2141 u58 58),(R Z2726 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3663,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1452 u61 61),Z2152⟩,⟨⟨(R u7 Z295 7),(R u120 Z2907 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z958,Z3840,Z958,Z958⟩,(R u63 Z1543 63),Z2289⟩,⟨⟨Z478,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z478,Z478⟩,⟨Z1110,Z3952,Z1110,Z1110⟩,(R Z1715 u36 36),(R u112 Z2464 112)⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1303,Z4042,Z1303,Z1303⟩,(R u6 Z1915 6),Z2607⟩⟩,⟨⟨⟨Z35,Z2771,Z35,Z35⟩,⟨Z845,Z3724,Z845,Z845⟩,Z1480,(R Z2191 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3877,Z1000,Z1000⟩,Z1589,Z2327⟩,⟨⟨Z528,Z3321,Z528,Z528⟩,⟨(R u71 Z1152 71),Z3974,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z673 70),Z3517,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1339 27),Z4080,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1977 7),Z2642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2794 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3763,Z882,Z882⟩,Z1499,Z2223⟩,⟨⟨(R u65 Z396 65),Z3097,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z3907,Z1039,Z1039⟩,Z1626,(R u112 Z2359 112)⟩,⟨⟨Z564,Z3373,Z564,Z564⟩,⟨(R u120 Z1202 120),Z3996,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u100 Z1841 100),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z706 7),Z3574,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u27 Z1385 27),Z4114,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u57 Z2080 57),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2838 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z916 27),Z3806,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1520,Z2259⟩,⟨⟨Z443,(R (R (R Z3179 u58 58) u61 61) u64 64),Z443,Z443⟩,⟨(R u6 Z1071 6),Z3929,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1655 1),(R u63 Z2394 63)⟩,⟨⟨(R Z604 u5 5),Z3413,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u121 Z1252 121),Z4019,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1880,(R Z2567 u58 58)⟩,⟨⟨(R Z761 u48 48),Z3615,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1417,Z4138,Z1417,Z1417⟩,Z2119,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2748,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z809 1),Z3703,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1457,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z301 71),(R u120 (R Z2911 u104 104) 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z975,Z3859,Z975,Z975⟩,(R u63 (R u27 Z1547 27) 63),(R Z2301 u61 61)⟩,⟨⟨(R u27 Z490 27),Z3303,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1122 7),Z3958,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1722 100),(R u112 Z2471 112)⟩,⟨⟨(R u6 Z644 6),Z3479,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z4049,Z1312,Z1312⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2781 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3733,Z856,Z856⟩,Z1484,(R Z2196 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3027 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z3895,Z1004,Z1004⟩,(R Z1609 u64 64),Z2335⟩,⟨⟨Z534,Z3327,Z534,Z534⟩,⟨Z1158,Z3980,Z1158,Z1158⟩,(R u100 Z1774 100),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z679 70),Z3524,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4085,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z2000 71),Z2646⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2806,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z892,Z3780,Z892,Z892⟩,Z1506,Z2239⟩,⟨⟨(R u65 Z408 65),(R Z3102 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z3913,Z1048,Z1048⟩,Z1634,Z2363⟩,⟨⟨Z574,Z3380,Z574,Z574⟩,⟨Z1216,Z4002,Z1216,Z1216⟩,(R u100 Z1849 100),Z2545⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z4120,Z1389,Z1389⟩,(R u121 Z2093 121),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2858 u127 127),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3816,Z931,Z931⟩,Z1526,(R u100 Z2263 100)⟩,⟨⟨Z453,Z3199,Z453,Z453⟩,⟨(R u6 Z1077 6),Z3935,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1661,(R u63 Z2399 63)⟩,⟨⟨Z610,Z3425,Z610,Z610⟩,⟨Z1269,Z4025,Z1269,Z1269⟩,Z1886,Z2583⟩,⟨⟨Z771,Z3620,Z771,Z771⟩,⟨Z1421,Z4151,Z1421,Z1421⟩,Z2126,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3712,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1465,Z2170⟩,⟨⟨(R u71 Z309 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z980,Z3863,Z980,Z980⟩,(R u63 (R u27 Z1553 27) 63),Z2311⟩,⟨⟨Z504,(R u120 (R u112 Z3307 112) 120),Z504,Z504⟩,⟨(R u7 Z1129 7),Z3962,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1730 100),(R u112 (R Z2482 u104 104) 112)⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1320 u122 122),Z4054,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1950 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2785,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z866,Z3743,Z866,Z866⟩,Z1488,Z2214⟩,⟨⟨(R u1 Z376 1),Z3052,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z3899,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,Z2346⟩,⟨⟨Z543,Z3335,Z543,Z543⟩,⟨(R Z1186 u56 56),Z3984,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u100 Z1780 100),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z691 7),Z3550,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1377 27),Z4092,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2005 u104 104),Z2656⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u63 Z2820 63),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z897,Z3786,Z897,Z897⟩,Z1511,(R u100 Z2251 100)⟩,⟨⟨Z424,(R u121 Z3137 121),Z424,Z424⟩,⟨(R Z1055 u69 69),Z3919,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1638,(R u112 Z2368 112)⟩,⟨⟨Z578,Z3386,Z578,Z578⟩,⟨(R u57 Z1226 57),Z4006,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1857,Z2553⟩,⟨⟨(R u71 Z727 71),Z3595,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1393,Z4126,Z1393,Z1393⟩,(R u121 Z2102 121),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2890 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z948 u91 91),Z3823,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1533,(R u112 Z2268 112)⟩,⟨⟨Z460,(R Z3207 u122 122),Z460,Z460⟩,⟨(R u70 Z1093 70),Z3942,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R u112 Z2410 112)⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨Z1281,Z4030,Z1281,Z1281⟩,Z1895,(R Z2591 u122 122)⟩,⟨⟨(R u112 Z778 112),Z3633,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨(R Z1425 u91 91),Z4159,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2135,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z832 65),Z3718,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1476,Z2181⟩,⟨⟨(R u71 Z313 71),(R u121 Z2938 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z989,Z3873,Z989,Z989⟩,(R (R Z1583 u91 91) u127 127),Z2323⟩,⟨⟨(R Z524 u91 91),Z3317,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1144 71),Z3968,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1744,(R u112 (R Z2486 u104 104) 112)⟩,⟨⟨(R u70 Z664 70),Z3509,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1328 27),Z4060,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1971 7),Z2632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2790 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3752,Z875,Z875⟩,Z1493,Z2219⟩,⟨⟨(R u1 Z383 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,Z3903,Z1032,Z1032⟩,Z1622,(R Z2355 u48 48)⟩,⟨⟨Z551,Z3351,Z551,Z551⟩,⟨Z1194,Z3990,Z1194,Z1194⟩,Z1798,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z700 7),Z3568,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1381 27),Z4097,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u57 Z2072 57),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2829 u56 56),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u27 Z903 27),Z3792,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1516,(R u112 Z2255 112)⟩,⟨⟨Z434,(R u121 Z3150 121),Z434,Z434⟩,⟨(R u6 Z1063 6),Z3925,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨Z596,Z3403,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4012,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,(R Z2562 u58 58)⟩,⟨⟨Z735,Z3602,Z735,Z735⟩,⟨Z1413,Z4133,Z1413,Z1413⟩,(R u121 Z2109 121),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2898 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z952,Z3833,Z952,Z952⟩,(R u63 Z1538 63),Z2280⟩,⟨⟨Z469,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z469,Z469⟩,⟨(R u70 Z1100 70),Z3946,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,Z2419⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4037,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1904 u69 69),Z2595⟩,⟨⟨Z792,Z3644,Z792,Z792⟩,Z1439,(R Z2142 u58 58),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2742,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3665,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1453 u61 61),Z2161⟩,⟨⟨(R u7 Z296 7),(R u120 (R Z2908 u104 104) 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z963,Z3841,Z963,Z963⟩,(R u63 Z1544 63),(R Z2297 u61 61)⟩,⟨⟨(R u27 Z480 27),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1116 7),Z3953,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1716 u36 36),(R u112 Z2465 112)⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1306,Z4043,Z1306,Z1306⟩,(R u6 Z1923 6),Z2610⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2776 u56 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3725,Z847,Z847⟩,Z1481,(R Z2193 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3878,Z1001,Z1001⟩,Z1590,Z2328⟩,⟨⟨Z529,Z3323,Z529,Z529⟩,⟨(R u71 Z1153 71),Z3975,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1768 u36 36),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z674 70),Z3519,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4081,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1978 7),Z2643⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2796,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z3775,Z884,Z884⟩,Z1500,Z2226⟩,⟨⟨(R u65 Z399 65),(R Z3099 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z3908,Z1041,Z1041⟩,Z1627,Z2360⟩,⟨⟨Z567,Z3375,Z567,Z567⟩,⟨(R u120 Z1204 120),Z3997,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R (R u100 Z1846 100) u104 104),Z2537⟩,⟨⟨Z709,Z3575,Z709,Z709⟩,⟨Z1386,Z4116,Z1386,Z1386⟩,(R u57 Z2081 57),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2839 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z921,Z3809,Z921,Z921⟩,Z1522,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨Z448,(R (R (R Z3180 u58 58) u61 61) u64 64),Z448,Z448⟩,⟨(R u6 Z1073 6),Z3930,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1656 1),Z2395⟩,⟨⟨(R Z605 u5 5),Z3415,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u121 Z1260 121),Z4021,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,Z2570⟩,⟨⟨(R Z763 u48 48),Z3616,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1418,Z4147,Z1418,Z1418⟩,Z2121,Z2706⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2749,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3707,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1459,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z302 71),(R u57 Z2926 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z976,Z3860,Z976,Z976⟩,(R u63 Z1549 63),(R Z2302 u61 61)⟩,⟨⟨(R u27 Z493 27),(R u120 (R u112 Z3304 112) 120),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1124 7),Z3959,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,(R u112 Z2473 112)⟩,⟨⟨(R u6 Z647 6),Z3486,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1317 u122 122),Z4050,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1940 70),Z2617⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2782 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z858,Z3735,Z858,Z858⟩,Z1485,Z2200⟩,⟨⟨Z368,(R u121 Z3028 121),Z368,Z368⟩,⟨Z1013,Z3896,Z1013,Z1013⟩,(R Z1610 u64 64),Z2336⟩,⟨⟨Z537,Z3328,Z537,Z537⟩,⟨Z1163,Z3981,Z1163,Z1163⟩,(R u100 Z1775 100),(R u57 Z2503 57)⟩,⟨⟨Z682,Z3545,Z682,Z682⟩,⟨(R (R u27 Z1348 27) u59 59),Z4087,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z2002 71),Z2647⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u63 Z2817 63),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z894,Z3782,Z894,Z894⟩,Z1508,(R (R Z2245 u36 36) u48 48)⟩,⟨⟨(R u65 Z411 65),Z3103,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1051 u69 69),Z3914,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,Z2365⟩,⟨⟨Z575,Z3382,Z575,Z575⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4003,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R (R u100 Z1850 100) u104 104),Z2547⟩,⟨⟨(R u71 Z721 71),Z3589,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1390,Z4121,Z1390,Z1390⟩,(R u121 Z2096 121),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2886 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z937,Z3817,Z937,Z937⟩,Z1528,(R u100 Z2264 100)⟩,⟨⟨Z454,Z3204,Z454,Z454⟩,⟨(R u70 Z1086 70),Z3936,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R u63 Z2401 63)⟩,⟨⟨Z612,Z3427,Z612,Z612⟩,⟨Z1274,Z4026,Z1274,Z1274⟩,Z1889,Z2586⟩,⟨⟨(R u112 Z772 112),Z3627,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R Z1422 u91 91),Z4153,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2128,Z2716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z826 65),Z3713,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1466,Z2171⟩,⟨⟨(R u71 Z310 71),(R u121 Z2935 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z982,Z3864,Z982,Z982⟩,Z1562,Z2315⟩,⟨⟨Z507,(R u120 Z3308 120),Z507,Z507⟩,⟨(R u7 Z1130 7),Z3965,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1731 100),(R u112 (R Z2483 u104 104) 112)⟩,⟨⟨(R u6 Z653 6),Z3498,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),Z4056,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2623⟩⟩,⟨⟨⟨Z88,Z2786,Z88,Z88⟩,⟨Z868,Z3746,Z868,Z868⟩,Z1490,Z2216⟩,⟨⟨(R u1 Z377 1),Z3072,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z3900,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1619,Z2348⟩,⟨⟨Z548,Z3337,Z548,Z548⟩,⟨(R Z1187 u56 56),Z3987,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1784,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z694 7),Z3563,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1378 27),Z4093,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2064,Z2662⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u63 Z2821 63),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z898,Z3787,Z898,Z898⟩,Z1512,Z2252⟩,⟨⟨Z425,(R u121 Z3138 121),Z425,Z425⟩,⟨(R Z1056 u69 69),Z3920,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1639,(R u112 Z2369 112)⟩,⟨⟨Z579,Z3388,Z579,Z579⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4009,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1860,Z2554⟩,⟨⟨(R u71 Z729 71),Z3596,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1394,Z4127,Z1394,Z1394⟩,(R u121 Z2104 121),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2892 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z949 u91 91),Z3824,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1534,(R u100 Z2269 100)⟩,⟨⟨Z463,(R Z3209 u122 122),Z463,Z463⟩,⟨(R u70 Z1095 70),Z3943,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),(R u112 Z2412 112)⟩,⟨⟨Z619,Z3439,Z619,Z619⟩,⟨Z1286,Z4032,Z1286,Z1286⟩,(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u112 Z781 112),Z3635,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨(R Z1426 u91 91),Z4160,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R Z2138 u58 58),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z834 65),Z3719,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1477,Z2183⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2939 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z994,Z3874,Z994,Z994⟩,(R (R Z1585 u91 91) u127 127),Z2324⟩,⟨⟨(R Z525 u91 91),Z3318,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1146 71),Z3969,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,(R u112 (R Z2487 u104 104) 112)⟩,⟨⟨(R u70 Z667 70),Z3510,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1333 27),Z4061,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u7 Z1973 7),Z2637⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2791 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3754,Z876,Z876⟩,Z1494,Z2220⟩,⟨⟨(R u1 Z385 1),(R (R Z3076 u58 58) u59 59),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1034,Z3904,Z1034,Z1034⟩,Z1623,(R u112 Z2356 112)⟩,⟨⟨Z552,Z3352,Z552,Z552⟩,⟨(R u120 Z1196 120),Z3993,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u100 Z1828 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z701 7),Z3569,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1382 27),Z4099,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u57 Z2074 57),Z2677⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2833 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z905,Z3801,Z905,Z905⟩,Z1517,(R u112 Z2256 112)⟩,⟨⟨Z437,(R Z3155 u127 127),Z437,Z437⟩,⟨(R u6 Z1065 6),Z3926,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1649 1),Z2380⟩,⟨⟨Z599,Z3408,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4015,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),(R Z2563 u58 58)⟩,⟨⟨Z739,Z3603,Z739,Z739⟩,⟨Z1414,Z4134,Z1414,Z1414⟩,Z2112,Z2700⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2900 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z954,Z3835,Z954,Z954⟩,(R u27 Z1539 27),Z2281⟩,⟨⟨Z472,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z472,Z472⟩,⟨(R u70 Z1102 70),Z3947,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,Z2421⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),Z4038,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,Z2598⟩,⟨⟨(R u1 Z795 1),Z3645,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1440,(R Z2143 u58 58),Z2732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2745,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3668,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1454 u61 61),(R Z2164 u122 122)⟩,⟨⟨(R u7 Z297 7),(R u120 (R Z2909 u104 104) 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z972,Z3854,Z972,Z972⟩,(R u27 Z1545 27),(R Z2299 u61 61)⟩,⟨⟨Z481,(R u120 Z3301 120),Z481,Z481⟩,⟨(R u7 Z1118 7),Z3954,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1720 100),(R u112 Z2467 112)⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1307,Z4045,Z1307,Z1307⟩,(R u6 Z1924 6),Z2613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2777 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3727,Z849,Z849⟩,Z1482,(R Z2194 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1002,Z3879,Z1002,Z1002⟩,Z1601,Z2329⟩,⟨⟨Z531,Z3324,Z531,Z531⟩,⟨(R u71 Z1155 71),Z3976,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1769 u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3521,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4083,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z1997 71),Z2644⟩⟩,⟨⟨⟨Z141,Z2797,Z141,Z141⟩,⟨Z886,Z3776,Z886,Z886⟩,Z1502,Z2227⟩,⟨⟨(R u65 Z403 65),(R Z3100 u122 122),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1043,Z3911,Z1043,Z1043⟩,Z1628,Z2361⟩,⟨⟨Z569,Z3376,Z569,Z569⟩,⟨(R u120 Z1207 120),Z3998,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R (R u100 Z1847 100) u104 104),Z2541⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1387,Z4117,Z1387,Z1387⟩,(R u57 Z2083 57),Z2682⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2844,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z925,Z3810,Z925,Z925⟩,Z1523,(R u112 Z2261 112)⟩,⟨⟨Z450,(R (R (R Z3181 u58 58) u61 61) u64 64),Z450,Z450⟩,⟨(R u6 Z1074 6),Z3933,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1658 1),(R u63 Z2396 63)⟩,⟨⟨Z607,Z3417,Z607,Z607⟩,⟨(R u121 Z1261 121),Z4022,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,Z2571⟩,⟨⟨Z768,Z3617,Z768,Z768⟩,⟨Z1419,Z4148,Z1419,Z1419⟩,Z2122,Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z3708,Z814,Z814⟩,Z1460,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z303 71),(R u57 Z2927 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z977,Z3861,Z977,Z977⟩,(R u63 Z1550 63),Z2304⟩,⟨⟨Z496,(R u120 Z3305 120),Z496,Z496⟩,⟨(R u7 Z1126 7),Z3960,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,(R u112 Z2474 112)⟩,⟨⟨(R u6 Z648 6),Z3488,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1318 u122 122),Z4052,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1941 70),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2783 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z860,Z3737,Z860,Z860⟩,Z1486,Z2211⟩,⟨⟨(R u1 Z370 1),(R u121 Z3039 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z3897,Z1019,Z1019⟩,(R Z1612 u64 64),Z2337⟩,⟨⟨Z538,Z3331,Z538,Z538⟩,⟨Z1168,Z3982,Z1168,Z1168⟩,(R u100 Z1777 100),(R u57 Z2505 57)⟩,⟨⟨Z686,Z3546,Z686,Z686⟩,⟨Z1375,Z4088,Z1375,Z1375⟩,(R u71 Z2003 71),Z2649⟩⟩,⟨⟨⟨Z188,Z2818,Z188,Z188⟩,⟨Z895,Z3783,Z895,Z895⟩,Z1509,(R (R Z2248 u36 36) u48 48)⟩,⟨⟨Z417,(R Z3104 u122 122),Z417,Z417⟩,⟨(R Z1053 u69 69),Z3917,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1636,(R u112 Z2366 112)⟩,⟨⟨Z576,Z3384,Z576,Z576⟩,⟨(R u57 Z1223 57),Z4004,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u100 Z1851 100) u104 104),Z2548⟩,⟨⟨(R u71 Z723 71),Z3591,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1391,Z4123,Z1391,Z1391⟩,(R u121 Z2098 121),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2887 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z945 u91 91),Z3818,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1531,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨Z457,(R Z3205 u122 122),Z457,Z457⟩,⟨(R u70 Z1089 70),Z3940,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R Z2404 u48 48)⟩,⟨⟨Z613,Z3432,Z613,Z613⟩,⟨Z1275,Z4027,Z1275,Z1275⟩,Z1890,(R Z2588 u122 122)⟩,⟨⟨(R u112 Z775 112),Z3629,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨(R Z1423 u91 91),Z4155,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2130,Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z828 65),Z3715,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1468,Z2175⟩,⟨⟨(R u71 Z311 71),(R u121 Z2936 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z985,Z3866,Z985,Z985⟩,Z1563,Z2317⟩,⟨⟨Z513,(R u112 Z3309 112),Z513,Z513⟩,⟨(R u71 Z1139 71),Z3966,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1733 100),(R u112 Z2484 112)⟩,⟨⟨Z656,Z3501,Z656,Z656⟩,⟨(R u27 Z1323 27),Z4057,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R Z1952 u104 104),Z2625⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3749,Z872,Z872⟩,Z1491,Z2217⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1028 u5 5),Z3901,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1620,(R Z2351 u48 48)⟩,⟨⟨Z549,Z3339,Z549,Z549⟩,⟨Z1191,Z3988,Z1191,Z1191⟩,Z1786,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z695 7),Z3564,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1379 27),Z4095,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u57 Z2067 57),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u63 Z2823 63),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z900 27),Z3789,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1513,Z2253⟩,⟨⟨Z431,(R u121 Z3148 121),Z431,Z431⟩,⟨Z1057,Z3921,Z1057,Z1057⟩,Z1640,(R u112 Z2371 112)⟩,⟨⟨Z580,Z3390,Z580,Z580⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4010,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1863,Z2557⟩,⟨⟨(R u71 Z730 71),Z3598,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1395,Z4129,Z1395,Z1395⟩,(R u121 Z2106 121),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2894 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z950 u91 91),Z3825,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u27 Z1535 27),Z2276⟩,⟨⟨Z466,(R Z3210 u122 122),Z466,Z466⟩,⟨(R u70 Z1097 70),Z3944,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1684 65),(R u112 Z2413 112)⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨(R Z1291 u58 58),Z4034,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u112 Z784 112),Z3641,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1428,Z4165,Z1428,Z1428⟩,(R Z2140 u58 58),(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z837 65),Z3721,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1478,Z2185⟩,⟨⟨Z315,(R u121 Z2940 121),Z315,Z315⟩,⟨Z998,Z3875,Z998,Z998⟩,(R (R Z1586 u91 91) u127 127),Z2325⟩,⟨⟨(R Z526 u91 91),Z3319,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1148 71),Z3970,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1758,Z2488⟩,⟨⟨(R u70 Z668 70),Z3512,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1334 27),Z4077,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u7 Z1974 7),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2792 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3756,Z878,Z878⟩,Z1496,Z2221⟩,⟨⟨(R u1 Z386 1),(R (R Z3078 u58 58) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z3905,Z1035,Z1035⟩,Z1624,(R u112 Z2357 112)⟩,⟨⟨Z553,Z3353,Z553,Z553⟩,⟨(R u120 Z1198 120),Z3994,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u100 Z1829 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z703 7),Z3570,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1383 27),Z4100,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u57 Z2076 57),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2835 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z907 27),Z3803,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1518,(R u100 Z2257 100)⟩,⟨⟨Z440,Z3158,Z440,Z440⟩,⟨(R u6 Z1067 6),Z3927,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨(R Z601 u5 5),Z3410,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1249 121),Z4016,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1875 u5 5),(R Z2565 u58 58)⟩,⟨⟨Z745,Z3613,Z745,Z745⟩,⟨Z1415,Z4135,Z1415,Z1415⟩,Z2117,Z2701⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u120 Z2903 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z955,Z3837,Z955,Z955⟩,(R u27 Z1540 27),Z2283⟩,⟨⟨Z474,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z474,Z474⟩,⟨(R u70 Z1103 70),Z3948,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,(R Z2434 u127 127)⟩,⟨⟨(R Z632 u69 69),Z3458,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1295 u58 58),Z4039,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),Z2601⟩,⟨⟨(R u1 Z798 1),Z3651,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1450 u61 61),Z2145,Z2733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458691 ok2458691)
