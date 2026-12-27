import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203907735783) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 3359067) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472885) (lf 14698569923)) (node (node (lf 10182836931263069331474) (lf 8523849851) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12685025453) (lf 3383707) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 1117012018828214424)) (node (node (lf 10404368998033204142098) (lf 3293443) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466515) (lf 1572928) (lf 1466515) (lf 1466515)) (lf 127008023109831) (lf 140202699612367)) (node (node (lf 35736342732825) (lf 3391789) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703129) (lf 13758980293) (lf 136904835899561))) (node (node (node (lf 13423149193) (lf 1657386792662171728) (lf 13423149193) (lf 13423149193)) (node (lf 97318121824421) (lf 3391845) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956063) (lf 121510330785941)) (node (node (lf 954862087519248530) (lf 141304224653501) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449600047) (lf 126454038577176) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 121510733439131)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 99517816152213) (lf 139651399532616) (lf 99517816152213) (lf 99517816152213)) (lf 119310502125765) (lf 59930162520133)) (node (node (lf 2886000675) (lf 3391803) (lf 2886000675) (lf 2886000675)) (lf 94905178124558541550600218) (lf 7449731147) (lf 15973843146))) (node (node (node (lf 13825851550) (lf 141303419314353) (lf 13825851550) (lf 13825851550)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17114325179) (lf 1540278906820018198)) (node (node (lf 14429708439) (lf 1720444884026638398) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 136350717116456) (lf 62126769446959) (lf 62126769446959)) (lf 125907840311491) (lf 68725718605901)) (node (node (lf 12684894365) (lf 3227927) (lf 12684894365) (lf 12684894365)) (node (lf 12819259543) (lf 138552827412566) (lf 12819259543) (lf 12819259543)) (lf 7969930299079227113608) (lf 129757741613220)) (node (node (lf 55528894275619) (lf 3195205) (lf 55528894275619) (lf 55528894275619)) (lf 846779546229620890) (lf 1712209) (lf 16175177957))) (node (node (node (lf 10403111059) (lf 2039929) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 3408249) (lf 1417261) (lf 1417261)) (lf 141300197744825) (lf 999917878962077846)) (node (node (lf 119307280490633) (lf 141304358904001) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 105565599039546) (lf 132504104607913) (lf 132504104607913)) (lf 56630151028807) (lf 1135028616763703452)) (node (node (lf 6375858207) (lf 3359011) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 131956697071716) (lf 66524816023593) (lf 66524816023593)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 125906229502117) (lf 3211601) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 6107603027) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 3178845) (lf 15503515811) (lf 15503515811)) (lf 139100905971869) (lf 51132995625029)) (node (node (lf 99516071190675) (lf 8523833403) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 3506559) (lf 15906349229) (lf 15906349229)) (lf 6644342851) (lf 51133398212635)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579237) (lf 136352327729216) (lf 31339638579237) (lf 31339638579237)) (lf 1035945575865450695) (lf 1144036915530088654)) (node (node (lf 106113677910173) (lf 3309873) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280857) (lf 14832771277) (lf 132506789159081))) (node (node (node (lf 147339658756124) (lf 1657386792527724592) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222823) (lf 3359079) (lf 101716705222823) (lf 101716705222823)) (lf 11732696719070832476190) (lf 119311307415701)) (node (node (lf 47830836371475) (lf 140754468831420) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 139648178307096) (lf 12819243183) (lf 12819243183)) (lf 55530505150531) (lf 122610245001371)) (node (node (lf 6241361947) (lf 3244303) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 125358553464916) (lf 103915996881045) (lf 103915996881045)) (lf 128107668906183) (lf 1603340847750594628)) (node (node (lf 6644129827) (lf 3309885) (lf 6644129827) (lf 6644129827)) (lf 105016045559979) (lf 100949364644900102929465414) (lf 15973564586))) (node (node (node (lf 3422724115) (lf 9445818464107209818288) (lf 3422724115) (lf 3422724115)) (node (lf 32438747504683) (lf 3408241) (lf 32438747504683) (lf 32438747504683)) (lf 17114325151) (lf 119311441748167)) (node (node (lf 31337759301653) (lf 141304358756543) (lf 31337759301653) (lf 31337759301653)) (node (lf 62126769446953) (lf 105565196386356) (lf 62126769446953) (lf 62126769446953)) (lf 125908377215173) (lf 12839352759550854397980)) (node (node (lf 14832607389) (lf 3424537) (lf 14832607389) (lf 14832607389)) (node (lf 104465954128022) (lf 126458467762266) (lf 104465954128022) (lf 104465954128022)) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 55528894341157) (lf 3211591) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026797) (lf 1513254010252525640) (lf 16980484325))) (node (node (node (lf 14161240211) (lf 25233924152) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 3506553) (lf 3288703013) (lf 3288703013)) (lf 141300197728441) (lf 119311441764505)) (node (node (lf 7969822190145161576596) (lf 141303956250817) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (lf 12027664488512367419458) (lf 52232909938767)) (node (node (lf 12819112095) (lf 3309861) (lf 12819112095) (lf 12819112095)) (node (lf 11511308769138242289688) (lf 131956831289446) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 981897982156300482) (lf 128108608659657)) (node (node (lf 1026919682631049378) (lf 3375445) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 95509714830349899919622172) (lf 5839151171) (lf 62129856897071)))) (node (node (node (node (lf 1122313) (lf 17114718415) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 3211615) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401632412) (lf 1531274456545771588)) (node (node (lf 117110136283283) (lf 68726792364093) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 102264782405656) (lf 3288719399) (lf 3288719399)) (lf 97322144410151951708749891) (lf 104576584825608357357961242)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638464533) (lf 117661166649416) (lf 31339638464533) (lf 31339638464533)) (lf 44535120453641) (lf 1144036915261587614)) (node (node (lf 105563922088092) (lf 3473717) (lf 105563922088092) (lf 105563922088092)) (lf 136901614182553) (lf 15906611405) (lf 8855486620552901755048))) (node (node (node (lf 13691617436) (lf 132507192074417) (lf 13691617436) (lf 13691617436)) (node (lf 128104447402121) (lf 3506535) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117051) (lf 990910679573217428)) (node (node (lf 10268893331) (lf 1153060608667254972) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 109962437656616) (lf 16040452267) (lf 16040452267)) (lf 55531042054213) (lf 999920078253867162)) (node (node (lf 4093878293) (lf 3490067) (lf 4093878293) (lf 4093878293)) (node (lf 846776247694688404) (lf 138552693194836) (lf 846776247694688404) (lf 846776247694688404)) (lf 128107132035269) (lf 1603340847750348836)) (node (node (lf 12013838499) (lf 3375425) (lf 12013838499) (lf 12013838499)) (lf 103916399583387) (lf 16040730831) (lf 62129722662957))) (node (node (node (lf 5570224147) (lf 1007699) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 3359091) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568176) (lf 119311441649815)) (node (node (lf 10330428900450345598984) (lf 140754602934462) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526761) (lf 119858847760436) (lf 97318524526761) (lf 97318524526761)) (lf 1026937276696404162) (lf 139103053766869)) (node (node (lf 2214846487) (lf 3195163) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 139652607492186) (lf 1515577) (lf 1515577)) (lf 1486230763086635074) (lf 1612349146650951718)) (node (node (lf 99517145063587) (lf 3424585) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 132505178595529) (lf 16980484269))) (node (node (node (lf 46730922074131) (lf 141303956054201) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 3375485) (lf 7315234853) (lf 7315234853)) (lf 141300197695649) (lf 136903762026697)) (node (node (lf 1269787) (lf 1157564758855909568) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 131953878499386) (lf 3959840803) (lf 3959840803)) (lf 118210990497987) (lf 69825364451359)) (node (node (lf 14966579355) (lf 3375401) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 136355548954736) (lf 16711622837) (lf 16711622837)) (lf 7315497035) (lf 132506789404841)) (node (node (lf 56628003282983) (lf 3490133) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472891) (lf 102157552558725185994768402) (lf 69826438291503)))) (node (node (node (node (lf 145140367032329) (lf 9372026984762097385646) (lf 145140367032329) (lf 145140367032329)) (node (lf 10920724719606218145828) (lf 3514795) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356244527) (lf 1531274456545656852)) (node (node (lf 117110136348821) (lf 14020088513050138345532) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 117657945423896) (lf 4228243499) (lf 4228243499)) (lf 13624729795) (lf 122610379350227)) (node (node (lf 981871590655615122) (lf 3178765) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 126457259802696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1477220814650114056) (lf 6913024067)) (node (node (lf 2617548835) (lf 3227961) (lf 2617548835) (lf 2617548835)) (lf 34638576050203) (lf 6376005711) (lf 16040960203))) (node (node (node (lf 148439304618014) (lf 141303419347153) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104447385737) (lf 3309933) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117039) (lf 1761367)) (node (node (lf 14429659287) (lf 1720444884832075870) (lf 14429659287) (lf 14429659287)) (node (lf 8781505959783715651750) (lf 1376296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112713432342723) (lf 1810525)) (node (node (lf 10537361557) (lf 3227925) (lf 10537361557) (lf 10537361557)) (node (lf 12819308711) (lf 125358687682646) (lf 12819308711) (lf 12819308711)) (lf 128107668971721) (lf 130307497435301)) (node (node (lf 801734203301724323) (lf 3547567) (lf 801734203301724323) (lf 801734203301724323)) (lf 102816351084699) (lf 14966972615) (lf 68726792429613))) (node (node (node (lf 10134659219) (lf 679987) (lf 10134659219) (lf 10134659219)) (node (lf 11745452195) (lf 3506547) (lf 11745452195) (lf 11745452195)) (lf 11806208974138999439392) (lf 122609976533143)) (node (node (lf 119307817394327) (lf 141304359002353) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607919) (lf 131953475846196) (lf 132504104607919) (lf 132504104607919)) (lf 43435608825923) (lf 139103053717709)) (node (node (lf 4228112411) (lf 3178785) (lf 4228112411) (lf 4228112411)) (node (lf 31339638497305) (lf 2031736) (lf 31339638497305) (lf 31339638497305)) (lf 13893214411) (lf 131407143297191)) (node (node (lf 125906229436579) (lf 3244363) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977645) (lf 131955422773448) (lf 139104396091597))) (node (node (node (lf 29139004497941) (lf 140754200232120) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 3473789) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 1117012018962530504)) (node (node (lf 50029859659795) (lf 3195139) (lf 50029859659795) (lf 50029859659795)) (node (lf 12148170915) (lf 109964048269376) (lf 12148170915) (lf 12148170915)) (lf 127008023060679) (lf 12913288357382577569822)) (node (node (lf 8191210140627843104918) (lf 3162411) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 139654620758136) (lf 12416524441) (lf 12416524441)) (lf 6241755205) (lf 136905372803301)) (node (node (lf 96218610196643) (lf 3424599) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021037) (lf 14295916691) (lf 16175194343))))) (node (node (node (node (node (lf 548883) (lf 132507192058063) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 3391835) (lf 15503532199) (lf 15503532199)) (lf 139101174472877) (lf 14698569875)) (node (node (lf 10182981046451145187346) (lf 8389615707) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906250925) (lf 3408255) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 1794139)) (node (node (lf 87421711769747) (lf 3326211) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824099) (lf 125357211287616) (lf 12550824099) (lf 12550824099)) (lf 963883583378350274) (lf 140202699612319)) (node (node (lf 1297054836638056472) (lf 3457325) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 136902151184565) (lf 14832738507) (lf 128108474212521))) (node (node (node (lf 368669) (lf 1657386792662171696) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 3424613) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705583) (lf 117112149942421)) (node (node (lf 1237015) (lf 141304224522429) (lf 1237015) (lf 1237015)) (node (lf 91277957943850287122169894) (lf 131951596797976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 46734143692867) (lf 121510733373595)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447589) (lf 117661971955796) (lf 103916265447589) (lf 103916265447589)) (lf 128106595147973) (lf 59930162520101)) (node (node (lf 3422871587) (lf 3440955) (lf 3422871587) (lf 3422871587)) (lf 94905178115550791936065562) (lf 6375989319) (lf 15973843114))) (node (node (node (lf 1204243) (lf 9445818464107210014928) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866543) (lf 1540282755446259734)) (node (node (lf 963857191877664914) (lf 14093884496544365527102) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 35737416605737) (lf 138549740404776) (lf 35737416605737) (lf 35737416605737)) (lf 125908377182403) (lf 68725718605853)) (node (node (lf 14832378013) (lf 3277079) (lf 14832378013) (lf 14832378013)) (node (lf 12013854871) (lf 139652339056726) (lf 12013854871) (lf 12013854871)) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 29140078370853) (lf 3227973) (lf 29140078370853) (lf 29140078370853)) (lf 855786745484361882) (lf 62127843434573) (lf 16980517101))) (node (node (node (lf 12013723795) (lf 3080313) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 3424633) (lf 3288703019) (lf 3288703019)) (lf 141300197744817) (lf 999917328870719638)) (node (node (lf 119309428007061) (lf 141304224751857) (lf 119309428007061) (lf 119309428007061)) (node (lf 864788446912544936) (lf 109963645616186) (lf 864788446912544936) (lf 864788446912544936)) (lf 56630687899719) (lf 1135028616763637916)) (node (node (lf 86441664369572614550798358) (lf 3178789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 136354743648356) (lf 66524816023577) (lf 66524816023577)) (lf 13893198019) (lf 130857387475110)) (node (node (lf 810742502202319010) (lf 3293521) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810925) (lf 5704933443) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 17114718439) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 3195229) (lf 15503581351) (lf 15503581351)) (lf 7084401006900703232156) (lf 51132995624981)) (node (node (lf 117108257235091) (lf 8255135803) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 3539327) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033746499) (lf 52232909905947)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 138551351017536) (lf 33538661834789) (lf 33538661834789)) (lf 1035945575865442498) (lf 1004422578034032798)) (node (node (lf 106113677910169) (lf 3375413) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 15906513101) (lf 136904835670185))) (node (node (node (lf 1417373) (lf 132507192107217) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 3408231) (lf 97318121824393) (lf 97318121824393)) (lf 12953575611) (lf 121510330671253)) (node (node (lf 1252017190694215698) (lf 140754468700348) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040468655) (lf 98967321215016) (lf 16040468655) (lf 16040468655)) (lf 55531042021443) (lf 120410684874907)) (node (node (lf 2214830101) (lf 3260687) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571364) (lf 126458065109076) (lf 846777897163571364) (lf 846777897163571364)) (lf 119310502125705) (lf 1603340847750594596)) (node (node (lf 87650737709102135901454371) (lf 3277119) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559963) (lf 14027448523) (lf 1941613))) (node (node (node (lf 5570207763) (lf 9445818464106941382832) (lf 5570207763) (lf 5570207763)) (node (lf 1342097980676988962) (lf 3441009) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371810785588751483038) (lf 119311441748119)) (node (node (lf 18143619768329) (lf 140203773386943) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681343016) (lf 109963242962996) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 125908377247941) (lf 12839492372788972978204)) (node (node (lf 8117414157133615939732) (lf 3490073) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167016493206) (lf 131956025983066) (lf 101167016493206) (lf 101167016493206)) (lf 1663051) (lf 1612349146651181126)) (node (node (lf 10773132750418941878306) (lf 3227975) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738222026781) (lf 1513271052884099148) (lf 15906676941))) (node (node (node (lf 7748434236364146507923) (lf 25233924152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 3539321) (lf 4094042157) (lf 4094042157)) (lf 106115557105825) (lf 136903762043081)) (node (node (lf 7969822186296669536392) (lf 1157564759124410608) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959857203) (lf 1523770) (lf 3959857203) (lf 3959857203)) (lf 12027736546106405347394) (lf 69825364451415)) (node (node (lf 14966595743) (lf 3211559) (lf 14966595743) (lf 14966595743)) (node (lf 12953526453) (lf 136354877866086) (lf 12953526453) (lf 12953526453)) (lf 1679437) (lf 128108608659625)) (node (node (lf 1026919682631073957) (lf 3391829) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557187765) (lf 5839151123) (lf 69826572574799)))) (node (node (node (node (lf 40134926082057) (lf 17114718383) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 3277151) (lf 31338833174565) (lf 31338833174565)) (lf 9298010295745849426076) (lf 1531274456545771540)) (node (node (lf 99516339658901) (lf 1711436586065690716) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 105563317338136) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 104576584825608357357895706)) (node (node (lf 120409073901723) (lf 3178761) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 119860189937736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 44535120437257) (lf 6913040483)) (node (node (lf 105563922088088) (lf 3506485) (lf 105563922088088) (lf 105563922088088)) (lf 9150449853405299277976) (lf 8707854109071898132676) (lf 9150634525732254580904))) (node (node (node (lf 385055) (lf 141303419347177) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 3178861) (lf 101716705222821) (lf 101716705222821)) (lf 12953575599) (lf 972894631594852500)) (node (node (lf 118207768879251) (lf 2089087) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 116559507521576) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 999920078253801626)) (node (node (lf 6241361941) (lf 3522835) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163456660) (lf 139652204838996) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 11476983971) (lf 3408193) (lf 11476983971) (lf 11476983971)) (lf 105015911276715) (lf 13893198023) (lf 68727060930637))) (node (node (node (lf 3422773267) (lf 1007667) (lf 3422773267) (lf 3422773267)) (node (lf 11611234467) (lf 3391859) (lf 11611234467) (lf 11611234467)) (lf 11806208975238779568160) (lf 122609976631495)) (node (node (lf 10330428900450345582600) (lf 1153061708313116862) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783085) (lf 1474612) (lf 106114751783085) (lf 106114751783085)) (lf 1026937276964839618) (lf 121510733455517)) (node (node (lf 4228128799) (lf 3244315) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542185) (lf 1867876) (lf 35737953542185) (lf 35737953542185)) (lf 1486237360290627659) (lf 131407277777095)) (node (node (lf 125905424130211) (lf 3457353) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 132505178579145) (lf 139104396091621))) (node (node (node (lf 29139004465171) (lf 136904835801273) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315365933) (lf 3391869) (lf 7315365933) (lf 7315365933)) (lf 141300197630113) (lf 119311307448473)) (node (node (lf 50029859676187) (lf 1157563659344281792) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840787) (lf 136351925076026) (lf 3959840787) (lf 3959840787)) (lf 127007083520195) (lf 69825364418639)) (node (node (lf 12819095703) (lf 3408169) (lf 12819095703) (lf 12819095703)) (node (lf 12953526441) (lf 138554572243056) (lf 12953526441) (lf 12953526441)) (lf 5436448837) (lf 136904835915977)) (node (node (lf 56628003266595) (lf 3539285) (lf 56628003266595) (lf 56628003266595)) (lf 103916399665325) (lf 14430150867) (lf 13503521126143398363182)))) (node (node (node (node (lf 110512261243017) (lf 1974385) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 3195235) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356244511) (lf 119311307530437)) (node (node (lf 810733705035423890) (lf 14020088513050138345532) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468971) (lf 119856968712216) (lf 7449468971) (lf 7449468971)) (lf 14161600707) (lf 122610379350219)) (node (node (lf 981886983952629915) (lf 3195149) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608667668) (lf 131954818023496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1477224663142154248) (lf 6913024035)) (node (node (lf 2885984291) (lf 3277113) (lf 2885984291) (lf 2885984291)) (lf 94902964506261946789871642) (lf 7449747535) (lf 16040960171))) (node (node (node (lf 1433759) (lf 141303419347121) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 3342701) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117023) (lf 52232641470535)) (node (node (lf 10671546515) (lf 1720444884832075838) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 125355600674856) (lf 1450033) (lf 1450033)) (lf 117111478853827) (lf 51133398294605)) (node (node (lf 12684861595) (lf 3277077) (lf 12684861595) (lf 12684861595)) (node (lf 12819308695) (lf 126458199326806) (lf 12819308695) (lf 12819308695)) (lf 119311039013001) (lf 129757943210180)) (node (node (lf 1351717) (lf 3457347) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 16040714439) (lf 13429734148748914294828))) (node (node (node (lf 10403094675) (lf 1666398938913718322) (lf 10403094675) (lf 10403094675)) (node (lf 12550791339) (lf 3539315) (lf 12550791339) (lf 12550791339)) (lf 106115691421873) (lf 999917878962176198)) (node (node (lf 119307280507017) (lf 141304359002305) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751766697) (lf 136351522422836) (lf 106114751766697) (lf 106114751766697)) (lf 47833655337027) (lf 139103053717661)) (node (node (lf 6375596059) (lf 3211553) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119913) (lf 2064508) (lf 66524279119913) (lf 66524279119913)) (lf 120410282221763) (lf 130857454854342)) (node (node (lf 99517413531813) (lf 3342667) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 131955422757064) (lf 139104396091565))) (node (node (node (lf 46731190542357) (lf 136904768684216) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 3506557) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 977398781112287384)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 1318945) (lf 3195179) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 139654889193596) (lf 16711622825) (lf 16711622825)) (lf 7315497029) (lf 132506789388489)) (node (node (lf 11342766243) (lf 3473751) (lf 11342766243) (lf 11342766243)) (lf 139100906021021) (lf 14698602707) (lf 17114734831))))) (node (node (node (node (node (lf 548899) (lf 132507192058031) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 3440987) (lf 11745419427) (lf 11745419427)) (lf 139101174472861) (lf 8043744303020015894674)) (node (node (lf 10182981059645553156114) (lf 8389615675) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992677) (lf 3441023) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 52233044189211)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 126456722931776) (lf 12550824083) (lf 12550824083)) (lf 1035941177416278210) (lf 140202699579599)) (node (node (lf 1297071879269629980) (lf 3522863) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 101716973658265) (lf 15906480331) (lf 136905372803273))) (node (node (node (lf 630813) (lf 13577312605488510795824) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 3457381) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705567) (lf 121510599237829)) (node (node (lf 47830433718291) (lf 139104127525053) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 136349643374616) (lf 11879702699) (lf 11879702699)) (lf 55530236715075) (lf 122610245066955)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447573) (lf 119860995244116) (lf 103916265447573) (lf 103916265447573)) (lf 119311039013063) (lf 55531981545509)) (node (node (lf 6644097059) (lf 3522875) (lf 6644097059) (lf 6644097059)) (lf 94905178124557991190806554) (lf 7449731143) (lf 130857723052202))) (node (node (node (lf 1543675923) (lf 9445818464107210014896) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 3342703) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866527) (lf 12617996332616565440534)) (node (node (lf 1253401) (lf 141304358887647) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 139649252048936) (lf 62125695672361) (lf 62125695672361)) (lf 117111747322053) (lf 68725718556749)) (node (node (lf 12684861589) (lf 3375385) (lf 12684861589) (lf 12684861589)) (node (lf 12819161239) (lf 1785946) (lf 12819161239) (lf 12819161239)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 55528357437477) (lf 3342661) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 62127843434569) (lf 16175177933))) (node (node (node (lf 14161207443) (lf 25233924152) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 3449251) (lf 3020251173) (lf 3020251173)) (lf 141300197744801) (lf 119311441764553)) (node (node (lf 6789122479188201341064) (lf 141304224751809) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080961229026328744) (lf 116560715481146) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 56630687883331) (lf 1135028616360984732)) (node (node (lf 10805829787) (lf 3195173) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 138553766936676) (lf 66524279021593) (lf 66524279021593)) (lf 14698537163) (lf 132506789404901)) (node (node (lf 1026915284316102818) (lf 3342673) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810909) (lf 5704933395) (lf 69826572574823)))) (node (node (node (node (lf 1597603) (lf 16040911055) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487970) (lf 3277149) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9298023808194401697964) (lf 46734814781461)) (node (node (lf 99516339626131) (lf 2072701) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 5570617411) (lf 104576584825608357357961290)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 139650862661696) (lf 33538661834773) (lf 33538661834773)) (lf 1646665) (lf 1144036915530088606)) (node (node (lf 106113677893785) (lf 3391797) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 14832738501) (lf 9150666052579048063176))) (node (node (node (lf 1679517) (lf 141303419363561) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 3424615) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405487) (lf 990910679573217476)) (node (node (lf 1252047977422446610) (lf 1153060608667254972) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 46734412161093) (lf 999920078253867210)) (node (node (lf 4093911069) (lf 3293455) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571348) (lf 131955623329876) (lf 846777897163571348) (lf 846777897163571348)) (lf 128106595147913) (lf 1603336999258325028)) (node (node (lf 11208532131) (lf 3309887) (lf 11208532131) (lf 11208532131)) (lf 103916399648939) (lf 14027448519) (lf 68727060930661))) (node (node (node (lf 1812127763) (lf 9445818463007429755056) (lf 1812127763) (lf 1812127763)) (node (lf 1342104577880981547) (lf 3457393) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1581121) (lf 122610110881991)) (node (node (lf 10330428900450345598996) (lf 140754603065566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11216124826914795126824) (lf 116560312827956) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 954875284611965122) (lf 12839492372788570325020)) (node (node (lf 1302559) (lf 3522841) (lf 1302559) (lf 1302559)) (node (lf 104465954029718) (lf 136354072559706) (lf 104465954029718) (lf 104465954029718)) (lf 50033081294923) (lf 1612349146651181094)) (node (node (lf 10773348923201055662114) (lf 3342663) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311931) (lf 114912858317001) (lf 15906676909))) (node (node (node (lf 1220629) (lf 141303956185305) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 3187075) (lf 7315267629) (lf 7315267629)) (lf 141300197728433) (lf 119311441666201)) (node (node (lf 7969822190145161576584) (lf 1157564759124410560) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187619) (lf 125356808634426) (lf 3557187619) (lf 3557187619)) (lf 12027736550504854511682) (lf 52232909938719)) (node (node (lf 10671579287) (lf 3227943) (lf 10671579287) (lf 10671579287)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (lf 5167996997) (lf 136905372803303)) (node (node (lf 1368103) (lf 3424597) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 6107586627) (lf 69826572574767)))) (node (node (node (node (lf 145138219417609) (lf 140203773452495) (lf 145138219417609) (lf 145138219417609)) (node (lf 31339370061861) (lf 3318163) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808193998979228) (lf 1531270608053633044)) (node (node (lf 117108525703317) (lf 1711436586065690684) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 109961363914776) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 104576584816600607743361050)) (node (node (lf 120409073868947) (lf 3211529) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782356) (lf 1638472) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1477224663142154308) (lf 6778806339)) (node (node (lf 105563922071704) (lf 3522869) (lf 105563922071704) (lf 105563922071704)) (lf 1531963) (lf 1695823) (lf 9150666052579047833768))) (node (node (node (lf 647199) (lf 132507057856721) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 3195245) (lf 128104984289445) (lf 128104984289445)) (lf 12953575583) (lf 990909030104334484)) (node (node (lf 10671562903) (lf 69827243532351) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 117659019165736) (lf 16040452263) (lf 16040452263)) (lf 11953868503918762827842) (lf 990912328639266970)) (node (node (lf 6241624093) (lf 3178773) (lf 6241624093) (lf 6241624093)) (node (lf 12416606375) (lf 119861129461846) (lf 12416606375) (lf 12416606375)) (lf 119310502109321) (lf 130307766132901)) (node (node (lf 12013854883) (lf 3440961) (lf 12013854883) (lf 12013854883)) (lf 105015911276699) (lf 14966972619) (lf 68727060930605))) (node (node (node (lf 5570256915) (lf 811091) (lf 5570256915) (lf 5570256915)) (node (lf 12550774955) (lf 3424627) (lf 12550774955) (lf 12550774955)) (lf 11806208975238779502624) (lf 122609976631447)) (node (node (lf 88520954929301) (lf 140203706269886) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 125356405981236) (lf 106114751783081) (lf 106114751783081)) (lf 1026937276964864197) (lf 139103053766861)) (node (node (lf 6375612447) (lf 3277083) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542169) (lf 1884262) (lf 35737953542169) (lf 35737953542169)) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 99517413499043) (lf 3162443) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 114912791199944) (lf 132507057823949))) (node (node (node (lf 46731190509587) (lf 140754200363224) (lf 46731190509587) (lf 46731190509587)) (node (lf 90673421238059478307651620) (lf 3416479) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7121298999747529801888) (lf 136903762026649)) (node (node (lf 32437539397651) (lf 3162371) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482931) (lf 138550948364346) (lf 1482931) (lf 1482931)) (lf 118211393167559) (lf 69825364418591)) (node (node (lf 14966579351) (lf 3424553) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 139654083887216) (lf 12953526425) (lf 12953526425)) (lf 6241787981) (lf 136904835915945)) (node (node (lf 1324083581899038754) (lf 3359063) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 103916399665309) (lf 14698586323) (lf 13503584177088541343790)))) (node (node (node (node (lf 11275534473) (lf 62129856946257) (lf 11275534473) (lf 11275534473)) (node (lf 10920724719606218145800) (lf 3309923) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823350956091) (lf 119311307530389)) (node (node (lf 954848893111279762) (lf 1711436585126035516) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243495) (lf 1245208) (lf 4228243495) (lf 4228243495)) (lf 14161633475) (lf 122610379350171)) (node (node (lf 981886983818403986) (lf 3244301) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973740197) (lf 136352864600136) (lf 101716973740197) (lf 101716973740197)) (lf 1477224663142137864) (lf 13060754226330580041762)) (node (node (lf 3422855203) (lf 3309881) (lf 3422855203) (lf 3422855203)) (lf 94905178124558541550665770) (lf 5302214727) (lf 15906463915))) (node (node (node (lf 1695903) (lf 132507057660081) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 3162479) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325103) (lf 1540282755446358086)) (node (node (lf 118208171532435) (lf 1720444884831944766) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 126455112319016) (lf 35737416622121) (lf 35737416622121)) (lf 125907571876035) (lf 68725718605909)) (node (node (lf 14832345243) (lf 3162391) (lf 14832345243) (lf 14832345243)) (node (lf 12416508055) (lf 131955757547606) (lf 12416508055) (lf 12416508055)) (lf 128107668906121) (lf 129757943210148)) (node (node (lf 29139809902627) (lf 3490115) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 16040845519) (lf 13429788193594314162220))) (node (node (node (lf 12013707411) (lf 1728691) (lf 12013707411) (lf 12013707411)) (node (lf 12550758563) (lf 3252619) (lf 12550758563) (lf 12550758563)) (lf 106115691421857) (lf 999917878962176150)) (node (node (lf 119307817394325) (lf 141304358969585) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030833321) (lf 138550545711156) (lf 132503030833321) (lf 132503030833321)) (lf 56629748359235) (lf 1135028616763703500)) (node (node (lf 4228112407) (lf 3244321) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119897) (lf 2080894) (lf 66524279119897) (lf 66524279119897)) (lf 13758980291) (lf 130857454854310)) (node (node (lf 125905692598437) (lf 3457359) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311925) (lf 1728595) (lf 139104127590605))) (node (node (node (lf 46732801155093) (lf 1153058409375531192) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 3539325) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 1117012018962530456)) (node (node (lf 50031738707987) (lf 3227907) (lf 50031738707987) (lf 50031738707987)) (node (lf 1532083) (lf 117660629778496) (lf 1532083) (lf 1532083)) (lf 127007486173379) (lf 140202699612375)) (node (node (lf 35736342749213) (lf 3244331) (lf 35736342749213) (lf 35736342749213)) (lf 16711622809) (lf 7315628109) (lf 132506789388457)) (node (node (lf 127004935774371) (lf 3490135) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138605) (lf 14430134467) (lf 16175194319))))) (node (node (node (node (node (lf 141841429446674) (lf 140203907735759) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005338427555) (lf 3490139) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971885) (lf 1744981)) (node (node (lf 86321931657363) (lf 8523833435) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 3473791) (lf 15906218149) (lf 15906218149)) (lf 5570601027) (lf 51133398278171)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (lf 1035945575462789314) (lf 140202699579551)) (node (node (lf 88521357631641) (lf 3211569) (lf 88521357631641) (lf 88521357631641)) (lf 136901614280873) (lf 14027432133) (lf 136905372803241))) (node (node (node (lf 630829) (lf 1657386792661942320) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 3506533) (lf 128104447402149) (lf 128104447402149)) (lf 11732417495893935505438) (lf 121510599237781)) (node (node (lf 47830836387863) (lf 140754468831452) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 138548666662936) (lf 11879702695) (lf 11879702695)) (lf 46734412128323) (lf 122610245066907)) (node (node (lf 4093878299) (lf 3211535) (lf 4093878299) (lf 4093878299)) (node (lf 101716973625493) (lf 1736788) (lf 101716973625493) (lf 101716973625493)) (lf 128107132035271) (lf 59930162274341)) (node (node (lf 3422904355) (lf 3277117) (lf 3422904355) (lf 3422904355)) (lf 105016045559987) (lf 7449862223) (lf 15839346858))) (node (node (node (lf 1812111379) (lf 8892402629997261095088) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (lf 17114325167) (lf 122610110882003)) (node (node (lf 13745439023113) (lf 141304358887615) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446957) (lf 102266661453876) (lf 62126769446957) (lf 62126769446957)) (lf 125907840344261) (lf 68725718556701)) (node (node (lf 14832345237) (lf 3408153) (lf 14832345237) (lf 14832345237)) (node (lf 104465954128038) (lf 125358956118106) (lf 104465954128038) (lf 104465954128038)) (lf 8560262142083443769480) (lf 61029808365639)) (node (node (lf 55528894308389) (lf 3162439) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 62127843418185) (lf 16175177901))) (node (node (node (lf 12013756563) (lf 25233924152) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 3473785) (lf 7315234859) (lf 7315234859)) (lf 106115557171377) (lf 136903762043093)) (node (node (lf 7969714099905612644488) (lf 141304224686273) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080969475564880044) (lf 117660227125306) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 56630687948871) (lf 1826911)) (node (node (lf 10805829783) (lf 3227941) (lf 10805829783) (lf 10805829783)) (node (lf 11511056563710483300376) (lf 139653278580836) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 14698504387) (lf 136904835916005)) (node (node (lf 1026919682362613922) (lf 3342675) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 95507501207548606221221916) (lf 6107619411) (lf 62129856897103)))) (node (node (node (node (lf 13020446866) (lf 16040911023) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 3342685) (lf 1384489) (lf 1384489)) (lf 9298023808194401697948) (lf 51132995510293)) (node (node (lf 117108525670547) (lf 68727732019261) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 98966247473176) (lf 3288719403) (lf 3288719403)) (lf 6644359235) (lf 104575551798932480008470554)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (lf 44535120453701) (lf 1144036915530023070)) (node (node (lf 88521290514584) (lf 3424565) (lf 88521290514584) (lf 88521290514584)) (lf 136902151184537) (lf 15906480325) (lf 9150666052579048063144))) (node (node (node (lf 1679533) (lf 132507192074449) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 3457383) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 8117540287063797563540)) (node (node (lf 87421443301523) (lf 139104060407996) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 105564391079976) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 8191345281055680184474)) (node (node (lf 6241394717) (lf 3326223) (lf 6241394717) (lf 6241394717)) (node (lf 828761849185206420) (lf 136353669906516) (lf 828761849185206420) (lf 828761849185206420)) (lf 119311039013061) (lf 13134568224772871192612)) (node (node (lf 11476967587) (lf 3350935) (lf 11476967587) (lf 11476967587)) (lf 103916399648923) (lf 14966989007) (lf 62129722662989))) (node (node (node (lf 3422740499) (lf 1007715) (lf 3422740499) (lf 3422740499)) (node (lf 11745468587) (lf 3482023) (lf 11745468587) (lf 11745468587)) (lf 35738356162593) (lf 122610110881943)) (node (node (lf 10330428896601853558792) (lf 140754603065534) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11216124835161333678124) (lf 117659824472116) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1026932878649893058) (lf 121510733455565)) (node (node (lf 2214846491) (lf 3162395) (lf 2214846491) (lf 2214846491)) (node (lf 104465551376534) (lf 138553095848026) (lf 104465551376534) (lf 104465551376534)) (lf 50033081278531) (lf 1612345298024710182)) (node (node (lf 95119098552483) (lf 3375433) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 132505178595533) (lf 16980484301))) (node (node (node (lf 29138736029715) (lf 141303956185273) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 3219847) (lf 4094009381) (lf 4094009381)) (lf 141300197728417) (lf 136903762043033)) (node (node (lf 7969822190145161560200) (lf 1157564759124345024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187603) (lf 126456320278586) (lf 3557187603) (lf 3557187603)) (lf 113812943986883) (lf 69825364451407)) (node (node (lf 12819095707) (lf 3309863) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 139653412798566) (lf 12416622745) (lf 12416622745)) (lf 6241755211) (lf 132506789404873)) (node (node (lf 56627600613411) (lf 3473749) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 6107586579) (lf 69826438291535)))) (node (node (node (node (lf 145140366901257) (lf 140203773452463) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786647049) (lf 3342687) (lf 26940786647049) (lf 26940786647049)) (lf 1564735) (lf 12544200348022960848916)) (node (node (lf 117110136316053) (lf 1711436586065559612) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (lf 14161584323) (lf 104576584825607806998102042)) (node (node (lf 837756402579759250) (lf 3227913) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 125357748158536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12101424440460528091144) (lf 6778806307)) (node (node (lf 1335331) (lf 3211577) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 5436465223) (lf 9150666052578913616040))) (node (node (node (lf 647215) (lf 132507057856689) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 3244397) (lf 128105521160357) (lf 128105521160357)) (lf 17114341567) (lf 990910679573102740)) (node (node (lf 118208171548823) (lf 69826438225983) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 119858042454056) (lf 16040583343) (lf 16040583343)) (lf 11953940561512800755778) (lf 999919527894007962)) (node (node (lf 10805813403) (lf 3195157) (lf 10805813403) (lf 10805813403)) (node (lf 12416606359) (lf 1753174) (lf 12416606359) (lf 12416606359)) (lf 128106595131529) (lf 128108474179749)) (node (node (lf 12013887651) (lf 3522881) (lf 12013887651) (lf 12013887651)) (lf 105015911211163) (lf 16040714443) (lf 68726792429645))) (node (node (node (lf 82814444134824463330082835) (lf 811059) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816082649251) (lf 3473779) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 118211661586583)) (node (node (lf 119307280507029) (lf 141304359002361) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 126455917625396) (lf 132503030849705) (lf 132503030849705)) (lf 1630279) (lf 139103053766813)) (node (node (lf 2080595991) (lf 3490079) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 1966192) (lf 66524816023605) (lf 66524816023605)) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 125905692565667) (lf 3195211) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 131955422773452) (lf 132507057823917))) (node (node (node (lf 46732801122323) (lf 140754200363192) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 3441021) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 136903761928345)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (lf 127007486189767) (lf 12913148743045081579550)) (node (node (lf 14966841503) (lf 3457321) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 138555109113976) (lf 16711688377) (lf 16711688377)) (lf 7315529805) (lf 128108608430249)) (node (node (lf 1324114368627269666) (lf 3408215) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 139100906021045) (lf 14295916739) (lf 13503584176538181550126)))) (node (node (node (node (lf 13423018121) (lf 62129856946225) (lf 13423018121) (lf 13423018121)) (node (lf 10920724719606218129416) (lf 3375461) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823350956079) (lf 121510330785989)) (node (node (lf 954862087250813074) (lf 141304224653533) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449468967) (lf 125354526933016) (lf 7449468967) (lf 7449468967)) (lf 945866985711370435) (lf 121510733439179)) (node (node (lf 981886983952621714) (lf 3260685) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103915996995749) (lf 138551887888456) (lf 103915996995749) (lf 103915996995749)) (lf 114912455614661) (lf 1876069)) (node (node (lf 6644080675) (lf 3359035) (lf 6644080675) (lf 6644080675)) (lf 94905178124558541550665754) (lf 6375989323) (lf 16040681643))) (node (node (node (lf 1695919) (lf 141303419314385) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 3211631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819325087) (lf 1540282755446358038)) (node (node (lf 14429642899) (lf 14093884496544365527102) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688745) (lf 131952670539816) (lf 62125695688745) (lf 62125695688745)) (lf 117111747289283) (lf 51133398294557)) (node (node (lf 10805813397) (lf 3211543) (lf 10805813397) (lf 10805813397)) (node (lf 12819259559) (lf 136353804124246) (lf 12819259559) (lf 12819259559)) (lf 8560262142083443769540) (lf 127558718357668)) (node (node (lf 55528088969251) (lf 3178821) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 8781650092566125297862) (lf 13429788191944442740780))) (node (node (node (lf 14161191059) (lf 1720498) (lf 14161191059) (lf 14161191059)) (node (lf 837765199746654370) (lf 3375481) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744829) (lf 972895731106496662)) (node (node (lf 101715094446217) (lf 141304358969537) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607917) (lf 139650057355316) (lf 132504104607917) (lf 132504104607917)) (lf 47834058006599) (lf 995415378645057692)) (node (node (lf 6375596055) (lf 3277089) (lf 6375596055) (lf 6375596055)) (node (lf 35737953443865) (lf 126459138850916) (lf 35737953443865) (lf 35737953443865)) (lf 14698520779) (lf 127558852591782)) (node (node (lf 125906229469349) (lf 3178833) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 5839167571) (lf 139104127590573))) (node (node (node (lf 46732801187861) (lf 1153058409375531192) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 3359103) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 1117012018962432152)) (node (node (lf 10404224882845128286226) (lf 3260675) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466531) (lf 119859653066816) (lf 1466531) (lf 1466531)) (lf 127008023044291) (lf 122610245099679)) (node (node (lf 35736342749209) (lf 3309867) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 14027432139) (lf 136904835899593)) (node (node (lf 11745435815) (lf 3539287) (lf 11745435815) (lf 11745435815)) (lf 106115557138589) (lf 14430134419) (lf 16175194287))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c0184bc5981a2d6c1d580a90f3a09744578bdb075a003c49ec5f910bd22b66068b5b01520eac12d825d04aa221c5e28b450ace15942af8bdf001e01040188115060a1b5c607468f8756096c0548255181a2d6c34783fb00621564020814d0b0615ac12e8bdb001e010c1fb8ad307520eb41e2879f10a6214445688d511ae1b9c0ba8b5917fa218c52f8a611222241c4fa898d0c7e0c54189807f00fa0724014891911ee24f4055468f981a2d6c1d580a90f3a1a3c457498180da0c5a347c441075602a46068b5b04aa160c018813d0dae2d140908c110d721e7c2a5825b048e21441ca88cf077a235446d88d711b20bdc37385b516022d645ab8ad30082184c3088863029a01dc2598a5f14c224444838a0113021a3c07f894f11ee246401487b107b207241638274981b02a41d5825b04ba0954440888316ba2d142b385650abe2f7c00780410062303408a8305088a05241de4c11875602a43cf825b04aa160c01886d7168a221c5ae8c11119e23342228be2982327ac4838a6110c6235c5ac4c0f877a05dc3584c0d81520eac12d825d1102220c5ae8b450ace2fc40078be5822a1ac2456c3ab01521e7c3ce825b17ca2d6c45683a9178a233c5ae4be59102220c5ae8b4517e223325f1c5b5008102a61d5825d17ca2f8c42e8bdf168a221c5ae80a9181711041de4c09921628925f7c85117a312c4308491b97f627d2054c3ab04ba2f8c5ef8b4511062d6c5f787a10f862d5c3e48b53174a04843d5888716ba2e1459b885d17ca096c428884f076e01a4082813911aa003c5e880410dce12042fb8b590b2a2c9c4318a5f14c2298c4888907121227d45108a4b0c7a18fc394872b096212cc0dd833115a607040e480291232246c47b88fb11ea24944e389e1000e13ac2e480a910421fa401c4bef875609745f18bdf168a220c5ad888716ba21745f2884f0fc61e6c5df880b115211145aa88d7077a2d640b68bef10c5301e2c887a097c70eac5f18c058772217a5f3c44111a52f8e5f38be30d6e2d144438b5d1807110446a4be797ca2f8c35b8b45110e2d745df844518012f8e5f283ab04b6097412a8be3168a221c4418b5d16b62fdc5f38c03119222aa601cbe518030bf41de4bf78f3623144544be78f42227c46783b310bd2f8e35a8bf116ba22045ad8be30dae00c25f2c3ab04b609741d88be516ba2f9c5ad8883168a2f7c35b8bf18e062fb6380804097cf2f945ae83ab07520eb41e2825d04aa0fec1f883f717ba00c4580885f0ad62b4c5c287a1166e1f8c5df880b16aa2f9c45388d10d721b642c686e702ea2c9c5fe8bed17e22d625f9c90713d6184a5f6cad3109e2fe45a98bf3162a2fdc5f6898a97ff01dc3094bfd86a20d225f9c85109c612c45f9861117f724444f44bf98e821cec3c081e297ef214c1898315037601f43a08a9d16a619dc0e3887907222ae25f9c85117e52fd64888bf393ea18f25f8c84f06ae219c5f7ca5f17db2444514874d17d707b41a74be7970a2cdc429884f11ae2d64431835714be29844888907145226343a6874b06260c540f684e503322f9c5f4c00f00ca0d3a5f3c1bb0bee125c593874100fe01dc5a98ba9800e07245d44be587560ec412e82551102221c5ad8b4507f600c45f1c6d517c31ad45efc603179f18040074bc18daa00c21d5c3ab17822d745ef8bbf0f522f841e083bf06060c145e7800e97c32f045ae8bdf177e1ea43d183ab17ba2f6c5ad8883168a1594020844317aa0f0a5efcbc116ba0eac22283bf078621741818305001e2f6c3d38bdd16b6220c5a287030d6d2f761fd8ba497b7159c2ae8b4511062d6c5ecc3fb07f200c25e0c3ab1102221c5ad8b451782159c5e283c117ab0c0c5e5c305001d2f164408b5b07f62f125e0c7a7174a0fec36b83c110ba1ad21d5cbc102760eac0898bc9177e2d744408bc516b62e943d34bc98f461ea41448bb38b0a00c21d5cbc102762d141d5888317652f065e08115060a2d141dd888708822d725e0cbd5022604345e0800f06060eec5e487a30f522e942b28b5b008222045e54bd5968a221c5ae8bd5001e0c0c5ebc44107752f565ea82fd07762f245e787a897ab2d144438b5d088a2f4e17e83ba9783044c0868baf0ace2e943d48b5b11022f025e8cb450232221c441813d16ba2d6c46b88aa979f159c2b18b450082221c5e5c44316b92f260b782b7008220442db8b5d0f4e22044438b5b168a04345d243ab968a220c5ad888716ba1e9c1e283ab02760ebc1f883f907ee2c040188ad30aba15645e4810f02e2003c3d187e310162d545e58b59179b235c4684bcb90a6213c1ab886514be29844888907145226343a6831303da06ec0dc4bc9968a221c5ae8041178f204c3d14bc59102221c5ad8b4507f22f0e2af803097832d745dfc813177b20440204bbb83fe01025dcc927176f00a45dac8fb12352ece5d28b5a976323d40034baf8ace1e9a5d6c07f1757001c5d4c02911ea29b448c4ba7924a29b44ef4ba58fa21f3c0184ba38aca1c043564ba185ee0fac1de4b9f8f5a2e761ee8894973713e432d4b9989622c525cbc4ef172b158424f4b93800e00e447c8a6f124d2e464938038971f224c5c6c90914ed2e2e42d886514a22a0452f4b89892a1e825c3c37901d92e162fe85ff001d2e0e05c865e9703080c3af4b7f812e18ca5bec1390061) (ReplayFast.packedGroup 6 0x107445f49d594da2752207c4950b02134a206c40f005610326f5c1ad067a0cba6f4c5f50d6133564738de719521f6466a4de7915622a436d8d4a9bcb1c4c3fc8b6a9bc70dcc6f0c203048532a62028ca89bbf162c2c3873a9bbb0dcc1a34ddb982a15a26d2c5011b4937662c684cc9baf2c546eac66b166d374e2c684d29ba320144254dcd9b921f743ef8dcc9b9f37243ed87d91b9b2f040188dcb880a22aa6e4c8a71152100c5e04dc786b2371600980d29b87059c0b9847a97831b5c5e04dc1900e17444254dbf886e23426dec4010659362627b875a931b36244c64cc38cd2330a6ddc76f0eb934560a185911a2936e617084769b6f0d5c4334db597fa218a6d9c1d103f209026d8c1fb069536be42e83489b5b29844314dab9a6e22f26d4c90910c5274e52789d29b4f0bd41974da590061d6a6d1c7ab0e75368617b885e9b3f08241a54d9d992a29826cdc285006136661be88789b2f0e2443c4d95871221da6c9c1ed069536464498d8f991629c26c6c66f10f532be3f28cae9b171fec6104d8994ea25ca6c3cc5f0c79361653289f89b07246c31e4d81950227d26bfc2c9043d35f66238a1e9af71e1c4774d798072109c4958a41135535de0f687509aeb138c3a54d738bea217a6b8c1df0efa1f0439e4d1f8b32347a67bc37f19ed32e61bf8cb89adf0b5423a4d6d85ee0fac1954d6b86fe0b8423a492f942e241601c8905125d35a61e9839e9acf045435b4d6590b218526b1c4930a0935861bb887a9abf0dc443d4d5d87ee22ba6adc7d50061356620088aa9aaf1fbc45c497594ca25d26aac1770566112a6a9c8390e85354664d8c429a9f132439d4d4d8fb221326a5c7d91a29352621b8cbe9a8f2e344c74d45971a27b26a1c7e51a831c4c3a54d3f8e261d3a69ec7131a771f943a64cf3885633ca69cc2030eb9302e17e8c0a9a6f29fc488c91114be218a69ac7051a6720544664d3189f21d6a697c203194534b668d89469a570acc0204bfb97f629fa694c76d10e9349e26b874a9a4b0dc443c4d239a3626ca690c90d14d2219a68fc59b117134761c188789a3729d44c64d19994e22e268bca75144134563ed80309a2729a44a5ca191295323e43287e5191d34463c288749a1f2194484c90914c5253e536894e9a1b298c53289b49a1722f42d388ba9a130bdc1de492780720404493895194de2542683c7ad188133ee67d898a9a0b155424f4d0390ce340664688bc99ff18f42d288b899fb1fac45c4cfb922229fc45e4cf988020dac23c4cf785c211f267ac3f7077933ce17e834899e30ca43a04cef899600c2676c5df0c2933ae17a8371069125de1e688969217242c4bb4ce990b6262c5408a5099cf1bec672c5650d6d338e1f88c0099c312fc3164cdf8fbe00c266ec77519b70e3443b4cd99002233a66bc4ff0cc5335636c88a699a721a4668c897199f2984666ca7514e5241e4838a73112d332e645898a9993199c43d4cc78cce21e260bcc1714fd33161c18876998717cc32f4cc188622e8265fc2f506d60d22633cc67043532f637f86629977077c1954cb985c211fa65bcc51062532d61e3839c9967159c35b4995921e2652658c38d05c2090a656c809008127ae65689ea995f244453f88ba995b241c655ca6110cd32a62018030994f32344334ca590d2298453a898d062d328e17a836d0695328630a8c9f921a27c264ec8e510f1326e30a8a25944a293c4f74c9993e2325e50c8992992b29d44f54c938e5a32466048990991f22ec646ca5f19172a0453f4c898e96321e6238a5e990b2ff44344c8394c629945254c818dfa198a63fc4e10e9531f6389872c98f7274c5278a6698f323dc4bc824a92db29744b64c7791ca31d61bb887698e70e744cfc911133d31c64888a5f10d131be3b788010ec131b646d88a698d70ddc43c4c6798ce25da634c76710e9319e4858a6710d131963e488a898c719c443a4c6189ce18f42d3874a98bf27e45328a8498bb0e0c62dc8e910ed316627c875e939729744e548fb807223ec4934c578bce1ba462ac4e70c7923ee47d897b0495314e2f986650cbd31464348bdb97b62632627c2f506e20d2a626c8db189710044544c4985d60f4c1894c47950228a2622c58d0061310e258872c98831c4c3954c3f82921b8c2c185910f4d30f6265862918770cc461cc3ff186f0ff40184c158b06305261ac5f30cce1972619c73f0e7a163c3eb803098631cfc39e858f099930be2dd8c22985b205c2dd8040985709743d44c2983fa1dd43af4c278ff21ea2612c1bb0661308e15b8040984323744664c1f8ace307612e800e983707b40dc4c17950225c260ac585114d0ebe42e83af0d61304e22284430081303640388d911992ff65108bdb94ea29825e2ca9d115b01f4569468f949e28ba1d5c06d0c2502a64568b5d0756096c60a8041088a30345ad8bc5164e02a46098b370d1e2d4c3cf879d10a623544678bf102ea235c5ac886314c2241c4c68c17115e0f145ed83ad07ee15a4569858117fa0c4c60cc1bb0e81305e4568b5d0756096c60a8041088a02a43cf88d5181a2d6c46781711146300260acc0d16b622b45ae83ab0152097412a85590ac600c400783fb02120c146054c138f3e096c12e8b85182201042d985630b6a198c007806310bd3046222870711a92f166068b5b01520eac12a8bc50b06)) (q (ReplayFast.packedGroup 6 0x263a7e2c1dd0e793f0e09b84789f8312f424f4fbf898e1d0a7dec7cb0f42160439d4fbb94e629827dcc13d07793ede0b883bc9f6b179c5914d15915234544554fb38f8a1f1c0184fb1974a22a27d7c2550775249649280389f5b15643d04fab89c63d627d4c58d0e813e9e13883129f4b0f9444b4fa380f20f9418a4fa182660c52490c029142a24827cfc6eb1f3b179c31e4f9b90aa1ca27ccc7ab0e813e5e25085149f2b05ac23e4f93999a27da7aacf5510413e4644088949f1f1c4c59448f991f2001a5dac2cb14a700a45da8986945f299c5278a2f14c229d452987130e96216c7c6c48d09d1270e52e89c2938329bc4e04f8b87e222a27c4c78b10ed3e1e02d813901413e160d781e89f07006c07241b5836a06cc1dd4f8194fe208a7bfc01b0cee03b2539ca7514e622527bec80b11a93dee3c5866b10f92e9e5d380389ef309741dd4f7785ee0eea7bac3c503760c4a7b9c4bd0e753b561828ed49ee31bf446a4f6f857607b411e4f6d8bf6217a7b5c165026e063a643cc8710c53d667ac874a9ed3208c0dd82bb04793d9e3c388769ecb1e0443b4e858f5a3d5a514ce8514513d8e3c58e5e9ec31e2c43d4f5f8ac6127a7aec17500813d6e2f38b249eb321543204cbb86e60bf41f58cba9eaf208c7aac895199a29227a9c4c70e753d461e183bb02762f226adc7c90f451f5e3eb8d5a938f29b44e34f4f90162caa7a6c72b0e621c5425a4f4b84060d1a7a4c209069d3d1e2fa86d1115637a47a2c6ad051204ec60a80309e8713dc3af4f4182e605dc61a4f3f89c6218c71f86429e7b1bd445e4f3b90a6215c77288ba9e732ae45ab8b5d15d63cde164841d08a13cd60678ab900262c52799c43f185d32de4298cb69e631b6c36c80309e5f11a422f83469e5b00b4017840a9e5705dc2254f2990ca321c3a74f27865e0cac0a2809c9e4b10d405a83489e47162c2ea4ded8e2637b2790c7871c553c7e529885a9e3b074c39e4f1b8892010278cc8090886233a78bc7871e2b0dec43b4f138bc22f42788c66b1a213c3e3bc87429e1b0a042054f0b8be6199c3184f098b122122783c04108921c1c4684c91838e32447334f0582e6198a781c13b0d6924965368924992332441894d7d8e9635f43944e4f828a352a51ec85b1c9e18f2510ca6d147927d653a8a20922324444fa4f0185d60c4a512c611144a1cb277fc1bb18813bf63d8872a9df7235c4664ef991ba21d277bc88111253bd616488289de70bd4196490d80fa243453d4ef18d3e217a777c7ad0962224c776cd450c2127b653289ec944729945114eeb97be217a4a4ca6512913b967728a869dd3237c43c4ee791d23472743c8810f5a350c743889293a329944e84e9d8cca3a72772c68f0e953b8e18081169dc3202c4664edf8e261eb46fd4edd85fa217a76dc7e30f453b6625886189daf0e2c23a4ed580c20ef2769c4e30c7a1d2c768c68f13f531c66388a289d9f350c72d88bc9d571eb47554ecd93f229da765ce7b12ed3b26009821a9d8f105c1a34ec58ece1d72761c4d71b0d27e653289f90c7929365278a4c9d83128475fc8631b3a184275ec2fb10bd3aee3bd8d4e9d7317cc32d4c9783be1dac39f49f193e2325c18a4eb7883a22ea75ac4e31a813ace3f284e31d63361c45c4605801200343024eaf85d60c52756c76b0e7524a649480389d57298c4314ea989c61902644cc8910c53a9e66788629d4b1d9439d4943807224ac520894301553a8e24585509d430d744334e9f91b636fa74ec5f317353a6e3fd88d4877321742b38baf07721ada74cc0a30c853a5e2ee885e9d2b1eac39e4e9386ee11f2748c88507a6225a747c5f710bd25de44289769d1b11044674e8b8fca22e2744c8650f5a298a743cc4714e129fe53f8e859502291a741c8190f413a0604b80ee9cff363c44b4e7d94c6219273dcd0f14ed39e63f28d37117139de43d837711dd39d61be80ec944328846204e7385fe217a738c0f10d2138d626b8e349cdf01b47344e6d81220cc2735c0b9198539a625086329ccf071c6204e658cde365a731c211104539863d587289cbf19ac43d4e5d80fa0c5a72dca85145b29945164e59838e0c4c6488c429caf02e41ba80ec9cab01f46f9cdf310d1394e05c80ec9ca30d8c4334e4f93ee29d4529491b8bbe138c258863d12361842726c2f510bd392e1e28896921b24344f88e289c93360c7144e47838e0c6a722c1c718f9390e164821c9c830d944344e3f9b02297a71ec9eb1c5138ee31f8d219a4227f271cc2c9104538de2ef86109c6b1f8c3a54e338c06045a718c6e71c5f1f8c4664e2d86f60d2a715c38710ed38a62ef86129c4f36d43954e2597fa1caa711c2090ec53886104875e9c3f23644544e1d91b2229a4dbc453121f243c4db4b8d971a288a70dc3711c330bd41954e1789c61d3a70ac36b08fd384e25787289c231eac4574e0f8bc617945d54e0d8eda238c43b4e0b800e25ac47cca6f11f12ee65dc80389c1309bc13484589c0f01c40674e0580f20c52676c07d19d9380e0f6874c9c030d5c17583c706252e3e0dd87ab1881246648c802894c72e3c5314dff8bbe37f603e86129bf712c43944df999361ca25d8c4a10a8523de47b8bb09bef138c31e4df590c601f46f9ca69193e184a6f8c3dd112d37be03e83149bdb12c43948a250c21339e2fd8ce6917f) (ReplayFast.packedGroup 6 0x416a82bd05315d641c482b8b5d117a2a144849060a0db0bac4de506195722d648308ffea0af414c838905716662ca45598b2516462b3459888bd038e33ec2f382eb150a2a0c57d8a231b0a255c4dd87130e2a1c5c83c86b90d221a3407e88fd13b241b431e5057a0a6415c59b506b871e21e282bd07116a62b4c82b88bd16b9415e2ef8a8316b62ae40e3906a9fa3415c4688fd115d5419683280fea0f70df443b4fd1a0e23f4456950719112222c5a84fd185d6414c8388b3316522acc5918b3119f6071c57d8b250bce3f4468b89bb137a1c4c38a871720f21ae4348868d01f603f447c88fd13b241b431e8983151222f445c84230b422e42836c59d20da154425785710e6141e645388ab20ef10145d24fd1964a179c7e85071a0e22d4a4e3c4b7137e271c47b871b09d541d62118942a0e32d148388ab8a0e70bfc1065071838e17848298b3716ba2d6c67d8b0120d63f464fb863d0c7e135c05183770692217417f8301001e41c465488ab1fa211e2838cc15093e163c2c688a6a0d70bac68b8c951a3626f438987150e2e2d54838835110ee1dcc58a84b120d541c617583171e0201fc03b83c5079e23f4455891d0d72419a837c90312bd41b62ce84eb000e2732835c7310c2241a63d586b9114d419e2598610a0bf1c4c4de505791a2415a82dc80b16a9415e5ac8aeb16ba4154829905720b60d441ba886714c2297c6c08c8b117a10942118ad305d62ae445c8d1b20ce2ca45928b23152e071c2f3863d062e26f42d2806f0e2a417a833ca9d00fa0c5c0e38b52a0b7416c5ac4cfb883a33ec527505ba0aa416c575506592a22e4282dd05b20c72ae4830c35b15a5416e82b8ad320b62ae282fc7171725416e5a9886714c2346c1758a5f1b02299c48581c706260f1423b82bb043207b41a680a320b62c94591905d8bce18fa82dcb45166e178431f5057a0ae416682c836106ae2aaa82ccaaf06b62b2282bc86714be322c45e841d1601293e1e38a4ea0ab22244438ae8a0a72d745a286eb166d414612787a4a09f18cc249865ea09b1c14825c707008141262d785b90a8d411e1e68450a08b09747a8504381320ffc196504186ca004c10f503f82d6063a81ec7d7006240ee2658740a0730ac415a81b8a06f081c3b1503584ba3ecc3d150339f661e82818c03f205f16d4816c7a91416097a815c76f0eb540a62dc85b5093d409e2d785d8a04b16e4285502382e2045a809ca5d2025408638485bd0e1e00ec0ba88190ea6197a80fc5bd1032407601d87108e1b0be442f47098e1a00f4384501b905a20cc3d05019910a220457b501782ea030a80ac32d06660be40f250138bea130c2b386350f42282c35a87cb16f9404600681b70ad21ea2804d00720122baa501c7a10b6a280a807c4c3001d403631981470c5924f617d893c94bb1b3c52e500b817e0d22804c89507a62b4a803c883110a2ba2802c2e50506400e13b87a2a003125425f8a8094b7002417d8a5a9fe7221474888930f5a2b5278fc75d0ec614a43cb4ce387a622143d68a6d1a8e2252540c7a114161f8253ac00f03660d1a501ca030f4629be3a08a07835e281a536c1c7189129962fa86330c62163452ec69b0da6282c0184a5b81222966197832d050a079252bc5f50ace157c34d84cf0c5929563388a518ee621ea527c2eb06a6071c1894a4185fe28d6180800e943b17d42618a1b8ace127a50cc671142b1dfc43d4a0b8f4209f43d44a0784f2078a501cb89099615a43d04a01838a31024fec42b19c526be1528ff2805326bc0144007935e001a01cca150071240650a890093c728544f1491f9482247a481ca41120523fe52088fe91fb297447e499994ba26624b3ca5d12cd250652e89409273297449c491794ba245a38eca6f0e39279e5378a3493bb29bc50549d794de275a4bdca6f12f525965378964926f29bc49b497994da25e24abca6512ad26f653a8f1e937729d450149a194ea2682499ca81126506ae54081aa93732a0450042a393720a8a02bc9b900ad26964dc89a4929b26e44a6492b943224aa0b1ca1902c5248e50c8922930b28645034983943227f22d4ca4f0b511246527849084eb293c13a485b94b6216a4b0ca5910b5255e52a885a9267294442d493194ae216a38eca1b0e3924b650e871c8be3279c2f845a993ba16a2248c9bb092124ae4de8490854726141514275930609d20d5c9610355058e4ab816280af24cc02b49239262015a01cc92d0071247e49580388053248c014491d923a00a2481c91f0051001e48180069203240400348ff91fe001a47ec8fd000d35f63898d7c9fff219c5ac4dcf91ce373a794c7131e5137ae17f8dea917f222445f4f438ed23d0a66dc78119b53d2617f8f489eff0e447bf4f2586ea3c9267ac2f719e93ff64408b9c9ff7220445d4ff98efe397a7c2c2791f093e2e4728f8a9fef0e0c6b64ff58f0221ea47ac7130e321c6c00381cd11ea29b44b14ff384ee0b9a7f8c2fd1e953fbe3e5873c9fdb05243728feb805e10527f4c01b01d93f9e2b286ac9fcb15943d34fe38b9a15027f0c5010ec53f7e3e188a89fbb15943d04fdb8b7a16bc4254fd9908a16c44264fd78a1e20827eac565101a1e827e9c5650b7d3eee7dd88669fa3050c36f4fcf803603ba7e6c1ed09ae1d7a7e5c1dd04893f263cd873c9f8f1e7435a498f94ca))) (q (q (ReplayFast.packedGroup 6 0x22ec45e8fff136e29ac3e9890f1e7126de2d383c710ce44c45358155136d453e2f185e511f145360d9825ea0eb109483a514b8bf619bc8754ec18d723b02894c677225145262ef8b42a28f27c47145141817245028a2c5fb227e198c8a1c6fb0081450633684f90cbd44fe2808040a27b241449489cd128202ac03b84eb0962185289dc0f10d6144e633690eaa26f12c43088855188544d614a829f043144c63419130a2670a6c1d2513190ce298468d912113420bac45488a7078a1ae41cf839d20ae44be2f280771be5129e2f184a70c2144b62588730a2571f9458251298efe21d26e5c6d71b9531e663c8918a24f094c3d151258bbe18fa891c5df12ad448617583d1223f01fc18a511d80260872870c73f0e7606b4870511b92a225ec12583a3008e040288cc1ed0431445e3e0910ea22b1f343a0511380261472887c7650e7943de0e387131cce1fc487b4d0f9a1e0e5445e841d20fe443a888c1c718a23c02887c6d11156229c14487ab0bea2c2420581450c6a128443387c914c22c0c68b9095838e1cc2687c6d11156229c2fa839515823d1484a8a851a1e41647bac405195230542c786b51eea18d284ac6d10bea3d143739094a10b2dcc3f28b6ca0af0a6c4934f459156229c7a286b09e8f41e436a86d720ad3c0e36888a70f921b4445588a7051217d47a38f03028a00c460a86b51eeb016c8114f03851217d436886310c6a19c42c784cf00621254781492d95a642145ad8ab9125a2d641ad8c5120e2443c5a28b271572442c5a9835b0bc20bac4338a61192a184425087c918ca3dd43a050a58bc2219c5308a5f192a26ec64586110d221a3445e88b901f615b42d090a4a21f2ae41ad86b921460e54535890f221d442e1ad85e105d6071c4328a61192a346c4de9103062e1c5438b807f00ee23dc48c91058d76419a7a7c7f90eb524b68428b27168a178455c8b5b125a41c41ca910b1e9e2d4c8728a9d00fa44144c98d1b193e26cc30986b9221d44161759104a21b26945454f4f9572442c1758395221a262c4c98d1b1266327c4d9871316aa443c35c8dfd153a19bc43c8d29071e3d3a887d0791156229c58083c50f863ce2886c1c722160bac18b8a4f00fa2c048358a9ca2170d441ac88790cde2a72865d0cb117244263b38779220f2d543f28b56a20b0c541e28c64a2070d6c86bc2eb21ad440618b860d90aa18343964e0f837a070c70750ff8cbe197427f84fb0e1e00ec10650fd8bc6179447b506b8cde41aa87dc0b901d143963378d98a10b24b483890e516b62ae45a98ad321f62d641ad886514c2346c5279084a1f70bac55c8b5d072a199c43c835120fe2c0420e8a4f078e262c68d899f191626cc1ce88bb1e72091c3f187c30f4543e62f788fc9a0710741b08d02a1ef1cb487acb910af62eda879c7bd005228ea276c48309d943c682c8864a1df199c43a50ed8be619a4875c0b90cb943a62f689bca1cf07c40f78b92a1cb376c5ad50e38e7e1cec870c28703c5437e6ef85d4a1bb0b2422850db86ea436605c8348a1af0f3c86ac1c30625434e10f821d033207da6edc7c91bb6433e79888a6a17f0b244134f4f96020f1c79c4ddb8fbe22a4142827b0e821e8c3d384c30b6e376a496cf4f125a2d6c5ae907120a642fc86750d197ea297a867cb5910c6297c64588b90fc61f243d088a7219b22a460a90c4a17f2d7459b905320e242fc86350cb917a107463a8b00a19312840dd873ea18f1f2445388a90e761634862c1490dbd430e43b837d0cf542fe3bf87670ef242fc5928b1316962d242ef8eb2a183317c45c50bf8efe1d9c3bc85e716ae2d5485dceb3162924b67a7892d21762d6a85ec90f151542ee5ae8ad320a641c41ca8ab920fe2c0420e83c706a622f45428a8b131e243c7808f39037642e63e990b78ef21cf285ac2c906a61142859ca83117142ae2dd8502a11b1d9c3ad492d9e9e2d6c569871f20a641c417590ab16f22b145a18b5106b6179c4338a6114be346c4de8d810c7a18fc247908d078e380418a81bb037a0114480892d0f92138c3a084c9164142ae829907121562b0469b9094a16319cc29f50aba0a642ac5428909215f428c5ac50ad8bee130c24f50aba0e222f420e9084a15326f46d64f4f9e9e2d4a843c2bf104d3d3e3848395210e3d3a853c425214b108c5dc50a386b6219a850ca4f17b636da843d053210d427e3b68876a13b21e41bb837d1525421e8389086a13719d46cc509981460d2284bc0fd1755425645e841d20fe2aba849c8f9127e02aa848c67520d5423e49c891ca11b41fc586508b8ce242263b98874a10f2d745ad8ab915a633ec842d07f1601420e1bb887910ee19c458a84e30eda2d5283fd0790db61b6482bcba51fa332a44544f4f9fa2105c82b8aeb1e9e222c5a38ab715a22d3c0e39083169a0d6c65b83c720fd420e77d9061856e416e4088f1a9e9f41845a9905b15662c945918acd165e179c175835b10ce29844de8f4f1199416e59b85df15722d64569835b05d6219c53089bd20b62332830d06116a5420625b80071389271e24785970c26184403b850f0ae6271a830d06115662c945918acd1662179c1758efb1e9e24cc4c58a4f086e2bea7a7c7131e9d41868308b36a0ff10dc57f507d8cee3662830c5df16b62ae45698efb05d6416c42d8995149e10dc580505b8e26) (ReplayFast.packedGroup 6 0xf4c1758e9110ce298452f89a119160e7c34288bc89132d141ca9019084a108c20e8b0123420ddc2448b2718ea21e4333867120a62cdc58a85e723462d4c6718a6d16ae262c8418bf4a3471d9c8658b55150a27e627189f889132c0417583d30d7a3a4453b898f062a29b403e8b5309122a728d0cb5918a22d6473d83d321ae2d648888b45084610941ca90091d2215f43618bb712422e4451c86ef0f761fac68c519f8be618ca8cec14301dd466e6c788bca333154401489da849309245ae519782ae01340805195852608728c9c15d02a603428c7c15918f134b614c824a849309243418395125a406455c8b271a5a249c1ad835306b22d648c78b00924f0bac1e9918716b231cc53b8a71131e267c6458315073e22ec45e8d0b024a011c74a815b124d31ce17583d31d2222542be8c73231a04a4099839f23230c544c789a29a5b2c9c20e8b011a5a0d6c1ac8b59231f424454e4d2d883a2c042118425164e0bac8c38b5906ee31d443c90910cce19c454e8b37162a004c4c68a7714e2263c4e88c8b21ae29b47d18b5321961d9c3bc86f316aa2d5c5c884e3176e171c28d498d85d60f4c74888950afa26348c6812f02663e8c69680d2a31b1b24506c903141926360e190d704da263410f51879cf60f4c1758e91112a461c8c5c1332313314418a51878afa1b24507887d005131ce1758c72a11f423c0414265833609941254cc38cd2330a028c6430c7a01440555185971a22528c1c0450bd618fa8c0c77918e945fe0e18318998702e41a48cc305fe0c043168493001d45f60de824aa2f70ddc7fc51798cce19d454c517789921d0a8bacb2f0bea18c28b9c4c90c5945c678090d7037a2eaa8b7c5eb009a18fa8b4c4c30c5931e617590d7062a240c0238955020121f6628910284932d74175892d07a60e5480c887d15724594124803322d20d4c1ac8b01153a41ac59b85df0dea31e445e516985d60f4c8b488bd150a2a0c4c78d85199a268418a8e91073e01f43058157153a18fc8728b36a2d30bac1e9815b0dea0e7c59b89a3131e0c5403e909da1ca2a72124d16515721a0c17583d322d20a3484e835106a60d645808a9d22de22ec5418ccd13423a4444a839f073a1b1436387ab048e09244818baf12aa1e8c08087a7008616dc00782ff1e4a01028b7c7ed0fe22d5c84f8b54a13b0bac1e98e95213a22ea74ac2eb07a61fb43f8829b16ae2d541ce876d134626944c78a7d1e0229b444a81bb1d2a2d4a8b4d16515721a0c17583d322d20d4c1ac8b01153a41ac59b85df22de31e65428a8312ae33344d08e91112a0e7436286c70352099c63c516fa2d20d4c58083d31176342c48f8039124a25544bf916d1d22225436286c712321ee45a9910918e945b61758a7714e2263c4ab899f073e0e740d4824b0046070c080916b80ee0c628b4c2eb07a6459c685909d950a2a0c4c78ccd1342448486b8e91073e1b1484e894f1231459e17583d3123e24944aa91671d22225436286c7123231ce86b826718e6262a8b3c2eb14ee29c44c7899f213a0e7a8b2cab905d60f4c5ac835b1ffe298452f8ccd1342322c44a839d11761eac8afc2471db544de03f8318a13b0bac890831500ee0402837c3190c2606f48a74bff8bca2ffa43ec395125a40642128423083a457c55c8b0120de0d6454e906b10f924fe347893090fb2cdc2ef8a9d16020ddc17583d3072a40642448b53038e21f436286c7213a29dc4c78d8512ae0c6438b871500ee23e449f8b9101561bcc31f509d966e22543dc87ad12322d5c4928a9d1602427463a86770eda2c545aa84df22c121f60e382eb1d2229dc51189ed12ae44dc3898b1516aa19dc3b9887ca0df2c041bb8ab90c0e0bac1e99165153a01f418a898b1326265464f8a7d1d22225436286c70f5641bc31c85df12661854250872116a61cec43c877f0cf541be1e982eb062a264c4a58b0106ee2cdc8378b5319c61ee45ab8bb712b606146e38b151bae1e1443e506f96020ddc7fc8c75162a1de46e38b57030a1ed4837516595720f4c2448b5314da262c4ca8d81191629f474888950d8a1b1c3dc8919124a41ac59b85df19ff1bcc67f51638b4a18f2244c3d32252439463a8b15166e44243bc87670bbe2d5c5aa84e309121b143639161124a24643da82c51ead45863798d871aad12262ef82eb1d2229dc4f68d85145a255c71486110c7a1d4424480770de6439a8afcab9084610943418b5906b6219c8aec35b05d60f4c5308ccd1a362684748889522063c0489083150afa06f403b8919129e25e4080915b84960e8a253c925094e2e42496c92d15a53dd636888a7115617d47ba8f44a2b32b643f28ad6a2af01ec06951558ef241ea8a9c8ab11521f7c5e050b98ede34c2253c919094e23e2687c267074526de38b871511f124b6496839516ba2d6c55c8889136e2c9c2fa86d11e063d145ac86e706b6329c68749b796ba222455c8683072a3d1c580841d078e0d4c4db9131149e3c045a981bb22a622ec545890f21723ce28a9d10922a31f2439e513186a60f1c20e888905d6262c4c98d1b133e322c64f89b3073e0e7445d88bd08a611440ad829b0b4e048c1618925172224144ac891912a2285c0c181010dee01f42f58e290af218524dbcab91e8e2c041a98b59194e2ae45ae8f4716022d64444841d06a60f1c8888b53072a)) (q (ReplayFast.packedGroup 6 0x281c3d35075940e1cf26e3c603145f0c0442f454f8eca1f4c39e44ed8cd20dd405c91a308ca03b20d2cbb712322e4447b87eb0a9e16a2055c24901562d6c55c81a50dce13b454e8a2f21da414a517c6e7237a2d6a276c6e709da414c37384ed168a1bac37886ef16b241d45aa835b10ca298468d8e052206268468b888905d628bc45d8c8f0fc643dc5ab8b5311ce1f4c58087a3078e091c1ce4a2f94c2346c7028a69129617cc06286e711120bac211841d116e24a448f89411396257c0c280ad162a28bc3328b530cba45cc26480bf0db6026c31940ad8026371c068806f015941d62f9885f06020bfc00784ff0cc603041a190058ec63b264068e11901e0102276c0c516b217d436886ad0d6242943188635094212547508a6114ce345c4e984ed16a6132458a867f0026146426b8a038cc602fc38ece73001d13b61ad9111212a0f1470841a596b22ae41ad888905d609241ca88bd1172105c2128423083a1f8c58088e716ae1fac3f28865219624a45aa8a6114ce297c4e5890b13a636040d28a9d06ea40148d18b45166e179c27689bc8adf1a442b7869689db109421189291396250486580510c7e135c24790750eb613ac000850d0e3a1c7c3cb41a596b22ae468d910316aa239c5ab835b05d60e540628e0514062edc8de8b45034a18e474e8b150026171c28d84ed222506965ac835b166e179c31e863f137a123c89984eb037a069476451bf85d6346c4dd83190106000c07e85510d2d40162fa86d1235246f442f830105fe401400751bd8bea1b448ddc85f0d5a3c7e18082ff14cb159c0074a0391ce299438485f310be0c0417f8a03001d29962fa86d110be0c0417f800f0ace404c3d48a0b0d6a097c852820b1e3e29928d8c0130a31469e85286b4a00b40c42b3871118a705c435a4a03a06213fc387875b0ec600ec0ba816b066a401462984750f2e228450151a38cd2468a8bec91f12bd44f61058762a267029447c85e9137a123c31e510b840a0d1a852c13900b6026a687c2eb079e0b1486b8991131629344cf8d0f10453e8665488ae9c1f2e94457487d85d63e82253d17d074502ae44482eb04922d6c55c8b59164e0d6c25388bd1172105c2128423083a2c044738b5710ca1fac3f28a6114be432c68d8d81220644845db856b195202ac03e8317038e21f47078b5281572ae468d910306b644845db8b5511120bac54e8375015646a45a286bb214902ae4948941192a2cdc2ef863d0c7e26f424780ab227a000438e44a795720d6c59382eb0492129c03e91a72146298468d8315062e0f141e381c716022d4c4738b5710fa383e35c91b890fb071c5a990a314ce29345308c9506b637cc71486191c1e2cdc2bd8573095a208458a87e30fca46dc5aa44a7964e2ae444482eb0492129c5a286ef0de2442c5a991a710fa428c8d88a610d761a144d08bb721962e4489988baa36f1da469851b3882e107458083751b5f02e46d790eaa363178455c835b1112428c5308c951a3626ec30884a10f921d040dd8a071e021e9c3d1854b0fc61a541cb88ba894f2a7455c835b164e22241758683234e21f485184a714c2299c35c8d171a36268452691b11176342c82b83c523722d4c0e3831700ee182c30789bd0e621c5c38a857d1755415e1758315073e0e7403b815b20ad46c635c86e7083a2c044738b5714261bcc59b85fb0d5a46cc3584a13a19646dc2ba8bb6894f1a0c54e86e715720d6c593888905d6469c43e90a3225e29845338a5f13421a3c6c091bb1602239c5ab91bd1176342c3f187ed094e056c37a83a5166e091c2fd87a90f4646c444f8f870d61129e4d08c95094e2e4448f89511426040437b83a50bbe06a44de51bd8d062a7420b88b706ea46f437985a3166e02e48d4834d1aef35dc5aa51bd8846109464a8889219641d42538929123e2edc00289cb14261bdc2ef8641137a184438d84ad09d546ee8518a611342346c64a835b225e21f48d3888905d610741e38e011176342c1ce839f037a0a6c0ad84a6a3731f244574fa187a23e828dbc8b7219620848dac57d176d46ce7c391b18bf602e432e86630cda12642d980210a0a02e41ba80e508ca46a28d7c1bd062d46b63e487409c0b0bac1e88e04a357299c3478750a35317ec05c8349069a3d24180820b001e451427f8cbca34f0d6c4338bdb224121f61ad887c8493092456951a587aa2254133839ca10f1fb484350cb884a108c5c850838f722802496c08f029512262bf85d484932d7455c848904920e54496901906b60d648658b4516b22a7484d9083164e22f435e8d8f1d21432e244835906b609241758395125a40642128423168a2d6454e909b21062c9c35e85e11d2229dc53889571372322c34686911172168407e8b91136e432c5a951a38be602e41a6834905fe0c0487fd0ff001d420e872905289132ae412482eb125a0f4c1ca9019168a1224841898b132a267c6458a7d073e22f43428e90a10712245fa9083164e0bac1e9839520323c0486b831514da06ec0de806d16a642745388c8b117622f488490ef20a542765a282eb07a60e5480c90091d221eac2be86b90d8624747859053166e22f42f38a851506255c4d0839f0e7a03f43b388fd0e322d52841cb4505d60f4c1ca90190d7a3a4453b8a71131e322c18a88bd00fa42748294bf5968a0e5480c8b591cf6) (ReplayFast.packedGroup 6 0xbac45e8cfb150a2a0c5a9898f199a0c5462490d718e601b40dd81bd0d064272039c249015623ec5ad83d31572222417588ef16ae01cc0568b27042a22f468588bb0fda136454e838f0a2e29dc538898f133e0e7c0ad8b9122da1a0c2f0905312ae19bc2768b53221221ea28bc7e307a6222444a87ab0f5a2d4c3d1910920e913661e982eb06b2476c4c58995133e29f41cf8e9102b61af48b34215964e0f4c1758a851506263c66689a11d2222541cf839d234a1af436286c70f561eb41238b45120624845a9895512fe2ebc3d3855f23c206ec18c80770c1604044ab8033035306a412540ad87a6222417580ad0dce145c1a88359153a19d410a90ed10f6414c59b86f509b229dc5388a23131e267c645839f073a22ec3f6910917222d4c4bd81c70f5a3ffc4db872a89b30f4c74888950d72136228bc0ad0c0e0f4c4448ce3124e2d4c34190530cce084c7488a71191622ec8848d6084270bac35c86851e160e7c0369190834b263c18a40ad8c0e0f4c44482eb117a2a14541898f199a26847488895234a0e7c1ce87ab0f661eb4094918d123a24840148b53123203f4343893912fe276c4ab81a9049623dc01b871916aa1d9c39e81bb18920d648df4073849202ac47d88ef089a2d5c5ad8ab906ee01cc59381a50dce22dc0568a9d042629dc53c8a4d042a16a44c78517166d16a633791b28a2f2c9c28b90cb13da0f4c44482eb0bbe255c2768b53094e475459385df21960bac58a906f0c2201fc25690a68a2f1b1436391d5214d085637386ef0de62d148a58b3684271b9c1e988891d22225435e86c50d8e1ed45a290a722961bcc59b40ad884a0f4c44482eb06b2476c6718993132a2d4c4a58a7d1d22225436286c70f6a247448190a71282257c3798185166e3fe40568b14834b2c9c0558423084a105c12488fb16b60f4c55c888905d606948ed8a9d042629dc5388c8b11721f8c3f587e5219624a45aa8941042a2cdc8e280b9235219bc0108349069a3d24075885d00ba43fa10acd85164e476c2ef8957042a2d4c276c1c722d626da10ad1d12119084e17583d315722c9c0d291db153a108c21288891d22225435e86c50d8e1ed43d6891d214e2d4c4a087eb11722a145418a871b0a26845268213094e008458a85c509da209c59b8215017219bc18c806d01d513b626f8050894f19dc50a4213924225fc1e982eb094d06961e98889131626546458a7d11723a4444a87eb0d8a1b1c3da90a680e7092405588fb11de0ddc2118b5716b60f4c55c888905d6069437388b71dca13b47488a7714f229c4511898f13a228b4526899f0a2e2a7433a91b310f6414c59b91d50d061bcc865807304262d4c0e387ad212a39bc18c421392f60bac50c8767162a2d54271874b0ea21c6438d821311f2092c18c8047074501ce8ea842507a60bac671831518922d4c0de8a190ece2c545aa85a909c61d2c3a880730e32439a28bc8b707a60bac1ac8fa319c60c5486b8b5300da286458a80130a2e429c2e387b31041145e37985a30b322cdc28b86671cd116a621184251112446a276cee5116e1b9c1e9888905d61ae42768a9d0cea46cc318905300da136444a8f5714ee263c18a8215063113663d684d916a513b645b888906b2338c5a98a19162a13b437786850d861b048658d0f176d13b60098359116e181c44482eb131a29dc53c898f149a3e8c86b918d1426170c2be8820834b02ac303824911f623bc1bb842316ae2d6c1e98ab911120bac4e78a8515062a1c4c78ccd13423a4444a86b90f661ed43d68b531432008458a81a5153a19d443d91090ece2d5426c8b4509da1b0c59b90a71232137c2e284e112f216a438d868922b513662fa86310c5a217c04582ff201d0696211842507a60bac1ac91871f46312418a90cb231a24740de806f0b8a23f426c81a4939f105c1e98ab911120bac45c87eb0fca432c5aa89d714aa2c544e78a9d0cea21ec8848b53038e1eb444a8a7714e2288c4c789b9212a1cac18c84a1094a12bc42a806d0c6e18cc2a886b90bea1a345a249cf9572222445c87e516aa295458a87e306b2004c6718b53221242343ae887b09ae082433390e3166e12842498519001e273c1808d811d320d2247dcab911120bac1ca88e511c62c0420e83c706a63ce44da89b31362263c4d08c8b21ae3c041cf839d117a342c45d81bd02b60a6c47d516d85d629c44cf839d05360e7c53b898f0072247c5c8897f12aa45b42f2914f020206f489b51e18e7a1d043bf84cca3bf351c74851dd8f0a21ea8edc3591bdd463e6a38314a237446c86544a79892463c2534ee58be617d482944e18fde13847728d56a3b3132431951d78bd218f27ffc001008e3ffc12551d5858a1ed441151d394721eea8e8c4d700a1473e33391cd8ece21ea8e5c0eb01da04fc0c851c9871e29428e3c5df0c7947163b98d3094a319dc5284e75817219bc73a51c38cee1dcc8e0c37d10f5468e3d091a1913e1ab25cdc66b1735461e1ac8e0521ae2eda8bfc41d216b0f1c85a5165883a22f28aec5490e7615142c585ad0bad44ce17f800ea15f408c35a4fff85d60f3c8bf4c5398a61ab2055c0ab16b12fd63e0873a815702ac4448ab906b62fd434190af164e3ffc8b28425084645725fac88923422fd2857c60706b622243419186815702ac5428909215e2ae2881c74121ef)))) (q (q (q (ReplayFast.packedGroup 6 0x34364338d0d08a54b1637984df0c7938fe71f8df6a5871dd443d52c1917a342c37b52bf91f2482a95ec3dd17b527c603e89f11bfd4aee3d6889ca31f463c44a52b9a29e2e4268fcd1f0b914ade4df8913002e01f425a52b591ce22a2959c7b7212a15e444952b1808e03fa737c3e31cdd4abe2e38bb8a55b38fc32052ab8da24aa62fa8634934f0fa448189a69b73239c6dc52a78d8a224a1f3c903134e0f9a952c7030d594a8e1f883baa5430fac1dd529f85560b9294ec6e711a94a6e21b88cea5330d745ed529788ae04b422852958ae615d471b5293a522114c097812b1c514a4609a81311c514a3e336865ca51b17846fa528b8382453a944c7e311814a1e1d6825e9d631bcc758528583fe10cc1a6528383920f64189528184b61e8a75bc8891d6d1c866668721112542e63fc90b88e4332544de87210c2149fe0a98bb8a4fb22046f8527b838e38967128864a4f305dc0b883bea4ef1b9c8925275a1fa258c0e55273816e0642938c7150e2e23da937c241048a0a9c173516d838e12c4621831710aa45b2936c66f24d70e4443c52698592499e44087e51ead499642a8614a4c70d541e39234a4c303bc075925f82ce064292ec7c30f41496e3aa834ca4b310c446f88d0a4af1d3c05390e6a4ab12cc2558baaa4a724cc5385251901a40b2927c5b50d6949360b58190a4971ee41ef889ca4931f343e58030a48f0e24922c0970659490e3208ed19da21d3a920c7850a9148fe24d85ad0a1548f627284e7172548ee20384090061311645488a7080e10246224d9b9152229c39e81491b3548e62c78030a46f043435a52358bbe01f44f88614a467124c2855231877a09ec1e1522f9042320c432522d83be1cf2915c3dd06a6071c91152299c72345c52449278b92249c4f0522787c2060422c5225912a224c1f083df0aea442a911ca23131e4886395921f90ae0c4a90ec371189e0d1c02c843f0185486e054888b15d5456e8ad8728a433077c90bc7cd0f960cac1979215828a00c2909c885242302a45754fd78e2e0bb44ab4ba983822ea2743c1ed1d8d28a61f187b91129261e38b82ed1379143e44087ad0e261f944c388bb11720584514850f0e9635f47438a2b145a15e468b8ccd1496310444a8821026a09bc48c8d1f1249143e3f28881130e22ec51488b90e261eb42878a4b1492288c6668c410e52224c44a8579026a09bc9084e6386e20d1a287c8810fca261c45c85a30a1e22ec51481610e261eb4410892513be398c3948c0914f2224c2ba85c89cc7168c2b985c8930f1f9438988810f5a2a145418a87144628b46668a4d18821ca469e8e6311262254411826f033215e41488135176e24844c3896905963ff40e5450f8fca1c4c44087ad0a1e22e45428a87144629347eb87288a1f143c3f2871311021eb45258a49148e288c6668c8b18821ca44498895117609bc2578135145248465db920a8a1f1f9438988810f5a208441185c70a1e1ca450f8c09191629e445d8893112a28a4905813504d62eda514c7e50f5a0a741498d3d1452208a64cc3d30d7a0c5464c86129adb0e046b6520f8e0a205446a520d91be41aa905c5a3241305845c8520784060dec120520580de0bbc18a518191d24602901c6310c6605246774c37a08630da900c01b0a8947fe26280aca3fb1bbc6ab511186b644428fdc7f90eb947e632f85b91ac547de2dd8d62a3eb132c75251f38fa6229a8f8c5e10d2147be02c809aa3db0b7c4244bdb80fa3a845ed83149d631fac26f8eb0a3d73a9c44a51e9833e073271dc5df1c75479e03b88fca3cb0a0417251e38f5a20828e9c57d23a324848e951c58d821b0c85351bf94e226e434650d190ca177c86851b3934a29f287dc37521f546a664f8960a3230b042284def86aa37ba497c5230926133a37bc92f0ded461e24c85b30a0545f65168d8520dd45b664c8614a2d7138c58751678ece31d28adcc09126144e64448423226f1fb445d4cdf8fba337a898c1510309446e2568514a217172401489e4a1ff1a5c34680fd01ee1aec5d543d185d60f4489b50a394c2428a86bc35b06a62c2284ec3c721b941d65278b4689db13b4569506f89c63ffe3a588550c793ea63b6887a9e730f5c44b4e9985fe442a74ac3d51cdf1ed444a4e639a7a1eb47318c40843b0a5414f821c9cd309c444a4d61948a1fca687c7af105131e62fd913898e71c6c0f7874c86870d0c42f4a138f921da483a87a2939f18b44c6c4950b02133a493c9c1176e23ee0e28f4c8d131ac42e2d0a50c69170e2618a408b53290442f45178efe132439f44ed80e62d7226dc4e30a29136648b891c84933ea43a0873d105a1dec5c484cc842f17843084215848e03c41d1421389b6475a0a7c4c9015b17cc332862c815717d4368863080e70bac124888901562ae447d8b5b07a601cc4748b01083a0d4c0568b27029e22f468588bb1d2a13641098a7714e229f44c7899f121e44841cf845302b645f40c1421391120d4c1e98e91112a1af43d59131149e31245a981bb216d053e1a983d305d62a145418a8b131e33344d0890f22423a441cf84530d7a1b140a78c78815b0d4c20e83d311120bac30380ad0dce3b94493868320a6199c75c821309ae3a4453b8a7d131e27444878a4f062a31242288b5300da085c31984a10992146458a40ad8c0e0d4c20e83d31112) (ReplayFast.packedGroup 6 0x52361b88876859b114c22c82930599522e3fd88e1291310c4467548580125212a43c8db1ab152160d68f26a9071c5c0cc872a948b29143fb5481886e4d12705ce0b03e951fe21b8ddc9b7720046dd547d8fe23fec14e9462a8f717d472654798f6e2ee2a3bc00b013551d64728c6aa8e7396c4604f9b9f361842a38c871069151be3b9875aa8db25ac0fb546b8cea3ea2a34c4b31d7d519e136827308b1519613582cca8c71c4c3a6546183d606e2a2fc2f51cc551760d681e4a8b70d84432545985fa3db2a2bc7b1123151565428d852249514e3e188aea8a3091412181ad03d1513e24c8504a89b1f0c4534c198f563062a25c12f08a545f68be8a84a893179c3758df6a88f04546f454458d861b045db500189864002a21c8190f45510645e943f82ba18faa1ec3e128771b1c44b54398d8a12b4308543781e234229bec2c126f950d63da82c7104541ce1a49073069950ce2ef8ebea8631cec3a082370f2950be3d587a0a85b01b4072542b86e250a63b38876a84f1c8425b54258c02217aa11d39508a550861ef87b51f75507e03e831aa83b029c37a863ea8370dcc7a551638b4e458a67fcd81191633fa5f2c60317c950660ec83309aff004c1af8d7ea7b32a1454189ed199a4f643084da38942368aa0bcd4525b9505635e8216a82722141e68894a8230f7c228540f8b32169c410540d8ace1ab2680c86711121074680540b8ed62e02a04c2c908b1501e24b885ea80b25640c1540389624fe2a00c27121e5359619780591e4d2f6e1ae8bdb00fa35929ffc8e71ab14ff61368450a7f70d3c1178348a7f3218c5fe872ca7ef05fc22953f5822a0f029f9c93901014fc605880e49c7f38fc43153ef811619fa9f1c7ad27c61ca29f6ca2d0e954fae4298b9ea7d3045435a53e79cb622ea9f2cd811bed4f8e6048a7911254f8635c8df2a7bf135c7a753dd8da246e28d7c2ed235d4f6e6c08c8b258a1fac42888b8a2d317dc8b453d98942368c44953d78f56211a488c9110c7d4f5604b8630a7a71cb442b8316a7a312643d053cf80724f364b781f4a7971f2c26087a10b76127a9e4c42b278e04e45d053c786d60cb29e2c2e110894e4e3b593929eef0fdc7bb53c386964bdc1a453c1801602729dfc25d0f4d4ed6197832b028a4ed29dec2f706564eee1f983f500614ee617c93b7865e0cac39e873f028a163c9dac289006129164828a44a26f0a4c89b53b39126225c3d983d71231495e6238d811ffe18f432187ef10aa17a42f592569fff311c6c08ffea7631c8c3dd53ad8be64eb29d7c6030dfe044435853ad8cce18b287cc591029200c22f6c5ed21f14eae17b9244a75326ec443868d23e222f42d08159008e0494150891f12522e444aa88fd136e03fc17889bca74f0fe445450658d2e1a340ac812920c94e9645588a707f6352a9d1c5e117154e865d2840911554e7e100875c9c271edc709539d8e0e4e6e21d88d0a733236c40b8439119d4e5e47382e110994e5645d8d0b26020a545c853938ee21f829c7c75d271e1d6a9c8c76f0ff23d3c3ae938f89e64e36104800ea7171c8c90f524f8bea493c6f4538980ca405a9c3c85d068e0d2c0b980c2a47f152491f8544a70b017c04f5383828a026a9c0c5331bb14dfe197805f1e4d4df61638bb8a67f072499f51d78906475a9bdc149027a0efa9bcc58f099d4dde44386eb11714dd636d8fb0a6e716042b4528784f64a1a9b8c28105cd4dbe09d8116a6db09e412f536b89623afa9b4c401028622aa9b3c143031d4d9609e8118a41316649045363865a0cc41c381e4a6c30db40f2535f8dea1084460535b87ba22725d4c4b309562ea2495cc6109ca154c49553558e264d5c9aa935926b54d7632085a30c7d4d566208a0126a94d6e8738b91043209b45db535983e244d43a65357838a4d560df8baaa6a70dcc2158ff0a6a307041768316a69f10dc9a6c373069936766ce8614a2db01f48b6534b81820d229a4c78710fd477e8ef8c48a68f203c94053459016233a9a1c8d9119d4d0644a884f0e554cfe51483e3196d4cf60b680c2a2db12c464d916ca6770f640e4831aa6731bfc32e533781460d3a99ac0a70dda4492999c2c3038a086298dc01326354cc61e382eb19214cbe37888bca65b03041a7532b87ca01e418d5329916613b2993c6f31aad4c9615a88cea59b083415a92cca6471af475f532188f211d442088eaa63b179c98e531f886a030a8b6c1c722da215c62144a5894a1c543964d938146364a98ec6eb0c7d4c6e26e8518a63310845dc5317910e1bac45e531591b22342989c167031d4c4646f8876a61f239443b52078eea481a986c5df13794c2e38c93098e3623f2983c6ad260b16f43d0530390221c0446a530182a6055445e52ff85520b9a97ec8d5105a234297dc375017233ca97cc90f13e54bde159820ca5eb0b241ee8f56a5e70dc419752f188a22254977cccd13654bb64428894a5d70bbc4de52e991c24a6a973c29d05221142972c5970b954b8e2518baaa4cb12c49328dfaa5c30fdc19852df8d7a220c44b52dd8bc21af430950d587b2435296dc26908a14b663fd88f2a33f19a48cf52d78ee21d7296ac25b07854b4e4b381cca5a3168c3a552cf936633346f852cd855a1e8a965c25b0f514b2612d84430785466e44086bd0dd6466c93e52c787ba114288fc3db223d)) (q (ReplayFast.packedGroup 6 0x222c5308a5f199a322c89c9445238a1fac37788b8a38b109474a888b238a24949d9544594be322c89c8a61199a3a5444588bd1a161bc44928b91288a4ecaaf0c01d0a81577e12c8040abbb236c83f55db8e162352aecc3572baf314470055d590ba07542038330aba71d8c3ae87690a05574640b88ceab9b08240fd8794ab83573420384092b81573642e83312b9a188466f88aeab9f0f040b78118ab9b217404c8330ab970fbc1f68030ab931da46c455c78e82132c30f95c597b222baae1c8ab114e0fec66f55c18062337c81d55bb91b256ec6f383f91e6156fe1e1816d069d56f62f98b36ab7723649d255b988560d1aadbcab506c22bf29fec27327f94b6e13792daab6b0464018816f07f209441dd55b38ffa56c63ff8040ab5f022ca4d55ad84e60f9aad5c3c107764d960b79364ab53177c5c555a786260c5c39681310af62472ad2c1c9188209cc18955a38ede200cad0c4f70ec1394e1bc8e52ab3f1f0c3d2559d8da61b3c018559b90ba17dc2fc832f03a2003aaccc0970282050c922885d0c61565e1758357171556561e1813b0231564e1bc90d8ab231c0c020558f91f22edc17690d4ab1b077c916873f0b1e4ed2ac5cca7262d5626142958782921042ac2c289050e0ccaac1c09307024052ac0c7730a8614fc33b801caa7f233c4668d3502ee54faabfcba50f4553ae1a5875f29d61d72abec5b72af717ec35b8c810d5a55de09e950a9f6f05dc7db54738fca51cc69e55758d9e1ad2ab9cbdf2acf559c5bd888316a1559e4408887169d4d865b9888116e940be9d095750f9222945d287d1027a051c81782f72ace0f04198825d26c140beab993a12ad6415457b9575174a1b6c0a388a50b2240bc00682f90e1a0cc430281af29e215a43d4881300821124abb502faae64e84ab5905515ee53ccab993a12ad6415457b957b119e23340bb902f008155eeab993a12aea2e94ab5905515ee051c45288111016010422488d102ea0bd41a78331065a088c1065575a74222a4203923b07ee160caba95798f4e1e84158825eaaeb55d4ab988a907ee4e84ab5905515ee48ec2c184071e621e9c3d082b110220104abbc8d10e1a1c1c3025575aae622a41fb93a12ad6415457b923b0b0641843d05573a74255ac4458b44aae305d4675556f8ff640caab6c2af04bd55ae36a86d72ad348ec7d853a1a742229aab3c3f71f6222acab2c1470659558e4728f46aac309cc5db555f8fa63d4c6cd5173899245cc39d873f201a16449a4c287006103d61c688e9269101d62d984990ad1015e5db88f900ea03d402b4c598eee3162aaec0bf069d556e0e99038aab30c0c00755578016030aaaac81711a9542e0b6950aaaa706ec14555518e2637eaaa1c1772a85553e3b2875caa9b1af477b554b89621452aa4c7690eb9551e08683c0aa8b13d432d54e58f125392aa1c16f0d615506224953f888e0102a9ec5c7095e1452958c6950d1a056c958553b900e2332a9cc247051554de0f69462aa6b05cc035553387223f3aa98c5ab091154be2ef8eeeaa5b02bc007552b89da2b1aa94c27705c5549e0ff8ddc80a7014c07f55259d6e363ca09552383fa0902a90c20b0eb9069e0d3824aaa3f504ca8ecd8f22c9546e2b385029afb138c6be5519a4a6224aa8bcaed038e2ab2a8ac6b70d5a04f408b551380561b92a88caf10f5a2bb2a87c893110a2b1c9ad8ae0aa1b01f4a5a550b80c2045aa84c8d129d62332a83c7130e51541659386bd1689540e2d5857f0bad540620786b70d5a53fe09e858d0dc953f60ff8346a9f706440c9813f003603aaa7cc37b078606cc10654f7848e1ea2a7ac17529c542765278d23213953ce22394eea9e31c1440888cca9df204c46754ed8a8a151c2c384d2a9d705cc61754e996722bf459e8ab507ba1eb41a98c90a9cf006c12254e58036090aa71c2b5008143fe44590fe938f21544e3500b841e4ca264cc5e1193101ce18380728dc30c0480546dd8dba00b437050ff8bc243faa70c20f09d933ee4448cfa99330bac64c51a5910a4692124c7c1049101ce4598072a79715549e552bd86c64af290ec2fd243949ee1ad927aa09f17dc827516591124592998c353266143561a990d4a3eb1f548fa4e95910a3a52661c5f3198540c62de9030a9572214a5551fd910e47f2a6fc80b0ec54a161b9928497af0bf45eb41a984ce06a28a6c2ad2299513e2d9944ea50f06dc943536d835e4db2a6ec5450b5a1522a6dc35319c536266c48040a67b018499e54d986fa129aa6bc3f1115524460518910a9ab0bd41b58437068d534e99b8640a9a300240ec8f26a99f125c2f984cca99b0c0c42f54cb8be6217a95ac4012569532664a8e36a98f01bc18b4cb786ae0f7465b8df0a98b004c1af821ea98712742b454c185fa11041a354bf85ea02e41b7834aa97b002404d54bb85ea3c9c6b28009278552e60058116a96f1de462e54b5910a0f4c8c754b38f02529aa58c097295f0e1419754ad86da0caaa55c3d3112952a61bf832aa94f19d4a52c39110f5528e137826b0431528646f8874a123237c848549f893240b2a4ec1af03c9349e6938540a93719cc318549980da0ccaa4bc0970c69525612e87a2a3d70f148f54c818bf632029a0c3dd038e48ac53b8c8526813e6e64a8d171f35524e0fd8346a9230e1433980971f9d523e68b8d1b2441) (ReplayFast.packedGroup 6 0xc0c159825703715c6e2228040ade35bc4823c6af2e365c7c3b487830efe1decb90804102ee5c84020816f0d622174aa088190f4606cc0b98417086a0d2c4788351114e2d74b949727150a2a2c484890f10d62dc45608af316122ddc1649046ae5340644448af4ae4f441c45d57258fca2d52b91caf315ca4a645485721856e0abc3d1571f8d5e0034269840f2e3a00b400481170d66550435a85fb0e215c6e00684d1099a1cdc01685812e365c760bb816f0d655c6e00480411a56045c15786b510ba06e2b8cd70b09da2bdc5768aef0a1e2bc2b8bc2ff2e2202640ea8030ae2b04e408b46af8d5e5c4e2fa8e72ae1713b457a4e1796862dbc70b8b20ae1314cc3184d6985d635a2357c5650d5d36766ce8862ae0f03ac076813f01415c1659685df1679589621b9624ade717ec32d46afae0e1cdcb79803d001a0024357970523c11abeb799707007a00fcb84844b082e5c2c98286aeae2330e4b87c36b06555c3657385df15c91abe7ea82ff0e6e00fc01e800d0012128435786b3022e00b40158139027604dc26683310a4614c43c185bf05ca1f8c45788eb16ba11fc5aa835106ea5c345bb8af516e62224647570da0322d5c45d8c8f150a2cbc59f8adb154a27b467646af801a00242fd86af022e00b426685330a46196ab85c03d2de65c1c00680090ef61334016802f022e1acc2de96deae135bcc01e800d00121c04b818117005a13342918531102216fab83d6f3007a103c004800d09a65c160168117260a1acab81c7010d655c061c09244adff218c5b556fd85c623b442456fb86560cc41b7809cadf30e1caf456f7870e0caab7acb6909c62c6ab79c565277d5bc620793beaddf22bc45383f111e15bb60fd81b8add70cac198838501395ba65ce8b00adcf0fec01856e58b0e1332b71c57523195b863d58892adbf00c4b6ec55f20655b6e17b87a30f8a3eccaa3d3bb2a8d5b660b9816d07855b5e5b686bd16915b56016802f08255b4e0778ff500415b460e38353043531c66389462a81b1804a0656cf83be0dfc19956cd886611f2b65c4070fb622a2970c2f725c15b26b0f8330ad8f18d40369188ad8b1b443e488a6ad87212442182a504ee1df417156c19c6e18442f08b34ad7f12e42a1857f093d5af60188c392c21548e0e89522ad770d5c73d8b9ead731df4ac656b785e624cab5ac5ff017a198ab59c80b1a615ac63b596af83a630c2b56c6692d4a025c318858d1e6248ecb55c1db06655aa6ade866927a95a9e4d68428ad4b025c8cf50978ed61d7207bc0f7212d43761b090dcad4704ec08d56a191b25792b4fc0b107255a760148a3b0f7d5a6e05a8392ad2f371c007564bac9659de382953f1192231482587070e0a5a5c105967705fe59d2b3bc20b069e59dc32c9036ad2f0c04020820b2ab954fe405953eac975a6cb259696ad37597cb4d8447089244fab4dd65f060223543ac955cac97592c46a95552cf23d24b3d9623001d592e2238449118e592c89f800f2d065a661a28762ad2f34d4aa088d098db31b4455840519bd5a5605c837506994d0e4049342aa8b1994aa2569393120b32b48c1ff069d5a3e319900d01355a3605c90ed06f25a2e826968983fe0d32b43c77709e62e02b42c3792cfd5a0e02084fb2c455a0622480bb069d568640a95a0acff1124b3ec0b506994b5e40092d6a31f01f48c7567b89fe003ab3cc0c12c4d59de996955d2c4e59d6b36800ea65b112499656738a0259c621e843f008159be21a8433227d59b627f8762acd70dccb07566988560ef2b33cca911615996a75941aacc70aa442456618b7a05dc61151578302455ab2fc0bf0bfe198ab2ec4352cb710cc02056599006595e4028040acab212c421828305c5594e4b3891caca3159cabc564f85ea0db47a5564d85923d5ab25c209008220547f05649841644fc33156478aaa16fc2c3849eac8b0ffc0c7564391e62342b20c977073e1ae489d52e58a324b9428e563fab7a18c2b1ec243048209fc173563b90222352b1cc2f506da53f2b1bcf27013a58d601581e49a270d94009886b1a26033a633c3650026319ab19c75d2c63082c6c4562f84fe0b92b16c1d9065d58ae6678976ac53082c2238346ac4f205440b8040ac4b23cc4665623a09a17f4331562181ca04dc0c8561f85f60be4007561d854e0b92b0dc59111ca586c23d847702860e3c018827d1ed60efab0dc591050600c49bd82a50f860b92b0cc38d08ee11e416d81430061446e94a911aac2f0dd467956158876233a956c5df255a218ab09cf19119e201c020561181260cb2b07c2030695583635e8694ac172104419828aa4733c2c9d68145247146d68da86b0a58f17d46f491b58d5a04345e1426d87ba22044da8a77150a4b1c2298ffd1be209b49ca812f236958263d4960794164532b02c603001d365e6ca8d970cee1e42691c4511a460c4a788c8e91e21580e1be837b003958063338eb8abff0fe47d755fd8f1619c4afdc37b10f557e61b682f5276957de9c381fb001d57966f395e52be557d633887851df157ce45488a70db248ea9a7c203269e02d45c08c2d1a7157c605a8178a61f1dcc98755ef83a61cfaaf6c7cb0ece42343ae807503661ea2af5c5810f4d57a60e8832aabcf22ac45395e58fb248ea674ca4f0e2633a2855c75d21561d7aaf1c8e520fd51160ec8740a38b))) (q (q (ReplayFast.packedGroup 6 0x60be016972f2df5411e04c8091187200c4823800eb03313b45798aed155a545c5638aef06b66062c16d10d073960ae57b8b7b15be4064c14c3d30745609e32f982580b2003ac11d5df0f45608617d806ab03f094c3d3581d820e0444c07581b82da04441a781b3001d5a7e1a783472d3e003ac0cc86517fa31f2c07d80f0061605e35698030d6960564c687930ff21e82c09c7fb25fa1c0c34d9051008160463588b7d00b6603e893800eb01b5cdc198580b8122003ac04c40f00821e9435a82ad2a160d3ac03c85d069e0d1c1b79388b00b0d1c00782050081600e0b897369187396c46158018df61bfc37080411d32003abffcaed083a2c0abfec98d099e163435657fbaa164feabfccaf5083a2c2abfbc1c715b95fd63688dd2afe70b6442457f185ae07fc15c57dd87060cb21d3d7dd074d5fbe2b296709acf359c00757edafb201028a1d1432c015f7617b97dcafd71de43c284ceafd30abc154828a8d5f09543d345318a625dac35757e78b7e0102bf2c77d0f12133abf1cbd510bd5f862fa8edcafbf159402057dd8606079abedd74107815f6638088111fa55f5e3fd87a2af971bf4b79578585ee5e12357c6af2f9614c2bead72104aa5f363d187a70aca2062be5cedd0c061a7cbdfd3bf001d5eb60b98040af032f041fc9152874f0ecc1d3828a91971bf4bdf45318d5e163429887372e425e04be588caaf030034bc0971e9197232c29887370d5e163425093812f5a17d434c97cd1bb15eb635788cb2e425f54bd6817714ba16f48a18710afab1abc9c088cb0a625c8435c84a11bb2148c3b487830ef65f3cb7997d39c9a5e8abe7c69b0f4216f440c53818c4a4e02bd6c8cb0a621abcbe7862b2b3a5c84bd68fe5145d5f462768aeaaf9f1cdc2c684a11bb24e04be6c5230f061decbe0c6b92de6416ebd182f52e225ecc47897c091971abc465905aaf975f0c8f057a9910a5e9cbd48e90af934bbc44b48cb8d36232c3d057c795e63a4456d57c586560ccc17d809caf8717d42d44cd199a2218a82dc6af20b65c7e300971ea0b75c8435785a90d3e416c3d057c1aad61b92bdbc85f0e1a5edab8fc00b0ace5c7abdfcdd92702148cb794dcd91ca3732bdecb310bbe2d02bddc6e52f73587cbd957b785f6003abc4c9ed12125e22bdacb3128662d02bd9c14702920cc2bd8c36d1b4d5ebe61c96ce89b72c5426d8b54af475d84bcdc4ed2e1b2b94b868ebeae230bd4b8857878372003abc1cae5166601cc566576f91b637324f5c9eb1c6d598e1b78da6acb70f3457d45318d5e14c434d976f02ee596cace979b2cc52fb60bb8becaeff22149f1566382ee3f94b3190310e21598e3809540acb7374c006977e8a631abc2c6892f2ef614cc29b85312f0617d4369862b0da2567425d97a32cb65eb4bd7878b0ee6598c15b978708963f942b28a4106ee4bdc35b950b06955ebe4759663056e112c0208fd50aca1e3c35b82db06e6542c0758f6b08fe5e8613d87a69fcb094c7f28040acc75c84bd0565bab3a1b442fa87852cb61ffc3fe9663086a0102ba8c2f52ea1598eb3197ad9ce65eaab2dcfd3224e5eacb2d9662af5705cc0b7800f060201aabd1c6af2ef614c42c6892f2f455ea68d9839caf4f0f4c1e68ac8af4b01ac00757a38892111c5de97a19fa60102bcfcaed12ee2c0abbdc58d2ef61352bcdc6af2f3605dc34d86fb2f3b5dbc020579b8d5e1634497979b0a665bcabcdc5fb0b1a13544c686d30c4a5e42bcccc390659598e22588ed056e598abcbc8ef1a495e5661c93c6aef717d44c6977b099d5e4e1018762af231984a8586b6af1f2394835578990c62cbc71b8b3eaf07374c300840f2ef7002cb8fd71f0d6d5dd65988b4128662ddab8fc13d02de045a357c6af2f065dd4b90977b09865c7cbc4976d001d5e262fa8de9076a217aaf5d1b907f20fec1d495eb00615deebba97212f061abcbbd81772eda5e24bc6c4bd001d5e26bbd97672f115e169dd8330aeeb5e14b8f97832ef65e34bb686af2eea2634bc4578d887a5e0abc5d40d17ca003abc2d783081e5e14bc4d6610f415e1e3c2877310315e1635983b70f4d5e0eb9086af2ef65e060bb977fa0620102bbec17700815deeb9086af281a5de6bbc800f1fcf180c7f38040aef305bcbbbc00f0c061ac2bb8d7672ee21332bbac4bb001d5dce2fa86ad0d622634b9b9708ae672d8c5bc8b772e662daabb8c02f2af15dbe15b87a0aedb01042da93e8aed70bf4a1253e98c064fa2736c2fb1cd930de17a836b186e0caabb4c5db0b7d5d76bae8af4aecf160424a84ccaecb2bbc3f28af0aec75c441b585811b4e5cdc359576195e62de40398adaaebf2bcc56d82eb073d28be517800eaebb01cc56e575b95ce01cc567575985d60f1c1cf575789da2bdabaac2eb078e4a62ba9c8ed10921e32a8bd517158d5d461b58a58ae9f23a4635574d8cce0dec43c574b817e003aba4c4930a055d1e03080c2ae8b0e14196574383ce0a2aba0c115001d5cfe17a8dbcae7b1c045ef86acae77239c4245739837608f2b9bc05b2e295cd65c69412ae67143c5b857319a6e5c9ab97c02d005e1042b96cb0307ba2b52823c1d505151abe35790472e3e5c84020572b8c9a140ab8fc17702de37a2b78c2c91605411e357800d208e5bc439b8c132e3e010408981770d66157c12e84cd0f461da43bd8818ae3f) (ReplayFast.packedGroup 6 0x606e0ba981ab12b05b4331581b82da1aca8a4d149166507e6be181f8aee35b0c3d151ab96023adc575503996f22dbc5908b4310c6138c8d541f9b01207e43bd85312ece5dc43d087a703661ff4aef81b7303640e41a75321826e3b8a11dd321047611ea983c0950c613abe2b2930685a7093c169828a83f307e4c3898090a626254c4b879530de3abc1b984cb11d64c8423b82d505b600c47e18189249e0102c4bd89530bb14c4be18fd52ece5dc4c2387a705fe3d24c0d903982ea1aca757d89503f261c4c0487370a621e54c3794ad0bea132c757862920726174c4b93058aca4c12c4bc711008219a40c99896b0bb00f401d8a4102d605d40b8881900d6052cc075039b0de17d46f486ad0aca513cc2e8a030cfe0de402081ff069a018400782ff2072608a757c5f50c6201b4c0b8565289e62746f486e71d5e197cc00989f866e217a757cb5910c6297c6458eaf15ea2c2c8b28b7a9d5f218c52f8c8b20323abcc4d9731117244ac20e8357158d626e56f835716193abe80c886314c2346c52f989b1d5e5cc4895841d2ec944ae8958b069d5f2bdc56f97a71d5d6276c2e9736b12f61b4354814b0062093c168828aa95b0bd4a56589583f261c4c0487370ed21e0c26398952e225f42c4ad7d105ea0cac1a89895312e2de2c4dd86b16de2d0c59084e31ffd61bebb384cd2ee21e843d3986d005a0024c37803d103162662fd803d30ba1bfc35841f9b01214c40fc98990ed2627461c82f506d616041a387550f4162660fc9871301214c4c4d879531326276b6a97c30999626e3c184c718725f42c4ccc3907fa0bd42c087a72af206cc6ee57878d6201ac37380a3117218fc5a154438f46538cbc341f9b0125cbc20681f90ed239342fa84cc83f3103417a972f30e2602439b9899099a1e542fa97b1302e05140488565082209ec0fc9442b1331e0c5ac989596ba218c5808a5f19165ca4c4a972706c21074556589796b26256b94886b14be322cb938b01312710745755891a9c60d3251aca3510bd623e1ce8159020161c6c3885a8b0f7213cbac587396aa35d458a5871b0e261cac3cc04130f2003ac39d8090e6e14c498198730f421a9446a5873b0e60102c38d80930f617d4301885d1c3a5dbc2988703001e2354c3885fb0bea22bc1e2853109421e0c263923b311a1e9c3558b5921e24164535890f311e02d40bc817b28132ae45ab94091601623e878988994c23254c43cb27166e2b4c6768a9cb0f714c4c3d8703310e16a442e85f50bf662244684d2d874634b41cf588b909e35d2c44d8090e6e12844799889098e622c5ac588d8f3e094c35981070061622e4318a61192a5c44792986110c6298464a8ad315d62c9c54e83d317b562262989871aece61c43d35829910a60a2c43c7030a624bf2c42c0410216620ec2a8030b1030f74570587f8ff6234a51ad823146961f643184e31ffe297a7e1c13b1f8561ee29885a926060104409982317bd61e642e9877840a0d3ac3acb2b164637dc587587390ba40e45ef58698216003ac27c07d1b39611ebb39845b0da0102c0cc47708f60e2c7b55809b032611cbfa980910ba17d430188a7115e103c00787a70366611479788f0ae475c8c5635845b08a611cc0485f5081e1e9cbfa885d0a6261cac24d65303955bc66ce81331d7d2aee41196f115756116c0485f509a600bc016840f0c06611cbfa87a10f4e61bcabc584381464feac18c041206e003ac04d8472fea6064c048c530abe22bc65488a711e2611cbfa980918a6103c4c685330156157c4578537247624bcc0c85310e066124358878f02ca05b45c390a4b013611cbfa98190a62610c3c685330a46602445784c50156229cbb98fa124760514478840b118a60c2c04d7f509a6103c01686ad0d6a3b8cc3487010082204cc045843b08e5fd4c0c85311faa610cc2787972ee614cc291984530921c42c23d8190a6212842d485f50c06374c26984d1081e00b401787a10f4e61b4abc81b330de00f442e9847103261ce3819870b08f17ec42e880b0eee611cc039871b0361acac37c1172bbe16f4359586d8f420ac43d3586bae5234620fcc24f03f2003ac34cdd309a6103c016802f0d6a314ca8590230012197c80f871130cf1e9401f825eb0cb1a6c020881320a107e60fc81b8b0c7608c007586196822cc456e8ced154d617e0e781b8b0bb00ec40c981cb0231ab42b286312ee66044c2dc03b1031616644e8897110a5442c2bcaf11d222b62c2ac813049e1e8ac29c111001d61463d694aab09f1ddc7ea9843131a133cbfe87a12aea203c0b88040b09361247be584d8e1a612e49e800eb0933f549a28703118a537c3d182ad0081611eb8584ed2ec22bb45569517158e5444398835b190961167ea865b0dfe010476487a30ec6093c8a658439faa374c269840f005e1e9c62995df2af1610602081ff068e0d3c1bc9746b07f205c1008762b07b076c195583b8a1e2c1ac1ad4ab15a560be196823706616066c0c97f5306a60bcbf2802d0b0260e635a8c531dc6217ac1bca6113420e6ac1ac5f5289a103c80d582fb02a14ccc0c97f5289a373c457882d305e1314055923b028a60ce205983184f655fac17c40f0f41606629884a10b5221742fa860309a61344207802f0ede1e243d087a7203655e43fd88310ffa06bcaef9819305e0dac23e818b1e4d)) (q (ReplayFast.packedGroup 6 0x5d403558db8e060c1408a92c92ed9510ec6481f90a622f9435686b1236a159412a94432ab20eeaa21c25502262f941d78285288563660fd8347046e06e2c6bc1fb30bd5fce40488e12fe5635682c8d18b1a7044c1e157638ede5d8ac68c3f9115d633e2dc8e22b19b16e42de8762b197089c15c57f7afee2b0ac64c1f90a62180c00798c5b18a4efac63c2510061631642e86ab318709741e158c183a252bac5fc2f707d65c02bb1c7713029148ea3d85229ba73ebc018452383f214c4bb18dd30a463762c54c33101c60caabb1c1f90a625d8cc085867a8fa2ee2c08d3e92f7d5fd63fd96deaf0b1e84c3688188a471cdc17b84c72776148abb1c2f70b02103c9dd87370a470eec684978504aa2df20fcc53103f24a7cc3785232fea229c457886d10de238c47297631e5a134c26785f501561e2c3b99817028a60442da80313002407c3889127148205d49e1576383f2148cc3797f5114e21b4457923b0b025d8c2fa981701555d8e291986f2fea07e445784092476160420388a711c621bc94f853109a21e2c3b9979b19d6398ca85945d0d6662a480f96088a4761bc0fc97630a461dcc4c684cf0b1a609c439898d005a1634bcd85f50a620d24a859574a047606c061452383f25d8c2fa986f253e148c3c297eb131a00b4017858d304e199c35686b518a6408c3888009007e1ff4c5f501d807e4072291c1f92ec661bc94f8523131a133c016802f0b1a17d4c1386670d5a1ad4629901f20461c440049866b17f097c3d258278bea605c3184523b0de4a7c0fc878b2e32609cbb184c503f21e2cc3783831872296c291862b2b3a0ccc0ea800eb04f07e43c5929f30de5c6494f88ef03f214cc6924523aec6131429985f50c62026401880910a4661bc94f9811317e1c34c1358bf801e407c893583984160d1abb1d86f253e07e426887850f161dccb8c81f930de13443b9878b0f0a134c6e9929f0a6200bc20798390706103c67582f51cc6606ca2e9763315262de80f87a0b07300bc016972f316e60e2c37d7c330dd3a0ec368eaf1d0561be0fc877f0ece1de494f8dd930dd60e6bcd97bb0662180cc0b529f83f262fc94f87670ee6263426784d1005a16342fa9838b17f07e446b8f03114e22a42c68dd317820a148f058bd86ee3ba2c23cb5f157a2c145278ad6b01321bc46754dba9b6217a656c8cf0e061c04656529faf864a7aa6dc05d22654a7e29881f9308e374c26984d1081e00b401785330f0a1e2ca6d88df1a3a234446796d50e064a7c23b847b071e063aa6dcaeb3012536ac5dcab315f62b343d69330a9b7536c5ab4c938e26071c6498a4ea9b72d6c5a98ab915a6536c5805809805a5e6c017885f0c066024c5bc1e5035e1e9ac23c1f90a621dfcc5b88df11a21c0c3809846b173184459358b795d607e439b91e1005a14c43bc87810efe3764bb3979b10be180cc0480a10bf6161c59398b710da21cc00788d11d322fc2c5bc0211572141c58097671bb212845ad8b3715a65e9c1758353246a2a74bec984706fa606c0755809805e00b4bdd972f11be0e0c68e88cf065e3c9c06e929f08f95eee198832b07120272bcdc85d0d6a314c771423b8bf616a20fcc1f904762f042d486030d3e58aec0f800e847708ec5ac48cb921e42d211dc8cb301208ec0fc87691bb218ac3b5858d0e6e5e6cb1597d0af371dac35c947b2f7508ee0fc980904761decbe18dd8aa3b54744bb562bac3e30ea9c0d019112d08ee11d8b589b8725dc6c78eb68477232c0fc93810d72602439b85312c5637643ca86d30c565674475979b316e0b6c11d83c516b64064668423b847611dc1c5818f207e00f46e185050cc162debd8886314c2297c6668c8b2f6a2bd45bd8b6d16e62c2cc40c7e51d6d5e6e47588632f36298453382db199a1a3c5ad9881316b0dcc23b579b90c629845338ccd0d1e2d6cc4094ad2f6958ae9c0858d0d721cdc250852309921e0cb15979b2de61b9c2769757155a2bbc5788ac70fca0d6cc3557bba0b221945308ccd2e165ed680c88972f4e2bdc563927d15c15e6e2c697baac575ed4bcd970d2c565c44c59562bac56218ac59cafb28662bf2465c1f930125f0c46558b1912e5e9c5638df115c162b6be58f71315716ec2825881878a09ec76d97b8b0e35e9cc408ac6af73225c427888515c62bbc6ba8ae69197163435c873709421b94465987116ee2cbc59f8e3713da29dcbdc97c6b0e31ae4b8688632f6a29846668e912f722b4ac2ec0b5008142f685e8eb6a07b004c0c141f9a07a6024c3881f9114e22bcc56985ca07b6024c3881f9114e22bcc56903d0efa61bc26598aab15f2b8c5778af1158e2b8457380410fca36dc271828d14ce297c7ff868f0de61bd4c16cd750ea24f3601c871b279941be4449165225622e281ec8a7115e62b41e287370a621e546e7882d20361e8c2c085652ece091c13d923b0bea40f48a6813b028a1ac405586e720de2bcc5bc8adb1612222420e82eb305a4592837d0f114ce297c3478d8109da2b8c5568aef20de19a43278393069941be57b86e70e222b9c0a68df720de084c27188550bd61fbc873874eb15b131c3bd98ab995223c2c54c2f521b252eac53cae3083a2be2c52c12f08b1444e2dc850498f7218c63d9112b147180cc3c58a195e201cc56c589d80c2003a65ec5fb1979625e577841d1609) (q (ReplayFast.packedGroup 6 0x46cc073d4430a6263e4050876b0ed21a64a21858d0d721284bb384cd0016180424986b7027a5daca858117197a5f4a050c6990a62590c0508bcd2e1902862918249081e510c2c684d30c021a64b2186b717821b5c00584d50a6e14cc49784a12e1a5f2c357950b022e0594bc4878f175e09ec13c88a911b6217c17494ad0142039cbd18b2f16122b6c59f8aa524c62bcabd1d88910c55e26c7f84d2ae1b148c124840f2886163426986010d32590c35b86d700165c3408b803d2f0a148c124840f28861634269964317822ebc13d9788ae1b148c124840f2886590c3578bc0ac87148c12491b3a886163426986010d325402447cb0907ba2b6a124c6990a6246cc4478bcd04915566c0a820ca53f04f435b51b3a36661bc24984950c02148c34c94430d72128444786b701e20924abd976f10be0ba45d782471c9a2d64b868863316629844d08ad3078e0e8c428929e849346ccc37800b2886223c36b84950c021a6435b8117007a5e142919443111e46ccc378737178209245d792bb84f622a2447d1b330de125430085230d32223ca2146a190ba1a84918529f9d7e2c9a8d9c523288614c48d98bc1253e12f4bf2529faece1aba8d9c6992886163429891b3006204340a483bd10ba0c0c1828a650d6d46ce29194430b1a544a602c3571cf5223ea7f86b68a471a64a2186b90a6212842fa86250da618acace86d10a46590c46892fd11aa21bc46f87e331f6301494f800b092a12ec35b885f0f2203c4a85811705d205940748baf003e091c13d827704f20ccc11e81ed16b655644478b69160a2b5c57783dd23664aea447c71328c628ac68b8ccd0e52616444798b0aab32b54576979f236746ccc144c058a461a64a21858d31f624bcb0096430a62234446f886f2b3a18ac36986250bea301429b84bb2f460454089819101de5d1caac8348980b263460286b6ac871a64a2196430da617d4bf581f90016125435b8117007a5e12bf5d4430a626112b21c5230ef21e144c685f50d321adca21858d0f0e5fac368959d0c4a1ae42988b89175e61b4357901b0fc61ff4418827b00820594c7a8d252c8563f68d598f7b1fa2c02c35d019270229c4645899f23560e8c57b5643ae165d5c80c98b11b1e46aa291d4430d321634298852331ee61ac3c684bb2c8607e2c80cb41163e35d45b658ff8ff62e22c7bc52328861a642c68531098607e4c3596438da2567412a86af0d4662dcb21586b8a62148c34c92fc8a47510c298852331f61e3425d98f6afcb1abc351986a8a47510c36898fb2b3a18ac35c85232fca12ec3c9849517122ebc35787e304f25ec4bda58fd879a2bdabdacb5910c6298452f8ccd19165ed48d58b7aafcb510c29898f68a47510cc7d959d0bea1a642988523092a12ec35b879305be2ebc80d827b3031148ec7d94432b3a163429881f90a465f94c78d5cb04aa3de40f398f0b1f7510c29898f9898663de0fc9845b08a56743d386a32f4563c616f95cb0515611612a959ca0b71d9c3b984d4995b2cdc569923515391a6682d94430d3632b4c2286fd0df61a643b997848d331a64c2286fb0dfa416c65694430d36163426a87672f091a66a21905b308a1a6c2c68699125e63c2c79cabf16e62d845788ad91546071c1ac91deb16f572c1df5845a88662dc38187010d366112c72d59d0e061c04c324699a8861a6426198e4b16f32b482d94430b1a63cc368901d316e63da6e4c8e51b9163ce656905b28861634c5b901d31e663de26a87732f9d63cea21959d31e6416c37386b90a622ebc982825504f609dc388816b31ea63ac5ae58f588f621bc23a58f3a8861a7429898f2b16f32b482d94430d361d9cc5b58f383f261aec798bcb246132b682d94430d36163429887790f0a24bc26a8cad30d663c637f986d228532b646e8cacb0d7510c82d87790b1a1e1426a959d0f0e5fac3b6869b0d321b9c2988b89175e4c1480d87e31062095413d871102d611ec726986ab1d72d6c575951d160161aebab84ed23562b8c573917d15dd605615698eaadf70bd4b7d57a385fa48c2bbad22b14ed416ec78800d28861a6c2c686b909422e245d7930530da1f8cc0680410e066054bba957926da00ac13d86e52f125e14bd184d50eee163435c84a120b55e8e2508c650ed623c4b8897a2af13406c45457758e061b9c35c825517822d74bba888111725e245425815b1e2510c34d986d260a0104381816b17121f8c5d786e70d7214c4ace86d104aa09ec13b981511d611ec74782f530d56056c7894430d3661b498280410e061b445d7959d04f209dc13d82550976130c315816b17121f8c37386b90a62406cc0a847b2f6261aec7a8b7715ba2dec585835730d563d680c97b514ee29c44848c8b10c622e45bc58f3860609441e158f1a88607e417e869910bd63be71c8ac2b01b1bec37f8040a15f00b4857536fa6de6032a21d443092a6382c76c2e106e611d2c1fd83f0f2d63ae153828ab1cf177c6fb58e18c02314c7579844b193237478c4c05980a1e9aa21d8c903f214c4a2198e731c21604c6e58e78a6207e4a2198ed31d614c40fc944331ce63b69df86a9318563ae9f4800e9ef30c0c7bc58ddb1c21aa4c618bcb0786095412d8031028a003cc6e976cb1d35e14c73c6a917960ef2c72cedd03f1638e0a2806ab1c31ad4c6fc3b10f4d630e18198c2b1bb) (ReplayFast.packedGroup 6 0x1e840f081d90abe00c4c6e800f20de0234bca58dd916e5c9ac44c7ab0e6a1f2ca09971122555dae52f8c8b113a22ec75b88b9082e108c21298dd31121eac5e5874103b25daac6ec2f5160e62ce1b5921705ea5f341a3588994c233345338a4d14be322c77b8821281e15d45d38d1eb0df223c57552178e6a485ac35c0930665611638c874a96ff17d45bf45f1800e17c2842c88f210a1e0cbe857cda59a49a410297ccadc3198c8d9c5290cb94216431888f24fe1e54c37820f2e5222745308ccd3112421420b841d23665b8442e86010c06003c0e995cd0e8237743d594ab159146ce52f8c8b16da2c7c5b98b410fca4c9c8d9508594be322c45d908505d64562b70c89d111e49fc3ca986f3112297c6c08c8b14c2346c6669729082e5b8445c906f22b20dcc17583d329563a4460c87ab0d720d745e587410376074c1138319001e0d3403680b1014618d454c9125152d5b865308ccd041e1b9c45b96e130d652ac74887ab0d721d0435686b103a607742af9845001d61ae56b8acb30d62b3ac44ca5f191617ec42f8a410ace5e8c24f924931124a7c35658898cb21b9cc06928520dd306668d8ccd29563064624586f841e5ca444e8af515c6218c5788aef0fca29845338a5f199a1a3c64588bb11720584373986f15ce138c6ba86f30ea21c6c14e93ceb0df17ec42f82ff0602003cb70d40d2f461ae4b70586b8de646cac22c10b0061421652f8c8b11764564842981594c2333448483d32956457e3d5915e8b8b5f4cace85c4a4ff227493f87c10e82078444781d92af2159cbb557eb8bf63932bb5cbdf1d7a003ab98c5f501325daa9e6c85f140e06c41809361975e003a28dc90513ca146a957c13323a5457e4d18a85073a457c45d527f911e1df4be851b389c6299c34791b31aea1d442118425279949a60d992cca3d70f4c175839ca32b0d6c1b28a8e983707c48ca451b8a32146c2b985ca916b06045dc489d8e660282447c6a90f561cd4bf587cb24921f34090810d30de0bf4bf288b50f06223c60e83c5113a2dac5b88b7916ee2b049348b08913b41648788a6114ce29ac6668d1b149a243c60d8b6f16f62b145868adf16ea227444a8ef5059243742ba88531046116486a82a10fce49fa60dca67149a29846668f9116da2b0c5858b7305921f94411488f8d72306c87896ff16e22de45bb8ac11612223c9344c1b94c23334c0a986a916b0434bf2945905fa61bc09087ab26c222d45b58b7116f22ddc58e8adb167e2c2444787e511023ff49338a7914e20b1c1608a4d191620849af9327255d22d6c37810d0f5622d45b78b7b16422c34c4d8adf16860f744328fbb14ce297c428868f1b02306c3738df6916b47ac5b68b1f15ba2c2c5b98b410fca36dc2718a5f23663ffc37388b52e6147ae08687ab110247ac60e5731821a1acc3cc879d1ea2105cb98536185fa04340a49669077a105c5ac984510c6626c8d98b552e621f949b0586f821a0bdc9dd97b3183b0f043ce93e90d6a21743008c1d0781385e8da86b310ba1e741e04c1b909e46d4359885d0bf655cc3ce8c1b1c2d61164328a61199a1ae4c22986b96f62c349ad8adeb08b2194c0aca61199a3bdc5ad5811869e0d1c1ba9022afd71f0435457e5ab9659a617e9668afa756746f4576daeda2f92be5c7012a755f0658f84e316810ed61da85610d6d5df62e788488d53039c3548741260a5df4bda8bcb2f7e2f048dc83fb0062157cc0857bf850a5f54bf291b8af6b1df44169781940e1e8abbed781114d4fd618293f4a60b35740f08bc0a4b70bf41e04bcb8c025e8a354cbcb24b64c1435497212ef91aa698297850ace1aa4352869b0abe630cc6e98e8a4b72f2c92d86010c065efc2b286ab17be0974c6187a32e42206292dc0e717961d04bd1925b2f7e5ed42af856504ba075c3d191b500622064b90937aa4b70c1408a964317ca1adcbea97210abe1594018925b00815ed6073800f2f47159c24f87a10b765e12bc4cd9111755daeace8634aec713c424f570d8c021ac4356810d0ab600c2b21c11517ca48c41de86b72b3a05242c186e4972f2e5c007551381ce1d02124ca070492078aa21c3812d792f2e3be80e728862f2a92dc17324b52f2e34c8cbd00821d040898a07175e2f2c0f1843f31852f2e14281d717960f02a21c74103b2498e17b8eeaa4b7051c03551b394be322c533868f11763fec4279900997b1ffc9404bcd8cc602dc34046a1a89e198a34cc5650ffa1e82298c62d0c6a025c33f41bda46256720d5c1bd05da07bc0d54523805e544a269d1ed0061092614283be81cf510c2c680a101ce1d9c3b9869920b61b4c2fa898d0a621adc124950b09a6234446a886f24b5134e05080e70ee6510c2c6905b0da617d43b3898d0d321adc12484cf0016045c0b2885f05d203c4368959d0eda1ae42988b89175e1f8c123827b04ee63d45ab8b5b203261acc7e8a83199a224c3d6979e8493028407394430b1a5f8482d40e781421a642988f7d01cd07e6300804102261ada073c0a128860924368858d01ce13543bb876f0a66134c0fc84930d322f042508baf04f25f02269c53128860924207cbc10d423b72124c0a10d32510c2c686b90a62039c12481f90016180424a86b7027a045c018816517122ebcbb187e304f609dca8084bb11d61e5c23d964f2f690926a218531308a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212457587ab0f8e3bdc35c91b4b13307c43f89462b113105cbfc82f727760eec7bc83bd04aa07945be8330b0df1bd49498bb8b05715f43944dd398720bd421593c91ba55ed612a8030af0f09548939360a89729ac4878a61199a0f84a258896a5d7333468b87b72a0e15e477b41ef8e26298468b92092106299c3478ccd038e4fc43968bb71232247425589c903de43f497588fcaed71c4c5308d172412297c6458a670d1e51f46668c95116e05843a585a32e8f220493386f6ae4703245a951b3801e02fc8d9965eab4f1f0ca1d825507f22ebc9fa800f06063de434c8cbd078205bc020543b978246d2a08c55f0b250b0e1619410a7e30f94a1d4e6189423984050531984f2527293fd1252b52177c0ae804f0c7a00e491e89ad05e2109a93bd43d2631499e37a8b91176e482e3639291112d07be00281ef09d21d3a904c4b30f6e1ca27c6c5a30c763e328f3c1c706b621945308d170e5a12ac93d857b14ce1a3c485935914d6243c52f8c8b1a36479c3f7920b08424ff490487bd10a628e488f8920a4170d6c4928a330f7a008cad282ef26a948269fe87bd146628e4492892126020f6c22951e7838e0d6c4328a611a2e1cb42558a670d1e242c9ac8d1b24f631cc904885321aa569c8f38316a4130d6c4328a670d1e31cc3a5874d14be322c5308d191176168c0b0920b21ce453c975508587b60c6a81cc86514be322c533868f1a321d2c7fd920b0906270425a4f59817e13c40074bcbacba0d22447d5f92e5e52b2354c36106c62a32064c88f019222745e587c90d521d04465975703ba074c5e095790abe3e825e5c88f16f2032444e8b0d0f921aa43a08af70376232caec8ade94eb024495448cb9eb24212447c0c9113a223c53a87c90e822f2c5b58b710fca232c0e981dd2af22f042af8c55914e3e8447848cb95e62b04465920909d9232e5798b711612315475b841d1eb22a2c4658ada9797227406487c90e8206ec4478bcb14ea40e4107878303be074c0ee8239046e55e45e0855f23723e8401883c5028a050409d92a91a6e55e42b2927724ce214c444800f27e25c8a93bc7e322b244ac3d183572ada097c432800f007629843708d1b1c0262ba933c8b90dce5dda81cc89d01921f243a0888f14ea40e4be89209880242160f08bc1237140e63e48c55050a2f0447888a69eb30a143e481d92476157cabc4f37978222ba720cae51d6e2bea62ac8f122a529d606487c90d51223e064889d0fa61aa4447874103c207645e095792372157c91d488f819222743e987412f6a229c8a982851781032644e8c5514ea032462a878316f6223c57b888524fe2dd45bc8b6f113a2b7c1758e4110c629845338a5f199a26843478e9529563a443d587b328622f2c5208f370fc61fa43f387a3048e60ac8f5815902522ee279bcd8116422dbc5a190391b263eaa720c88f24fe03245bc8adf16f63a9c2fd8af7113a52ac3d58bcb0b5131560648b7b111e2bdc442927f16ea2de45b78ac52eae31543f187e90fce39041a8836b06de21945868aa914c229ac1e682c9199a243c44a922708a250843d9841b17713906bf58b4305ea2b1444e921717961d04be687a30f4207840ec936d2ada157c01d8bdf31120d3401897471552028cc1297311c820cb45998a5f0292360493b86b098ab5fac5a18ac515ee22145ba8b6f0d063cdc1a8836b06de21945868aa914c2299c52f8a6b079a0b24b268a4d0d1e3604487922708a2209c3d98c73199a106420d8e9512ee24645db918d124a43f49048c549e6f5fac17a889d242e2f2c3a081e103b255e4007855f0c0600c4b98808d0216452419688630292297c6458d812f0d3abe36386c51231032644e8f37019229d617a986e8193421479b8783163a2dac93f8b710fca223c5798b772e52227456d8eaf14ea2cfc27180c9150a2a0c6c28a2d199a26846ba87510e3607b4bb58417069a266e0518faa8193421479b8783163a2dac44e927f16ee223c5798b710fca2b6c7578a75167e138c107972911763adc89c9327084a432c48f803913362624c4c83d305d61f947c8926714ee0b2c4c78d85145a09a462483191eb203241b458998f561ed43d98741176e074c0ee8121178655e2757c35106e62c2475b8c19150529d62fd908515b6223c5798b7724fe227453a8a83199a52acbe387ab0d722f2c7418eaf0abe626402097211d326376370800e94eb17ec79b908516d649fc5b887e5111e5ca444e88bb1172105c37386e131ba290453a98d9001d63762b397a3281a62ce35b813d24913cde447908515e62ddc93f8b71158201cc56d98b31516243cc6e835106d62c241e68f36b1bb62cc545890f210a49fc4478af300e62b6c17a8ac116e2227490b8bcb0e8207840ec9579001e157c3018031011a042c196806b078a0ffc0588b09154a0b2420e835f08a162ce842927f111e2bcc0398adb05ea2dac5b887e52e5222ec75b841731662c22b26c3cd2c995dae5798b7716e22b6cbe38e95295635a48f5857d0f5604a412387a30f4e24842b2897f10320a341255085a10a0bd444e976b30df0db490cc1df24321d02bb5d86f210a223c93f87952ed6218ac44cbcb0e825f340ec834d2f2b02c4007576b8a1a0bd4b948a5f19165dac5b68b730fca22ec20b98b32ff15dae52f8c8b14c2333417a889d2ed61f8cc448bcb0e82) (ReplayFast.packedGroup 6 0x1ababa1c0150aee1472602cc051be15c2614593f5039e003aaa1c3f305ba09540ed828a983b0bdc9dd8c1ca88f17ec08a83052c86339c1e186ff26c3096c02052c78606411293bd3bf1ef2157cae55039860a590a7c6c88114ee09b46e9c41f24ed340e3f784e70e9530de386800e815b02b45ac49ada1062e3463c44279a2e26848418921176e25fc5c8815b0742069c1cf40ad819202b45a943a7ab3a4b1a0f7c5672ec502b6064879303de149c2fa83a70da233543e180e7115e5bf431680ad255219cc852839327061ac4927800900b21c4480e9543041a0d321d3c0c90f2607bc2938427074e1eac3e38fb3134e13b44d68abd16da2b5c577835b268230dc58249ad81921e4c4d384ed0f561c4c6818c371359340e563927b155930de08683ef2cd1269eace85f52e620264b8443a796aa07bc21380c90f26149c38989ad089a0e9c4299729111222045618dd315ba5fdc1ad927b10ca298468b8d1b18fa569418b83130af604c44d343a7957203243c981ef0a4e109c0738c37074e218a4c0d2fb158d0e9e2768527135a298452f8d1b191622e445e87e3082e2b4c57581c706b6572cc7c83a705d226049544c37935a218c5ad8a5f191622f46ab8a611a2e4bac841841731d22bac853812106d630dc0188a5b04f207549b049ad957248444d690f120b263545308a5f0fde1fc46458b01117a10845c88b5b1a36333468b92eb21062edc1f08ad3112e071c099831a935b48444318a5f191622f420b98fb1602340c575442781921e4c0f78527084e2d52293c7c50abe174c26286cf0b25109e0f786e7084e1f1cace97d316fa36d43898e612551109e213888116b5109e55c8d3710c6039c38980c90f2607bc286868314ce297c3479899207211342939447116e31cc3a585a302c200e449489ad1396109c7c689330dee0bcc91e5447afa222ec3f18a670d1e626453086e72e2a1ae4ace826116b622ec3f18d0b199a4bac44b86e715d60f5c5db8b91029a1bd459b8665315d149eae585270fc622ec20b82fd31f1149eae586e7288e0e9c96382df04aa449cba143a7ab96567429398f105be0e9a81ccb0101ce07bc81c98fd116e46aac7ec361121222ec3f198fd09da5c2c1368ac6b1fb1b9cb8a86b931f95c566f4940d14ea4aa4c0e9714b1fb29845ad8ccd226b25dc575503986c2299c34798990e26298468b8a5f01921e4c0f786070a1a44d420b88b702c21d2c2d1892913963e3449982e931f24eec5ad92eb207231f40e38ad2a26b07bc37388bb0fc644d4bc3d59d2e8f09543d154478dce4eec17b8527226b511cbc392c68a4f567412a98fd0f4907be5aa852701921e4c0f7913516a5514e5ec9452accf13b4576513595721f0c07392112269499e2cb874aa26b599c89a92672e8d63f635183c0a4cf516c6818a5f15ca322c45e841731f944d6933945b14be322c89a56678f86157c2e986d50b25479e4739666a26b22f438987c3111a206c8f39134b1fb0bf4b73d8f92bfe5b9ab7ed23b115d07be0648b53157207bc59356dd9aae429c45e41efa422218c2938a5f191622e43f196dd03dd3ce600780b1197d07be29380c91e720d6cb7e879316b6297c64588bd082e355c533868f31321c4c5308d810a1a2c0456981ef31d2177c892863d15d626f40ae804f05e248f2c7acaeb31130f5c8534f398a4e34643f18f392dbb00b4b6e527f80b60cc279cc0c90f26143429396fd16021c4c4328a5f1b0234643f887ef191622f493f8b5b03df297c64588bd082e298468b8ccd25d6420c0f78ad331d22bac85386c71e715bf629380c90f262c9c908844d11da516c1b0881b1a3262243f1802f0f8a157c2e996fd10920a943d244d39f66134ac74cc3905ee63d45d05889889a1c4c5308d1714be322c45e98e921066222c7dd3bb05ee63e61de98f587760434bda58e9889a299c34798990e26298452f8c8b1aae22f47e99889b112479c56e4fd3999a4bac93b4527ae46149c7e98b54b0df373c5824fd3957261bc7e98864b0df0d849334fd39fa62c9aba3cdcf15f5597e20b841d15ca0bf4aff943a9fa71f0c40d8fd324ce298468b8a010e2629ac487888d23ce4ff489ad13515a53f4e3e1881b1fa6499e6e78b009fa748443898a611a2e22348f38ad31fa612cc39497eb0afa50cc59b5211911248427e9d13514be322c6858fd2a26b105c20e8aeb05ee3574aff8bc09fa7299c347989914c229ac4878c952fd661bc59b45278a4e2d52149d1351ff60a4c14e82188a4f149c55c4c798f720f7c7c8452790c65c8c38980c90f26298468b8e610a4e0d945938b5b14ce1a3cc4c8a611a2e420c53092eb1102297c6458ccd192a1b9c341976b18f2342c9338b3698f331e454e45278a4e2d6c5938a611a2e420c975888114ce1a3cc4c8a5f1916333464a86e70a1a1a0c580976b1ff6342c3f192672e8e2cdc0f7814d15a6597cb7985391fa5597e1b582f509ea13c4b2e86e130093f4e1b582f50bf63f4cb2f965d14366012c57c5fb2de6197427a84f1017e618a293c44d11da2d6c5308d1721064bac4408a670d1e626452f8c8b199a32543738683164e5dacc578d0b0a4e14e493396f3166d62be5308d1721064bac4408a670d1e6264535890f14be322c6668c950dce1a0ca1e8bb72ed63fec68587e31722499c0aa8b3708ae114c2fd82bb079a)) (q (ReplayFast.packedGroup 6 0x1c4c7308d6b16b6385e6ab8aeb2dba2b4a6b5c6390bea5aa49548099302e3ecc2af9715187240fc6b545e5ab3a1f1c0738b552b3a1f1cb9488b90fc6449c36988bd082e17d438985e5001e0dcc3704c1dab3a098435c8ccd25d663d49c047bd917a181c1078683312e5fe4a3d87bc8fe71ae4c7547bd94c24bac6ab8a6b121e333445c88bd05421ef4b6e8a290fe62b823decac722ca2b22050cd3716b61ef42f185f5064a03240568789041e220445c88bd0fc6105c4318a6114d6243c60e80a11fa6385c5aa8881117222f466682a10c0e206c3418d5725d62b4c51492ca9c2f17d43c482e11c2e554433f838b2b9611d406e92a8a5972c043f9c3570fe53f4e44088b90fc622f420b8c1d258e511c0078567281a4b2cc064e178f8a157caba85930f4a0ec441f9818983b56743e397868f7b178c05682f72a861ef4ace87c50abe4efc9f48bc39d1e003a050c0a1131a48dc7d947bdaa861ef2519d5cb31f11fce44083dd2d251ef6ace98fb2a8e00c41db9731183a02822f1cb59064a03240568789041e206c7e987f314662d4cb9487f30e26385c58f8b3117862bd456e940304e20bac43181c10bc629842be89bd320a1ef270bc7132e52385c27094a915ca2b3443196dd85d60f4c5308a5f199a346c4d092eb19163a44a8588bd2196429c4bd813302520c640e08d2ca9531c4cb9484e10962500c4318a6114be345c64a8ccd25d6322c6fd88bd0f726424a548ac69c2f2b8c5878acb10c6298452f8ccd25d6322ca8593f12db91fce58c8b5f16562db456b888110c629845338a5f1a2e325466689d3191628a49f888b9117a0a8470b891914421fccba9c5a50b36552a70bce1310aa50e2519c78914662c5c5b28b291102218c5308a5f199a322c6c088b9117a1f8c20b92c731ce2ce4a23800f0ace282c81987a10f52043412d980d1c2d28ce3c4820f10361c4cc858b1f16622f0c56e84b1280607240e085e30afa1ef45198a3921fa5d4ac85c78910c6298452f8b15164e22049758ccd192a345c38984b1280637ec138990915a55a4e6f88421231a00e40979692b2134fc40e0891921fa24ccc83c30f0c293f4e5ad80c916a62d547e99729064a1c4cc1784e110c6298452f8c8b164e22f49758ccd1a2e1c4c6fd87b915d652a685386c707ae4e027e9cb5b01922d4c5aa8325015a60bc59388810e26138417b940310c606ec5308a6714be345c3478c8b1bf651f445e87b91fa62c041f594a8b05f02b4c0ac78916295c26a31829d11750c961928b58aa871f1caa1560584aa5c22aa8c5f50c59542e3dc83d51f2136d60ed94ac978736d4b02432581922d4c1928fb30f8e1eac37380c9015a1e245e185f52b3a5f4c3568139131a4aa293ad4ab15d52f0e4318a611a2e2c545aa9551164d0c96b91832501ce1b9c93a8bc316b549d62fa8d67ab3a5f4c356855f16fa4aa25e1c8631ace0c94b2897290dce02b43c4820f14c23334a8598d70d722bac5e19274aed728a448c527594c233343418b55164e49d41758a292ed66052a85c3251ace1b9c056950b305e2f0e30186b10d5a042c5e1582f8f120c1c5309651041e49d2823c699208d49d668b8b55162a2c9c007871325d612c40cb8dfb18861ee40e5927512d25d4eb788920aa1702b46b39729064a298466696510dce1ae4a85889705f60f14c17855f0062051cba997b2b05f0bec30186b700b660baba9c237065952660dd9498aca30034b28550b9ace5ca45308ccd0d72225c05687891dee2bac1eb87b704e62c54593800f096224640cb90fd1d7d4e0e007904780821ffcc11432581922d4c1928b5a9c6b003c04897b08bcb159c24f8e3520650c963738d672a16039c05687892ea637a419285e500b64aa22f2cde9281a0b74015802f01ce045c007981d02de059451b882d081a11f41c5938325510c962fa86ad281a0b74017971503b614c43f1879f25525a94431828b064a007c5338a5f208e08f43478c8b0bc95d4e6b39729015a1ae4ba9886314c23334c6bcaeb1d222b4aba9c86314c233340ed86b91c9652b2a85cd670dce032405687890a46503416e802b005e635c00786030d621ab4a8581110aca56cc7f385d5250a5d4ac6bc2531482635ac82d0fd14655d0e9428040946f073c129828a8bcb07b47fd9463312d178e5b68b1f16622b7438984b12806218c75f81c114c2299c2f285e311fa43f464a8f9b13a628dc48986190f7a01f4ba15903802a1472c74c5671415635657789771609590e571897715f149fe17d927e9acf1b9c06480ad0f12359c3d587c71f660e9c086886314c2345c6668e172c0a2d9270bc7ab1dee3e4435c83c51c2d58165b68b1f2aa22cc26b3c0c91ace2d4aa9bc55f277d359e05687891ace1b9c1d3825531aa1b9c1d382dd04aa00bc2fa98fd001e0454182964327ea1adc1f6856511da1754424843f2b65359e05686e710c6299c347953714be322cc7e8d67236a2d6cc74825d2c0963a642e87a30f4e1f8c3558ffb082e0f0a6b3c6e731fa63a412e825b2c0a640c372855f1acd640e0a3810d0d6e15940079535860a590ca9a8040b1d3640cc7486e4b20704340a4925ab20363a4aa358fd8ace1a6465e81f8b1e35ce4a0158e98abe1e9aaa3c2f72a8e00c2a9bc523281a2f945aa8255001e0c0c893985f0fc654dac6ac1cf315f0c0cb7657638d3e) (ReplayFast.packedGroup 6 0x3dbeaa396b7019202843c686833202642c1e2990d32261eac5d28bdd028a526c7b7990ea93717d4a4d4f6f819202843c6878f2a8e642443187e50036299c526868f104634f41bc8f6eb22702844789901114e5adac88c285050208f2c87cb0515ae2cacc4b8aef06ae222417588652312298452f807f1a3626846458eb7117a342c82b590db2166404aa396b701422da45838ad90e260d5c4328a611a2e398447888a7174a2f740a292a92845642ec8096b7014223c445559098376389c5828ad72bb22bba713c7131c4d508e5838ad928460f1c578590590c61f945308a671a2e293434788210b82349e38987e51cc2349ac80d5472d6e0324050878d0f1e1b445e097c532020f141fc828106f2508c00d823d03da64145428a2d121234f44328b0506ae2b5ac82d423320a64245828eb715dd64260f68c871a796416b92942396d22c1c56c8b2d15e21c4c1ab8863111210741758a6114be29ac1d689bd1916243c0e0914f28463072c80c0a12d6e23c4c7ec6d71f6163d62db8818af8b0284b5b88f117821b5c1428fb0aa8f5adc06480a10f1e63f4c7a97c506fe1004c80837f03a22f7caa3973eb20717ecbb158fd81425adc064878f31fa63d2c80c32b10ba1004195833305f2551e20088af0f9e2e943e88fc7011a2994c0b4fc7821a3f1caa357c586fe10043688bc10dae076cbe258fd88023f4c17a98f89fa71b547e98bc0845f503401696fd08120cac198822f011a04e400786b30f3a06e2c7cc8af2e8a024c5d258f5ad6e0284478956baad64e82b5bd6b716b9637650583a6b15f0974c575875ab0a5672c37c30f0e5960be37d86ff2e8560667bc800eaf0f00a4507ca0f0d955d8e30086032bed5b7612e81b8ad6f03245a980a116aa2d6cb49c50f16ad597e88f8bb8ab4f2dcc585988115e955d609f81410659524e596850f1661514e59e850f1681122642484890f49500e33993d4a80300c47e9c1db2e2124ae38989bd05e20bcc68b92090d8e24644ea8fd3125623da945d0fd2d6e23da8f3c4d71a7d44063e29536a0a307940d799009fa712ac30489bd05e60bc447b40a181422d72719cfb3208d35ae18183c097df0a944244b7d855e0ef248ac2eb126520be3568e330d651fce368944c8f7b3ecc3ff9050875b345c68d9101137902b648a990281432d645f780a1015a03243de83ad105e2bb44318a5f19161fca417c7c301ce2df4a29802d005e504441796de96fb2f0434d86ae875b2d545be87c301ce0eb445788a7255220fc4168145282200c413d87a2875b1c4c446878910360eb46b5885111122b8c57288630962500c53096f11d7e345c7e98dfa9ad71e241d68b7d0f86039c6b5886314be322c3e1928b15ca45948f38afaa5171f0cb7e928a875b2df44318a5f191648443e180e7117222f43f18417075a5b9c6b5c55f0b2620fc45343ad8f460eb44574b7d8f862f0434d886314be322c35794008f7b2fbc05080ad0f1203245be87bd16be2c5c594886314be322c6c098e7167217ecad38aed0fe745946b547bd8f7a1fcc4318a5f1916524c577916530dd524e3e195a717be229c12e882d0f451fce3c48b7d2422218c52f8d811916298438987bd0f8622e445e87e3082e524c3f985dd0bf61e846e788af30ea26f42af98a72476639c2589403159e52a61878d9c8fe7218c52f8c8b11721f8c45e841729261f0c356855f2dfa1fcc945c86314be322c45e8d570e26298457590cb162a2b4c70b84b12515524ea068be5288f4b1c00747bd90c6297c64587bd2803373c57592cba2ca2c025f7cbef16b14a2e68b89bd25161cb25f7c0c9014202b45f78b52a57703c4bac52b986e640fe2f198dc9ad7373c5814c1d878e0d5c2284bef8dce2fbc5bec7c301ce17d43688de90d5a22bca0688a72552157c4168b7d303a0fe4b9b4bef8f121f0c0738bef16aa4844389886314c21f0c3c48c1d1ad6177445388af137a20b480d87a30abe09ecb7e803107f6385e57582eb15a535ae4318a670d1e35ac58a8eb5166d30763e187891782307434f901b25761e9a60ec6b9183a2c5459384b128651ef65e087c32ec61ef25f7c6e70f8617ec5f786d11bd21ab431692a90abe19a4b7e90a497df2d54373886314c2325468b85fb111a206c38987bd1c2e21444448ae315ca12c4a018bef1bf65bc47e9c57d2801385e2fd871310c6299c3478a5f191618e43418c1d1ad622ec3a5946302c20a742d186f69ad71b9c356855f0aca17543e196fd0d6203c4a0688630f7a29844d087e3116e60745758ad300825d6416b973b160130764318b150dce1c4c3de8a670d1e297c64586b90daa307445d874b28c6058414e85a31ad612c4a018ebf03324ae26b5c4170fe7597c3f98afa983b2f0416e86b90e261f0c34188b70b4e1fc44318a6113422bac59386f70962500c0ad8ebf037621641cf83a5078a54e23f9cca906e636e23dec7c331fa50ec1fc82dd2c09179609782cc814302845ac45e385fe524a192c247074502860648b531a6e0284b94982f0bc60c9405687890bca218c5308a670d1e1fcc5aa8a670d1e298468b88bd082e17d43898e610a62385c3de97f88fe72d54b9488bd082e355c3f98c1d0f7b2d042718f3f1a7e028c0f6934c8bcb0284b9483250bc602b440d886314ce1a3c3de85e516aa206c3de8a611a2e22f420b88b90fc6))) (q (q (ReplayFast.packedGroup 6 0x269c7b7868311b2218c5308a6714be29a4666868f1b022c547e392fd0dce1bf459b979d2ef22bac5a997a72c0a1ee44958b26af3b2db4c738b30aef36354c58974790a237dab5bc56731c13f1e7b78fc70892411a7e3cf6f11924d8446c96b7088e3f1ab5bc7fb0a463bc4b5b57318c060c1442f4e1d9ede49fc7b789a726c23874b288dc7001e411c381971588924bf2778c7a30f4206dc77856b7aada1e8a9b0cf6f22d61c0c38087fb26c21e8aaa3c02d2fe945ae7b7844125f938767b787fb22d62364be588cd119e1c0cbce869b1c3945ae7b78e350ff6449c0f3840d22d65f2c46688cf0e065fa4020516b9ede148c71a840d0ff6449c0f3960b049e2fc47e3d40d2ef24bf271acf6f0ff65d1a4d3cf6f0ff645ac2fa8e3510663ecc3e387c50da65c544d38fc7131a133c3d4800d2a8d38d68b580e72d6e38d4b8ac02b2e6138d67b78e35005e5f1271ac03103b61fec8938db504f62ebc71a56b7a2d61e4c29396b7134e00c2b5bcf6f22d61e4c07385270ff65adcb8a97df119a5f2cbf657158a4e17d43fd8635174629d4b8a98170e06159c9c157df907e3dbc3fd912701ce5f7c9819812afdb1c0cc3257df8f2617d47b788c925ee5c7c00780910c660becb4084470a525fb2b5bc44131f545ae7b787fb22d65276419949cac0b22544428aeaaa8f55b4467549da9e6233cbe58f1a91a710ec38188d2a4ff1fec9744a1b8c02286a8b5d6b71ede5f7c93f802b2ca252743c4886314be36048b5806b00120be40e8836d1e4d01ae007808d00d545ae0159651012601ac17c98c080d761a40078bdf05f61ac403586e70dfa028c59b91250c8645ac595549d9ede1fec3d186992fbe49fc015965101ce5274aa390470e065812aa3c01d0f2600acab69546a93b49fc0158f6f0ff61e8ca4e80932cc549fe7b797f51ede5adc3fd927eaa8f3dbc97e88cf1ee2409441f9546a4ff449c34c87a30f42615413d82790ace003c301927f00821c0c358492b8bbe2d4c5aa8aeb242624aabefcf6f2fbe0fd40868c0aafbf3dbcbe2825507e62f5abe2c7fb00625e462af87a0aebf4c0cac85643ac862c7ab91c0b3001d5ade7b787fb0d321e8434d9605aa824bf2ab7c55f2add551e33e8540a26b44d4580549b8112003aa11c09529350a463478a4d0fd2518c1488822a3671ebc48c9351062e41b687e87270c293dbe0508b5c975301dc5d44dfdb02e4aa2050d72301422d624e0c7131381283e5d286d713932f7445549c198822ea439440a181422d520d0c86514c2325468b8e250e5207244e440c9a14a18c2050c0c901421e3428696b72a8e06843d58ba502422b4c7b788630fca29845338d17149a1a3c62095071042350c0e48573138127262598ba90052283c5ff49c18b2e442a0f9cdb706ba2a4a0d0cb5501ce0324050878d034207cc2af975f282107ce05096b718aa06860d095472d6e1ae436881f310c629845938c9515a62cdc29ecdff153913a6a8185d70b621e820f9d6b71782098436a86d10d721c4c07381a12a8e0324050878d0f1e18e42fd81ef236632a416d906d0a7a218c5308a5f192a322ca1187e52c0a07cc45c885111122b1c5488dfd15c907ce4318a670d1e34f40f68ad303e606ec1b9823c83e7218c533868f1a86168c3f28d3d0e26298452f8c8b192a143471393f90f5e120c27489c9139a27045db84b500fe2ffc30988f910a207cc45d81611209581616d9604a847218c5308c9515b22cb45ff9422a0db0284be296b70daa46cc65480c901421e3c5e082db146e1e3407385fb03de1b5c36886b90e260684aa3800f0086508cc2f886320da14b411c86612f220b4c05e97deb0bf09549fa542395b22a8c596835d1d4201f46fa8a6110a2216464a8d1b075a18640dd8ba90516381412a8af0a3675adc3689547019202843c688f12166508c8d9853d10c6299c52f868f191634f40f6985f0dce41bc575585fad6e028447880c90f1a17ec5e0878f11526444c4f96e0a36702848d997c58df61a6cbc251b3814203243c691b30a5a5bca8d9c0c901421e3c3c680e70bf607bcaa396b70da223c4859942323665f1436b8bc10daa63f413d8281047a0d44432906d05fe617a8d9c5fb03f646ca859c6d517b222a27b4cbc1113e0b6c23b41a183422d62693c889091a42ca0d0cb551ede0324050878f0f1a5adc0d0838b0036551c69385390ce614cc336886314ce29343478d3d03da3da43d5990119521b54a08590190c6299c3478d3d03da29843899901115d3da63f28f691c4d64061c58bc10fa20b6c51b823d1f0a2ebc593800f166e2b4c9fa85df091a2baa693c0c901421e34b5b81a11a4e32a483b86d50abe039c2c9975f8b9a5e12693cf6f019202843c7878d0036349c3d599049a4f349c45796b69a4f3dbc06480a10f1e1e34b5b81a10716006caa386d517821f4416d886314c2299c68b868f1a7a349c0f695030bae08f42d88f850f4941b62fd8a6114ce345c3478d431a4e135ca8185d70b5e1adcba097909edf02845ab448d911241b214bc6730c590686aa396b7019202843c7820f1ede2dac5b88b0932020f1447881a117ba642a0d0c7e50e262b6c5798889083a0bac75b8a85150628b44ab89a11a7a350c246975f073a01540d082971c15642e5ec99098daa229ac80c0a12d6e23c4c808ba50dae22aac80c8a92d6d) (ReplayFast.packedGroup 6 0x2b3c0078a8f1c52006c058942caa7354e45818b0515f62b2457e871305d656a2a9ccad305d638041e38c1d03760e7415d953880c33dbc05e853900d61e347268060ac432f04af0c8a31b69018646a8aeb00c23bc65d1954080c323542248417119a1ae444f8ef12e3e550453089a110a621442b2800f0d6e1e94030805b01e2091c1cd95e115f62b246fa8a9300360de4b1055e1878e2b4aabed6e106823db229cc5f50da21ac429c940d0d5a041c2af8ba530393f761b780c29acf20447ee41cf8b7655f2088c67d2bc102f66b381cf02221e0cbef8f6f1026204444e806b017a010422488d111e65f0c42e86010c063c94285800f0cfa00742a095030bae1f2c2c48741035a6042be1c85f14825034bdcc5232fd902f62fd81ef2dc2217c020816d017a003c35b81b10f321d026b3c1cf113a2f36be185f52fda1f3488a818984f22eba088cf6f039e227403587951ace218c52f8d8114ce1a3cbef881310221f8cbf48bcd0a12286c0888b4116da010458f8fab08922904c214111913a3dbc408881300d61e546b397e9179a142450d886314ce1a3c5308ccd0fc6484c02094310e82077c0e9800f0c06044435886b9031262c2a18c7ab24921e6444981070d721aca0c4cf6f0876227403587952fd25ee444983c50f5650c43a081d3046a55e423a855f031200c2bf9c1df1f32224a5e6cf6f0bf6010435097ed0a0a2f34c5657ed8ace5034c5996509acf17d46b397e983ba4452befcf6f00d624aabe2d823310a003abccc03f0aca5dc43d487a104be06dc3e5800d0bb65f647b68506aef71b4cace9249222a09e43d157718aca282ab12d2492e8d4fee2b28a80839f3dbc0e7936191a2418446652a5808202d417a93fa9dc72f2413d8410839f01ac479878f1ede3b8c3f188c710c629845338d170d1e073c5b68b650e26518c3a58e6103da135c50d9360839f01ac0e78f6f1dc6218c533868f118e1f8c479878f16aa5894a0692a4ac4b148c35c87e314c2299c666868f15d6221444987ab2ca24a969528b52a5fb0dfc0e883329e3f0dfcbcc4ee380d63b8c78f4c078abe301a78fcf6f25fa23520e7cee300d61e3c7b788f3039e2db45b2886314ce1a3c8f68f1f281a23543f192a5a8c607b49b04f1fa3da2db45b2886314ce1a3c2fa959d05b64a943f1881328c601040f68f1f26c20a2413d8baea6c30dcc5208346a54b47b446a41cf9ede01ac3c78ee311e64bf40e7479f85b611d20e7c5f511aa204c0209361281a37a49528111020e157c3cc879f001e00c40e782db051611a42f1536191aa204c020959d05b61ae42fa886314c23334c2c83c51e3f0dcc23a816702ca0d2478f86b6a5fb23cc8f6c43922d710ec0204ee380d61e3c7b788f322d600f41b988d50bc616dc5ef86b72e7a04f477197faa2d7231cb125039805a16444174f1996622d046ff8adc9257589446a406b96b23dbc0358f1922d601aa352c445001e1226301903880d73dbc97e84890ef61c0c380806b0ff61f0449593610f46608cbb891ed2fe6097a035cf6f25fa12243bd877d113a20cc41686fd0e061c043d187a13046159c352869b2ef6218c52f80411b02093cbfa806b14dd5dee2988a6ea5fb3dbcbbd92fcaf3b0784ace8530aef73dbc244889d2ef31fec3e09746a3d722148f557739bd24aa40b79736ae8f5c843d19715a6da1d023edcbc10fb64e9a78ccbf1197a20cc78c53eda7da29da94fc5652c164a7c5d156c78aca6372acfc2af2b3e1a6ca264fc791b23f1ab09d77b2ee5582e7d98698891312245ac556f83b62962aa3c8e11b7d29b61ad8a6ca93b1104b0953838fc6300a34ed383162d06f634e81bca7072d7c59498e7167124565878b111596177c48a46a18dfa05cc0b786a10d6d4bb65858af515ba0f1c1ab82eb2d8d1a86b7086a09c3b3a9ca5549a78886511a244c4891ede1feca4e462f94c23334469862f15c5234ebd392ec8c5f297c6c08a61199a2bbc5638ae115ce5d1c5ce4539aee62102269d4f3008112267b787fb0c5e238446984890bea039c49584d31746269c02097f30a7218b24d3cf6f11c21fec3c9936105c22122420c5f50d625cdc31a44d39ede238449587fb11a61b4cace84d326c21744c328dbe8c5f122442087f31c3a3dbc4d3848910824e0cc7287030e0224ac3fd80e72a8e1e24020904703ce1034b5b85f5001e55bc31797f4aadf10343fd97e9119d551e3c985d510920b5c02053839ede3f1c420c48901ce269c7b787fb11b220fc70e840d27061e4cab787010e06232482398e52d6e5044020800f108200c404792a890832104aa3824f319555be7b7956f2e2a1a64020556f9ede3a6e2238e9aa7073dbc46c89a71c3a103424480e70f124e0c3808703208e079cc7296b70082149c2fa800f2a8e00c4317c10b011e18bc0a586730325551e127960aa70712242938e1d0bea039c7b787fb27065034358981d2e6e4aa29c1cf6f25fa1224ace8f6f11b2269c70e840d0f121fec89381e72c16093c41f971f001e3c6c2fa80e72fb2159429486b700b618ca71ac4411d35387624485f51ede38d4ace91b531b65adc5d18703270512267b787fb1c3a1e2424488e105c2212449593619f8e1c042ea492b805a55ba244cf6f0ff624ac70e87891f8e1c04381804105ae212424485d5049e551a7e3c7fb119924ae9b08e1d0f12)) (q (ReplayFast.packedGroup 6 0x6194aa057a995e22afc56c97fb038e17d4583835326625ea48ef4e0b96b6382c5a957a98d721eac073862c8be307042f84e0b9c1601848af88350f22301cbd48b36b0cb5cdc67257a9aff62bacb09c7ad0e26083c44288d314ee29e45388a23145a0a444cf8d0715a60bac0e081c912ae17a42f588fd11f225f44b581f50e9e1d3427185a504962be4494841b23d5382e8af8835167a20d45b08713180e2b64b7a8b1b15e2018448a8791041e17d47058eb51456345c6668e6130ae1ae46f4862d255219d48524e0baff60f4c1758713110a17d43f188cd11aa21b420b84492c2618b431986b900da62c4bd48a770536263c516895706321d3c2f485eb0382382ac2fcb570a1e2d7248ad15f00c2301c41a97fb122a542603085fb0d425b8433580bf0182196c27a84f12a120104007886f088e3a62350c5fb0d42018248ac91516b62d4c3c5985b16ae2bac3d6878b11a6221453b985f29d32b3c17594e8b0bf1c4c2ef8e1712ad616e59698bb15c924565ad8b53164e2d5c57587ad0e26234c4428a7714e2288c76f8914a2bf20d45ad915f16b961565b987e516f5614e01e985ab0873c6455358418b221f82c15ca1b02221422c09c3831dd1301ea3d8c06b0230bd401d8435041a398a603c0611846301abe6c2f929a1308e44e837105ea393490b86030c021d040ec800e8d4355dc43688d1119a1a84a788c22aedf609452c573589622c826bec5df09623ad46be8a2b0f621ebcbb7569399d6028c921564d85ea5f346278e6302e65c842254c0796b65a4c41a8061180e1e2c5758b5d16a65fec5938b570f5a2c5458097351dbd301e5758b5300c220d4b498b5d1c9a5fec4428b570f5a2ae4580964d0fc6235460384492a8215949fd802d105d5fee46f8dbeafbf06ec0368da6ad2720d48afd69316a5456e444915b12ae457a41acb5500c2362c5ae883516b5526672c8aeaa4d3199cabb483595d6018441a85f51b161e1c72cce4d09d9384e1ac8e589aa312c451882e91266287c4f48c4329321852518c4b1065a0cac03681bb1aa127d60d6800e906b01846c58785106a21bc4368833105a55dc3c38aeb09da393430186010d321e8c007982324d2313c05a9386906b01846c5878715d613b403087852fbe5fec5758d8b2e521e1c41a8b151a4a393433d85dd0c061804213c2f506e22ae459b8b271602003c27184271a7e07b462780a301ae02d4320832f208e27dc0dd87ab13e9109e2719161083a0f343898a2b1462345c66689bd1306384ca1e8f3b1bee1fc4213483580c25fec1c1878518d60bd4726867b0c0618047928507302215943fe8699106a16fac08c2f52cba6012bfdc0611b161e1cbfad7eb2fa155de2fd95770cb95f7e030877916a55dbe64a976f1c6d490e921864103da27dc1a382e913795dbebb78614aaef196ca279576aeef1f74c84576f82665e1aabbc6ad2aee1adab15c0450bbe0f34442889714ee27b453882eb1bfe24cc38d9092abe35034c2986b0975301fc5d4557d822e0102030c06116b1301e34f8c07150153de8918b3ea79b0b043f48e8483af1f7c0eb8740a54b07843a04cf199e222ba8ddccdf115e1d04142840a9fcb077cbd846ab8da221020f7c44711a9045e22488d4822300f40058561022e1ada05ec363151d018605e806b00c21e3c3e48f6f113a1d044658a070f4e157c3d18813175e359c3ca950303de17d42fd86ab0d3e142c8dc88a702220a14463803100820504af84f47a3721ac4778c2850a7304ec01841ef817a01ac030878f0f9222743a088cb2799018605e8f6f00c222743e497e92ede1d045e0965103be074c8dc840b02765dda030c0bd1ede08bc7b780611026204405e81ef0a7255ac46385fb06da4a94bb145399ede02f403081ef0bf60854301860110ba204429c8ba50f321acc083813b3082231c45545399026204445388af118e3cb4020800f311a636210ac6030c022f0434f87d12c5507be8dd80bd03de5884ab541ef80c23bc405e8bc10fa2039c368806b0f1a217c17482ff060207bc29c9739042a2c0c3898b04842b218c53089a105d20f1c5208567175e085435b41ef958e2b84007835703de3f92778c061109e14e605e886314ce1a3c3f1885f17821f440738a411436135c3a58b54873703040204061817a3dbc030822f91b63d1a030cf6f017a14e4035878d00c221743008603119a2354778839b285a2e9400781d1045d50b6bc896fca61b15e4c15439b9de2218c5308d17082e180c2fd8601088e112498687ab174a1f44450812125fe50b4abe8b0107360d441ab976315aa2b5c00d871329ed0e6e4318a6b121e298470b89a10bba26f41cd973995aa1c4c56b557d95da2bbc5728ac715c22b9c38989c106ae0bbcad4542d90c6298468b86030bf618044278aeb285a0d44bb1801b29ee54e61ab8b00a9ef2b54007872b03f65ce2a16cb0110a6218c5308a6b121e2684569839b878e114c8c4817b00da052c07886ab29ee0e6a986c8af0f46359caef827b04bd3bc65e0869f141501867b780bd00c255acb108ef111a93f965768aef15ca2b9c38995a880c33dbc05e806b0f1a218c535890f14c2018429c88cd11aa111c224957d1de2105c4d08d1b192a1ae45e086d7113e228cb8f8fe503222baca9c942d16062c1457d8ac915fa1c4c175930ca85b0d441ab8363159a) (q (ReplayFast.packedGroup 6 0x3a449ec8a772e4e4c9c4f6895721962ffc38c871b11f159365758da300c2109c63a88df06ee13b4bb197c2ac57217c6e39132921b243474855338cee54ca79dcf3b2c09588603e89ed131e33b4864831aac0b1f0439d873d2acb5d9c87b487f872221fa0d2c41d0349368e5ad8da316a948d6477948c9e771f0439d873d2ece07740e995789b473cec21380612c0a2bac03084271e762c9c44297a7166e2c0470b8ad3162a368c77686b9281a30c40dd95652127138c2ef898f1b0a255c18c98e70c821c6438d807702be424a776c4e30bbe2214c588eed14ee128c4f68d851c52639c320815f2c55368e03e8355246a368ca5a56059c9a180c300800f2adf0764618556594ee5ba43d5873b2a1b5d9c9b0d86d26da1e9a79dc06126c254249b0837105ea4cc47788f3b0d61542633b838910f54d86575936100c213b4a688677294953465938a9d1c2e17c6bd38b0115a617c45ae54798712129a9b0caeb1b16109c03094792f4e5364be186030c0253444fa93872c064d84438923f098e1ce42748d670a16151aa68c73f0e7a12843d5960514ee524e4f69886a8f30dc425393ea9ddb3bb4c58518f829605a40c9516d8722129a0d2c3cd05d606928a5cb3b15ae2af45508b190bbe3c9e1ac916c8be310740d24427884e5fec5ad85f106e22d4c2f8806110f651e45938aeb16aa484c5ab8b010e261eb4a098a7714463b7c6838b151bae06ec33b85df12ae0ba4778832b065e3c9cb97808d0c061b943584f3b8d6e148c2c195872aca1b922f8d4790be22d548c7914b16a62d5479d835115d62d5c70b8ad3153a1eb4a86518f9e76524c5a94f3b96520decc2d45f196aa534403094791cbe55dc33785f116a62bac9098b571602385c5698a9d2f4e1eb41aa918e8be3534431c94790d062b945948afb159a2cb4bd388850f5a1c4c5cf82eb1e7629dc54b8a23131e255c1aa92051a0e1ca424385f0a9a351e45a98b2716aa524e9098b571602385c59b8ad30e26177c9298b9ea8f3362c213c4272821448e8918a84a8232d6c915cb5330be2d528adc383071a5c6279dc0611b19370ea498b28884f48ac2138b5b164e2bac5ae8b01083a0f341b88ad31c2e13b40d283911539109e9158b5b164e2bac5ae8b01079a107421397eb15a6385c0d2914b153906961aa807d034a09b2213cb5516ba2d4c389922b16022d6c9098aeb164e2cdc2ef842715a6385c2468957150629dc8d5932722ca5ba4a1e8c790fe21bd4a3c442780c24fac43d922b16b62d4c5938b5516ba484c59b85df0e26370c33b8b151aa2503421386b102761044386800f05f60224ab7832e884f2d543898b5b24262c9c59b85df0cee2c546a884b109c62bac580841d079a2174301915b001e3cec21387e303a23b8c0a2832e9de33c0c196832f2e5e3bc29f5ce4d26630bd43018601270e27d4793522b86ee018462d4f0380b604e404e4dc38a463c0c47495870d721a0c5aa8b5b16a62c9c5758b5d24262c04c7591350e260f3420e8dc30b4e29dc53887f113da267c8d48e1706e20eaa8d4c39f12ae056c2ef86f6a2bf19bca5243ab85d221641d5832c9e07018443b837106f65f42350c7130962398a268c5910b122132030c0610d4213442fa8f030da221b43188de90c5a04e45d280e69ed32cdc4f88a9c89a3134435080611e8b235c9b04eff90f2039433d4ed991ae55aa268c6a100c235642684dc9817e4f0a6acc7812fa222741b88e4d0c06180400782f503b25344b1687410126337a268c0611ab21e2c77f84d10d42457c2fd914b2aee21b47a286b91b922d4c5ae8b550fca2c9c5758b1515a62a74580807d1d6e2fec76c4dc997821b5c36a837b1b9232a416d8f6908fe10d40c7515f96a601846ac878b1dfe2d54350888d0d062d7484cc7e5164e3f4e58a8d7d166d3bfe0308d590f0e2d5a731d1a90c21356626897d0980f2ac4565933115f128c635c944c89a313445aa45d991ca3f4c6ac44d19462301c03086a10f1655acb10940d09a22d4c35080610f162d7457587132ad6588484c82f5122a1f945808eb7150a288c516874d03da313c7318173089600fc2ec8dcb0f561f3c77f95f89b975044b7e4a31980e5fac03083870f161a8448a8b610e2601843508915165a2bc45ba888916360bd4b828b3d2dea28c4b49923b08121b542af971d105d20d648a8dc911ca0e0c6e584011ab22f046cb82872b0a20d4195509985ea0dc46e488e51ab216449da82871781301e03086a12fd655ac43795632ad6245417a8e4d0c061804b26800f0f9e2e9445093b5065a06b40499386922b238cb658bc12bcd20d602e809c8d432d5448a889d179a2d6c5758061122a1e0455c8061106a301c48a877f0f02426435097fb15a622145ab889d26c248ac437915f0fc6204c463881120e6010428497c30176286c9c3800f035a1d043d59243a5ea2c02915c0610f020df48af8813118e2044c2e9072a2bf01843bf88d52f32550284ccc0700c224543c097d09c1711e423f843305c924fe49f8d7499230ba442b8f3b082e42649214915922a54248af491596b62d4c0308835180e245470586710f165c64bd487ad2ff661945568ac715c20d4c1ee922b192229dc9f5586580c25fec3d687130f1619c42fa88d314ee29e45118a4d1cc218ccc3298859cce2ae2c32caab159238e43f188d50892) (ReplayFast.packedGroup 6 0x2b4c6758175008216bc2de8b5b19d6517c17a8371110a2cdc2ef8f23162a138cb494f238bbe028c3c2887b0cee18fc6b289f7035a33341068a1704424f5a693d35d084d285ea098b00921b077c6b244e989d22d6243fc3792d1117c63c3887e89d35bcc6938b5515d62cdc4278855121a13a438985f1060e13b480f901d0dce285c7bf8b5d14cb42ec5ab4a17860e13b41c68dc73206217c17f8a65205917c61838b530ef213b4474838d05c23f6c38881771f2913a65758b37121a0c1c50b84ed109e215438986e70d0617c444684e91efe3c8c3c0950c9e472d9c84c8b6089d30c1c2768b5d16a62d5c3c08eb309d22c522f8c30709da2c9c38988ef0be2636c5a94eeda1762d722f8c857060e2d6c2f88a9c942f24343898307142e61944718f172ccd285e18384ed0f0e285c7bf8f3b16a5285e18394d116b52436380870331ca1c0c380890d0e26235c0208b530f92204cb9088ce921b4d745938aeb166e1a0c4868b5b0e260c1c3418b5716022d4ca6c8b15142e1b1c776490d96b62cdc5ab8b01153a285c363890c9097212c79188449a4f349c5aa57a795064592891c4472b3d349eb799123166e2bac59398eb2f4e1b9c2ef8b571a4e2d726a2cd45112563ae381870131cb237c02094ef887253babd3caeb060e5e9cc6e58e18f0a31d2c6ec8e931595e9e3808703008210e4acfc8dd1012233a891caeb2b3e2c9cbd391229eff19dc00d878b20921c440ba816b1efd448e5ae8b570fca448abd3d6f32f4e1c0c3808b5b11ae134ac6dc3911ec93c563c58f14ab3f567c57558d98f825c82acfd6f32f4e567c1838b5b319713b4c60c8e31e2d567eb7997a711ba1c0c3808b5b008220249a1d59f268562ee1408848b0cb1de4c3258ad9e2e13b2c14c7850cee3be2bd3caeb315a1b9c59397a730522cdc44282eb0bbe26f44fb98e729b22c52c14cb0130522214175893316ae2d4c5388b9e8b17162c2eb587780820bfcaa09876b15b2bac37382eb110a4d745938b370bbe255c542985b960245945ae535d8e021c0c9ae57a7af4e60a62ef8b36af4f0c1cbd3888505d624cc4c5985aa6bb23742694caf85b607749f54a178e361c6438988850bbe32bc3da82c71d2a29dc53c8a711b0a29344cf935d0c8218f44128a170fca5492412c5a70b32209250bc15f0df2284450b8951120a465c20c9758a6bb1d1ca1a4caf910a0f1c17598290d8a62b49ae898b083a32bac14c885078e0bac2ef8df114ee29c44f68d85133e2ffc47e895312fa34b48cb810102b618fa9aec885078e0bac2ef98ad120624644c5898f12aa25e447b899f1b0229dc696919722de4d74c1458ad9232247447b896700ee0c5418c8353039960a61e38885112a25dc2be82eb3052056cc51c41b2eb160a637c8a11142e2edc4828419234935362e98d4c9a4f1f94693580180fe184abcec7b103923102b79c42716b14ea62f093a8a7673a549d9534186a64d02b56d8012de557ae3e495eaab6b0024ada53318bf64cc26e4c0091b9122964528f8aaabf1decaaf558387fe560ab40c3852d5958362f0960caabb0c04b405239a1f248e29e4c3012ab946ce1fa93c89bb75b146ed514f8f6246ca82bc5a720ad374e4408dd280af453c02b53b3910a4ecab69c5f52f3954d608a95349b470dac6d155b5ab6a04729edc6f327b545862739160a21b22248864dc986023722b0dc4a72da52296452961aab0700acac1500b860e402a94fc701253d2e5e5ef8b96ae7f1804c5156b1801a5ac2b56c5f32d595836441960caaf71bf4abd54b585d652d28a2c20b2289431e6ed90c6a8471b4ca1147bd80561ef24d3c813134d06ae38d81aaae570bacc14571fae3e50326b4c8851ad15be617c96f8a4730a2491c55af8bf256baaa2c5f32a895aa631c96a8a35f0d6c8d753c985ea4f229b4c46526d144fe105913eaaa31b44aa8572986d65cfab16c5b92e55539e17c962ca71322ccb94532182ca4c8232ac65527114dce24a9372a1f30a2487c53eb8716539a973c7e925ce1d327a2c7e717211a663e086989997011c6964427a7d65fac5758b55315a109cab1806127d662ecabb866f1e8a2d5c3f28b2716022b4c70b8a9d078e3adc6658deeb17717ec335865d10f60cdc7b653ebb15a109c7a293eb0d060184446950d16ae2d5484cd09916a554363e4873b2a13543439e53eb80c262eca8493eb3177109cc56806131765364274c7c90e76131c27487c90e76131c6cd873d097a371c4fa8a4110be4e1cb01837b10e2281c2a38d5b0b7648cac5dcf45084e558cc568b5516ae2d4c57587e50e262c9c569912391120bac8918b009e8b3d145ae58b38f92232c39e53eb86e24faa886c41d1d6e4434bac571d8c061804b8e860118613efe4508fbf24753d66335865d1eb2196a891ceb722462cdac56cf45084e238c48a8f172fa161964719864b11b21347ec85d49e8b3d142135865aeee1f4c6cd585f929e0402be1c5fb0cba1f0442f873d00c606c40074da383be52b42368244884f109c6d185fb2f85616e58097a99bde2a72b26c38327d5368e03084271b4659341c193b917be5f0abccc1df29594ee60ec93b8aec71cfc25e961eae33163439d564d96b62cdc5698da300c2109c63a88df23025934a6c97d116ba2bac5aa8b27203201846e397190d725034618971d83a6003ab8cc2eb0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x269c842511b8d96558c86a941097c315945f050d58d96218486a85d8a2030e3c25350d588560bf41bb94251b8e0d1c00781b524ee0fbc9244fd783be5bda76cc8dd1e41308e58598ef16e51b2e43085d90d96308c7eb82f704ba3b64b6d87fd0082044c1e091012775414621f80bb19d539262ef8e489db31ffc12d96da9847308c43085d90d96414476c94f8a1671a940205051984621842ec86cb1fae4144a084dc39b862caa828c25d00120bdc1fb8f772df20f040868ba52f765f548284fd790c2176493186ca9f2b18042b38e832f4661b4be795009ed31f547a94c2390c2176461186ca9e6f0bdc0ec96dc98470dc461193b91a3d35f601581e11865347e5ef8edc997b0e2460f4c918f020e1cac64c1f85ee4eec9de832d03c2024c0184bd18f924c144e8c74101ce1cf2365c6cb166d252635183be8d972d544a488610bb21b2c4e88bd116ba1f8c17e84411b8e5094a234bd18fc61f948848b570f821a6439e8cbd0f421e8c02082790226307cb6f8603060a3e547db817531c527463f198650f9227443d087a32ece095412e8bf88d971b2c58049d18f922f443bf91510e7612f426397bf17b23cda365c9d1150a29dc52589b5164e252456988610bb202a43658b5d17a22d6c6be8b9c8d9721842ec80a926be22e445d93270dce105c20f8b9105fa1b2c5ad848924fa3ff4a1e86b90afa1eac5db82612e1a003cc62885e8d974d7c43085d901524c9c45d841f124a277c4ac8b9113ba1a0c446986516ae3f5c55c83531c720b2441385771a3e143427186cb19220f641ed8bb6992311646488f690a7a215c4f48c4730e532462ef80c506fa060c648807f228d1b2e36583db31493f5e3c092291fad42061bd8ff49f570bf41a349d196022b4c59390b3145a36144e8898f13da177c4a4915316ba3eac55c835318e6420427198e71aea4b1488d87510dea215c0f890d52cbd420638f8b1529b20d4c4c789ed153a621c6ff8579210212dc17789c521aa447c0144fab945a361443085d91f5621842ec8b1529b23f5a8a9c4e530893eae2718fab2d261d42859cad310c217644a48bd116b6454c43085d912922c9c5e88d7d015242cc97a8ab8a16728b43c090b3072245b458a84e30ea207b4a60515395a6454c593894916ae2ae43bc986506a62d6c1ee92b729b2581295bd6211539454e56989490f0221842ec915324535364b8e8edca2a72c9c4a4878116ae61945ad90b3953a0f741aa9620a10b0104381844511a13f5e76e837b320535f63d589a71ace56425e8c8d722a65ddc5ec494995a62d4c5808b3716aa593459385df17a242ccab8888d10c2176434180a916ba1f946be894915720b2491487af0f623f5c5258a85104e4d7cb9393270b92107c5d34fd7838e0d4c3898a2312ea263c4ab8fd718fa087c17784ab11ee246495b90849293223434187e51fa635f4054878b12922a1445c97270dce105c17e8f1506f621ec1a4867732064cf41de88a30d6125263c5820f01521c4c2ef8949145a255c7eb8d431a7a0bbc27281ed11ee244c1bd9689003221ec0518677153a01f41aa80cead27028c0f6968985fa38b2b26cbd116ad56c63f292290f621ebc16483530e26288c4ba8a2d0e5a4d646a18d0318e6120c25a89bf138a249447b802908420bbc1ed8d22a45348a473350b3aae221842ec88d7141f283c85988a6aae32f44ab89410ab230104a52c445294955c65e888610bb253e61db94d198265294964c041134f269c18281152591529608998c30d49515690996e88d4b00ec38193d70d49514e33b878b29494f5e2b381f8934f204c12d89a726bb159c3d443b78e024c0c2b2881118562f7cb9e86b70a4661041db87a4a3bb630c0074fdb8a4661025e8c8610bb22f443edc8e30fb64e925e8cad316b62cdc7ed8b5d23ba2c9c5a98881007e00f443085d916020bf45e886b92eda15943fe94251856003a8eecfdb10c217648ee8711203a05c40ba8177264b0bf41a494f9069d47765698b5b166e2c9c7ed8b5d16a621842ec888116020bf4a128bd10d722f94007825d2ce20f0c96381132b61426645e88b9082e1f8c9634bd18bbe37c453b89ed1bfe2a741be909917a22c5285dc37d213319dc8ee4fdb90c21764c6488dd2f9656446c54f958076044c35886b70b063fb437283c1028e54d460f4f89a8a62ce26e1cdc316653cee3c0922c9b9b1de4a464d27910a22245bd4a65904e1ebc2e44915b0762c0a2ecc5d916b120d63e488cb316622743a045d989d224545aa8ad315d6176441a8d2716b62cdc5938885084e1b9c2ef8dcd16ba2994a3c964c9b9b1764a084d2791d220d42138d270e22460463a8c6b1e2e1e1433d95832c15349e69384269ab327b43094d2782ee55c241ac4270e021c0c69345d99b9a176441a4d2791be10dca2f9325008124565aa89150e2613a46938f3b15a63e245a98d5931653e2638988ef16a6308ca464d278e26109c693901d1e562b4c5a9877906e20bd4a2f93b92b1a083248acb5515d6109c37384e9164e245479d901d1e563e245678b4315fa2cf4a2f91650fca07b45428a2d0e993e2679d8427203a3cac3738ad319d6028c5ae8b0128aa45927bfc3871f113cee21387030e022b4c1b88041088e3a64791cbdf1c99392e64a8ccd137a392c1d54915884e349c791891531953c8e80e8f2b0dce) (ReplayFast.packedGroup 6 0x5cc62fa8bed8ce245ca5ded4f3177a5d7c4684bbda9e611245f68bbd11995c7650d8a75001d234e469935b158d5c4e4c687a8a4d719d4935539bb08e2bba631c77f18c54966b898dc7273617d4b8e8701001e158492c9514ae3b42449cd88df2ff610dc1bb86fd119e405cc48570d886e0ddc8394c7591be31d29cdc8df0e064e6a9cfc80f273d5c1640693faac6f140c5cb553584060deca758f4aaa034adc24c8b9684af0edc12b80e69fd758dc52c4ce5901e1ea2088c6b70d5a04f40884b95876e081c5ca8703088a3df25cac207076e3fac5ca8ce50e024b227f5c4410412589ca6098090eb92e56103844105fa0edc7f58b950e020104b14886f2ba13fae10383b71fd61c0402088172a4140de00680410a06205c81b4a51871229429c6c817001e13cc3ad51b5aaea06425cac3b70ece33941db820720b6010410383b7102a2f7c0078b951df65402672c3b7040e416c301811519ca010282dc4432aa93fae1038feb076d175e2c485d69fd7003c73f87db2aaa010273fc81509fa1d6a68fc76d081d2f964408e7f11711a9e2dc85bd0eb5095e2c7905a840f2f9410383b71dba217430085fb0d4e347c12b81773185095e020825707861f6c15b87730a0640da615c2ad05621d725f2c207076e633476e8b1b84122f7a56ccad9165a5c145b08aa3157e3c9c58d4a3384aa1f1c3d143b5801e159c54043af805a3faa103c207075e0edc708880d1855094612883c0840f081c1d78bdf2e62217c1da800e8fb72e5c6958c2f0eb912265be9534875f59c4103c3af0fb612241db876d040e200c507875b09fa4e32207c8e918e9081e1db876d081e0c0c3fc8206881f1f6c20783b6914b1264007440f89125c347d9800f021a2f7c65943af876e0ebc452848917ca28cc8da840ea60b13dcac04b9589fa2e528dac80d258e423427e800e94672f941db83af114a5c74452970d0f964924519810d26f621743ce86b6914b229466ec8e519b92f961db930517c938462db85b31c452f968da83af29ae2f941db91dd1c222f3a8dac3af17ca50348da83ed3031535e47294d6ae3b3f6cb864949901a36221d7c3af12920edcb8e840f9faa103c7ed571d875e4c141db544796662c8456f8ac515523c9c5b3530597ca2034a069446875f25241d793051fb60edcb86d1dd2acb4d1c0205305875e12241db91dd281a003c708ce11258d0ebe20783ae840f1d7410381b331a601021d7c3af10ba5b9c3e7855f115e637c35943af90be50ec1d790c38fa222ba5cbc75f29c61d6a4a4d459076e1d9c4a488ef09124c1450790c304122e5a982c94911de430c89491dd2e39430e1db8767218631a295bc5b70b661d6a507c75d0b761d7a4a4c3b70ece4c1495b8bd1141e1f248a895651146281c4a487a6a56f4adcab2c7c923721cec2638bd8a60b0edc3b3930517a21f248a895650e754c161db87672d624adc5f2800f2e1a1f7c98257bf86f653e2bd1d5b31f661e92bc6c2a507755ba6b748aa6972f5e345cb4d8f910222f46c78f90aeef4cf41e1576d85c609dc14083baae7f0a1c0f4573d801a438ab8ec4891dba030cb9f56f984aa49243d356f3803e09125d9d6db17661cea7c4cf8916755ba65508aa30a1e2a7a48ac91516095b7e9808452adb71cfc143873aa3bb5ab4089848923b95ab601d803d27ad45ee1c88ff4a2b710c4468514791ae109e22088d0876f0edc44e86fd28b2109a7cacff330ad22761db9147084e1bfc37d8bbb2ac62274788917b22b63e52b49cb750f5a2d9ab44c07d063122765dd9563076e451c21386ff0df60ddc44e8f9511d241ac020911b85b210cc88d4f95808210cc3708e99001e50942b38f951fb65e6cb26c02d00561f8244ecbbb06ee0edc8a384270dfe1bec2fd885f1b8e0bfcb26889d0082003c219856714361964b44564dac9a0edc2fd885f05fe2eec7268377228e109c43d90e30c9e5d9cc0684332d130d34156965f856a1ea2b26c3b717760ddc8a384271fea193cc174f67871a23a47b348a591ca2294a6b522981720df491490d8ac0b0b5c5fcc1ff04852eee5dd97eb076d2eee1db9147084e2fe45dd91472fa12eee37f86fb0f0e0dec5dd887a96fb2df41e05591909a210c15582e2aae3151c2a285870bad52661c48d8c9bdf2bac5938b01153a2b4c1e38dee9cc31e2c8af4dcb8e26310439687ab0942372a5fcc3b717f2451cbfa4bf997f223bc1db9147084e1bfc37d837b008207fc730864f10f12fe61db85fb17f219ac9ae9147293154de102800ea6bb0dec7b04bf9a28e0edc2fd9499076e451c21386ff0df60dec5fc8bbb8c9e2eec730c34b069a0bfc180844b055e0adc9ae800e97f30dec1db914717f2109c373887b16a62d745ab8b55242217ec3f2871311722a145118a2d1cc21d2c26b8a1b0cbe217c1a096ac97f3109c37d85fb1c9a1f24a868f6d2f0a227417f869b0e822fe414291b8a9fb0dec7b24f7b86f63deaa7cc2fd087a53f22c9c8af0b262f62982c73b115e13045ec52b78dae2f0466f8fc4a4ef0a140f54415851210526d8c0b91b6113562c784d4a45334ac1a55147a8b20eda88dc47d08ee05040c750d588560eea365c8e931c10ede1db88610bb21b2c17e842b14661f14a9b8377069223a463a8c6b284a1e1400780b10cf54216b0c88a4876f435436588610bb2558c88d88df076e)) (q (ReplayFast.packedGroup 6 0x218c6088b5b14c23334409870324b21eacc118a56943b0ed45aa462f90b20e7a033c0c900ce2d6226dc98d099e1e942c38dca80cf17d4726902709421c0403387fb076a032403592ab180e1bf428487030dce181c9348a1d16aa2d6c0208b150d06218c5338a5f0c5e1a3c6c087ab208e003c26d8afd09c63cfc6fb80a310aa1d3c223830117d5136e431862f10c6299c4e98a611a36333459b8aeb15a6635c26d8e0106ae15d443e827123192876b5b8a1d0f564b244318a610c5e345ca838b64a5932c1456b8b6d0c5e36da813c70100ce1fec1da80c900d64aac60386fd0e061b9c2fa85312592409a955c6d32b3a1b3c34d8fb30baa42763d28277108d409e4318509143617d4976862f0f56404e8238a5794ae003a6e5c2a5108d295e2fa909d2551019e064806716b11cbe4318a61199a44d2269d13516b5019e06480670e021c0c47984d280cf17d436880672d8a229c4558ba50276051435a898d2555019e368902701921bf41da86e70bea232493480670a621cbc4c68b55302e609c33f886314c2345c52b8b172026372a52bcb371e7e028c17a8a3586de0d22397d3d73165019e93488c511921b4438086fd0dce0ed406480670abe1cbc33f95510156295c8dc93d7028a42ba397c0c9076a1b9c37e87010e062324462926900ce157c2b385f50e5e26343e48a348e5f4aac0458095174a603a033c6d1304e19fc58a8b550a122cdc2fa8e7310c6297c6c08a670d1e274c53089a11a2e031436898172556128435a80f109c63cfc6fb85151ffe028c428885510b217ac2cd874f03da0a7c1a7834d1286019c007837902ba1e843d48a1d0f56091c1d2872ea4d3269c5f84fcb85b63f2a16ec2dd03b60912859c02101c942be66f8031115e0a1439e505b812e0cca809c1bb2cc52ff64318bfd2a0d3dd61c2958c9823236c7ba43b5876a1bf47be8c112e3e404c857905b0eca5de431297c2a15f0ed480985f5253e1bf47be8c112e3e5ff485786d31f665c8478d50afaee63df2809c3b518221bf4809903720b73df42fa8ba30d625dcc0b793d70fb5404e1da86fd1efa3044b8f85f52ffa42ba608c80b0dfa416cb638c1100812ef65b28add24f62b0a56ad6790cc50ed640583b515aa2ef4369977b206e582cba49012977b2ef456a8f7d2e3e202c2fa8ba32ee6140c809d3d70eb52b562fa885f10161c043818a5d15aa404c281983127ae017495443b5977a17d41da8f7d2e3e5ff4857929f0a06537c2248d2aa15f3df4bb99037901623347be80c92b3a1b44bb8926922d623ca1dac80b0e021c0c5f883b52a42202c81b85670a06537c69582ad268a20cc3d1503799ca406c1579344876b1c043819037101629745f88bbd019217d49f785032166002c2b390af07694fbec1f8b96a167140c24990b32aa14f5e39980e6a4d3205caaa88cd087223ca603c8d90fe52b563808703206e301c2618ad4a4b360d457552338b0a22ba859c5f52c5a124c24c9817255542769f7862c9daf062c76b4f598baa211a603c7030e020324b6d873f172e5b4c0f18bf1185a080484b472f8e5e2bb25e6ca4f15691cbea8b872e977b17d442f94cd134e0c14baf800f17e24f5a56ac7010e0658da2e2c8dd213d170e4008c20819303242fa8e731016371c76e800f0ace40b450594f32246567446b90011bf9079e101963c819317d406486fd03ce39cc7ac41e781921bf42fa8edd24d103265de88dd11ae49642fa80c90ce257f42e190b31c9a079c1a8837d10de580c2e284a1179a2e8c98185650d72105cc798c070e021adc0788ad4980f2c2c5618b6515ea427456e4ad595aa301c5708b0319c62aba603c3dd30b229c44cf8d6915d52f3691995708b8b079c1be80c90bea393433885c483cf2ef406485f51c9a39cc338925910f6079c38188c9118a1a945e68c0709765a5a603c6332d1e0c0402c8348979b2f3425d8537001e022c0774bcd8bea297431645c38efe5cc215cd33d069d079e76e8060819303245de88d716b503260648dc70bea39cc5de81e7118a404c00741e7977a17d442f88d72166170c5e640c98bea2ef446b90b303ce21c406488c514ae2974c1340c9977a235c1b885f506f623744388351057242cc92c80c90b8a1284bfe898d1d1e4004a0686b705d21f8c35c80f131e62b546038b0095ab2b1cb9c977f15a9301e13083dd30b229dc5388a23131e267c1899517110a611cbac972b0832091c0cd82650f4e25f43d5896725ea541c0e645c58bea371cb4741e7857217d47398bbd11ae42cc46e9259305e21ec2e286e70e02232446297d50a1239340f3898d0c4a400435a800f267a0c049e141e7881a079c50d800f06024f0c1a380a300b24aa435c959d2ab21eaca878a7715d636144c7984729d2190c2718c07162d17165de88dd0bea235c85982b9305e21ec739983b1c9a1714015982b2d2d60ee2fa97fd0c4a5032c17c7912faa018215cc5f5177a235c85988dd0cea0df443d879100c21c0438188c9118a295c020982703fe0ae4ace50b38882269ca669303216560261a98a8c8b8b17d42e257d58e021c0c464804103fe0d341a38301202d0b462fa89a7299a0b44be7c0412ebf1c0440896c68d4b064409f81430c610b4601e86a4819317d4be9959d01910ae612782d105712dfe33a85f527aa025c1c498750cea0e245bf80e710f5) (ReplayFast.packedGroup 6 0x23844664e3381123f9265bcaeb160238045694c0796ae0104224931497e3077c1c2832a97cf208c410929526f928d617a8a349747502c1018b992d0a30b25ccc203212d28d605a8a3494eb12c46ce49a7964e2e645a948d3879a59023dec6b90c251c0e4328a6113422c045a98ad330f60682380c11703dd1bf661981dd0061170617a83471fba0d3a293d37d176e0f24228428d87922eda08bc7030e02010408b8067076e0a349a288d72b3e204c4d387030e021bf4105913d0eba1d9c3b9886f0a06371cb14856731d232dcc3698412f35139e3ba939e851b019c1db88130e061c0437e82b3055e1f6ca6f87a90ee6546a08bc6fd166e045c20989a70dfa019c29385d90dce204c974822f134e2d545ad8aeb16ae218c5308a5f199a346c6c091c7224a135c27280a314ba352494284e724b2635c5698ab90f662244363835b22e1045e58086fd166e019c37e8527134e176443186e7134e149c08b841315d6298452f8ccd1b0244940518a5d088e269c5ad913528261ae43d596b7001e0c045f392cd069d045e3de84130a4e234c58085c100ce1b9c4d386fd0bb2045c59b844700ce269c14644e78bbe218c52f8d810086460c0078d9d0942286a146c86314be360489280a314d6243c5308d1b051a2d545698e1709ce0d5c1e38def23124a6443f9183281205444a14117822e218a50ec7c92a264542469c9a715d5170622386fd05ea17046e394252a6d1ef640988d92685149e5ac886308261bf42938b368b83601c726452794be360440986e7238e135c89e441380ce2c9a14bc47708fa572c61c82890282104a08bca5f1b02471c59b40c996aa2c9c58a98e7166d01ae5938e29166d019e14b87fb0a4e045c0648067052e01ac2e087bd0ff656743698fb3008217442b2909c8f7b17d45d185c10a4e0a5c3fd88d3008117062938e9b052d149e293927f052d149e5f882970f7a17d4293806701920a5c035870d0b8212ecc2545c18bea1c344d386fd00ce18d453a971d302e4e342e04527852e2fc429387bdab3a1a6c3de492d90760a943d145278e06019c14b8a1d097638cc0c98c0724d210342fa8527125a1c72293c067052e149c7364e33ab5e508c719800e9cdb3eccc41492d821624b271ac2032b41372e339920080d71dbc0354a5d888e081417f834e85a30de400d960483df204c0f742979b8e019c14b84bb0bea1c7214bd47b1b8e287414b90372b3a0b4403096db052e17d450e82d1019240dc36886b914ba1f8c08884d714361c72088c11110c62d8c5bb8b6b2f8e1c4c9f6411194c2299c666868f02221d2c3898b6115da3fcc5b24a5d81920a5c3688a1d12550b4614b86d105a1295e01e85652a290a5e50e85f5281a295c50e829700cd287650e8bf11026297265bc02d00562a043f0856730c530de3c195ee943b49a42fa8a1d25512f9e223969094af29d461b4a1db02e159ca6d405d80ba003a420c2fb06591a663b496da8d130e2c7f442978bea0a5c34445c189324092088c11116d910e647988ce876b293c56040678192019c5ac411196d22b5c577985116bd019e03383b5019210e43fd806b022221042e087c10d322fd46be8fbd31fe5f14be948418bea00f446986d32b3a1b3c7d991270baa211c13b828104fe2ebc736800e8b8310e450e87fb00ce2104369959d1f6638d4893803f0aca40b2088c439143a0ed4064806b0ff6019c2e081111ee25c7c5f3850514ae05cc6404be78ff617d45d185650da65674abd8fb30b5a427252bc0670ff63dc46e58040822310e43fd806702222352469d40d0d5a1ac42af81071f666072088c4390ff60ed4064806b143a170422481108b831f0434c90df0e7a1e8c423936d05ae281a088ca5700ce10e47e38a1d076a17d45f3886314c2299c66689d31c6a2e8c2b281110d72141cbe597d911c21704c5896432f3e22145638ae715c2138c65b88d30e4e145271ac439143a0ed4064806b00821fec0338dcb11a921062fa940d2ffa21026e5c5f52e3e0aa4bfe97730da61b3c7d98f5897cf295c0648067087228741da85f515ae2bbc4318a61199a3a44a5586b90f565034bfe901294af019c21c8fc716b528760338e348d57078488a4439a8f61aac52b8439143a2f9c408804110c629846668dcb16b53e56a0686b10a0a05b46404dcb90220ed403395770cd2018457588851f2a50c46e54f95b0761a2435c8f948d1317d43444dcb8e761cf4a658d63098606c4b5a800e97d7358c39d4a1d94ae10e41da806717ce28745ad8b150fc60184303868317d5304659b8eb516a52fae4318a670d1e298468d8ccd166e49645ab8e1715a6635c75a87ab11221ecc3da8b530e7a46340dd813306312f9e52b84390192019c4954439876a019c03085f50da210e473995f094af1aac03383a714ae2f9c21891dd2f9d2f9e03383a714ae2f9c40894d097cf032403383a714ae23cc5f34a578da21f44c6846ab81920ed403389a700c2204c01d892b087317d436886ab281a5ff42658f4722a1019e0648b5900ce49fc58a86e70dfa019c50e8439166e3cfc0518d4888731c0c3808041162a1b9c37e8067143a49a46088b5b10c62984666843910262bac5f58a570d725dec7ca4beba0022cdc4318a6714be360434784e31e7e37dc05188550e9e07b4520834e94af0ed437e87010a12286c064806724d2))) (q (q (ReplayFast.packedGroup 6 0xc7c19988390862342423a8ed502da08842e0483981660e2c33b80d70ce619b406c801b1fca0c7c6e088db19720ccc033843708ea08d416a8b5b200e54145ac8839180e010241cc06710c620e4530963b192a16bc2dc8bb12d81370621b84789973238465c431f8166019c1c580d71fca03643398677078a10041f590df03760c7c89391a105c223846e094e519ee10ec69551a1a22a218cb7f8b71165e2d345bb8b631a0e2e3496f5127844e51fa88aca61199a2d6ca829858a1bf035cbd840b38716035c7f280b321be0ccc2009410a1bf035c05981df2e525042059c0d90716006c170878927d642740598c38a15f56cc42340b383a2077c06b80b1001e42bc25c80b3282142be06b97288167006c3c485d30166150a84ec243068a11d2715c03f00760b541218d2b08e936ce1c5801b1f9e151c2a2818d0b0e11ce61c96ab006102ce1c5801b08e602cc27a84f1016e003c6d9804088e70e2c00d847304860bd479280b103fe0104277909688e7135c0518e2b08e654cc84e4e2b814638ac84ec2f505c20e2c6de8f752e663e249568dc32e0211aca484f899f122d0a84bc00f03a207ec12050478f5a4614683503986ba0bbca6350378ed21cea813c1d9204b17dc2fc800ea0270e0c821501181320e2433a959901dd3fce966945e9fd3100447288a89fbb02ccb3a4fd387224b0a7e3c2f7065a4ef404c93489f2b19a45c14f7187ba0b24967845093e30d541ee86bd13e13d6646288c702f13d1e03387a9036e40b4ab6803f0076576a760c65b0cbe1c143838063001e010440990109cff49243a081e103b255e42c1803083130624b2840a180ce02849eb93ad076d381e599973516cd371e3e39003108935de0f0873c9acf3df42238fe8996f1dac9164c89a52a17225e0caaf06ca2a4a40bc7b3254d1c069128ef4834307644e84117888e2342088c8171199019e03381170e0204441db880b034242347f48067076e13dc5e041a18222045c03383b70b8606845ca87011efa3fa422485651faa40e4b824c81a5de22625e0c067076e1d9c73f8a0f1862295e6e389f4906b1dd4715422faf665eea0e7c4990a0506860338111076e045c4058efa82232d6441a8117034204440e7822f0bf6295c495483996622cb47558b28906b08bc38081171fb911c63b2875a845f04440d085fb022e51640e788cd0aca468a088c1a10bf61c0408b8041045e529441a80610892030446886f91a92320432e8111178220e4278852114820d241a7837308e208340bc81ad020e49243a141118bf6030464084d708923dc43fd87e3022239cc35c940d275e003a5e0d4a50bf6019c05b8d6719023e54bdc85049073019c34095768e07148cc209650845f1c040208449022e1c040d08703106a01842fd80671ee223445e0822f2a1a1cec7b684bd148108be0d08f710fc620d438080410182320426b886314ce1a3c11784f1148235dc1a7422f822e1c040d08703106a3dc43f185fb0082030464084d70cba019c4318a670d1e20e45308d1b11a22f0411785051f2a1a0458096510d7228d41308b5515a632dc5a98c8906ae44bc0e388f49acf02dc9474bc18f32468241ccb2b1a822ca241ac1170e023fa2381c5fb28761f4412a83f927ea2ebcb8d981883432d647ac8701022e068441a88110aca4c0c466971f086e23cc5208bc114ae180cb048d670e061eac41d88392fb2141c703886714c233345ad8eaf942e2baa703c35120b253949c34a578aca204452b86b7021640ca381c565102200f43d4929f2c164db430197b30e052f062b28c272ee2406c8a6875c906b019c0d08f590e02045c41a8437164e2f045ad4c0786ea02d40c580e920e63e0c33c4bc18082218c5308ccd1782635c92c8e1715a61ae4448940d253229047928a9c978339341b58a352661284674a8eaf276520d608b870103423c6c37cc8d525b22342209c8e130fd068620981a10f92359a0d0cf590826019c37c8b27166e08bc5758b0110c6298468d81170e0220d41178fc7111a1a0c5aa8b5716a632dc569871303920d5c89081a10f5e1c9cbc394328df3045c3808f59082620d4408822f0aca235446684171faa1be43d4889f15ce2bf456782472e060d5c1758869078e03c4c1b483590222354b8f8a410aca204401e97710f52371c5e0936d0e074dbcb8146f980ce104c40881171eb208bc2b288d5119a5c7c5208417007a223438086831faa5dc43d491a30f562e9444f956d26da45342ee860302425c0c711936f01e2135c4318a5f1b021904051834b06a22bac3818b2688272cdc08b8f5900ce1c047f480611fe6104c3e4950d0e76131c6cd88c700ce3a7c7f4883500c245440dd86f90f92543439d84c71b8e12f44fa84a128661ae48dc90af1e8e0104083814110ba5a5c0bc834703a65a6a37ccae515f6576456644138e023c6c03381170e023fa44318a670d1e3d647f987e30826404c8a985df14d2252c52f8d8100c222344598683180e2d4c0208fd30e26518c0a6874b18c207b426b955d1d82003c5208197069e0d1c05180b506a2449433e8a9d0df253b450880111c0e23e2809c1170e023fa45aa4ff3822e1c04abe4fe99e363df2760d40d1d82286a7acc701022e3d647eec441260647740204f598e02045c22082fd260657fcb7380411782157c08986b29d3704041d14e6d9002) (ReplayFast.packedGroup 6 0x19402f8c9118ba437c7f187592166445497950b3871229448da90b2a22b1b740c9814b06464734b18867aa1bf135c471876d001e24f417d885f0c06385475e88dd20a655cc032805f0bba00f42818d5f06e233ac290832d082e40dc1e287ab16ba22f45428a831b0a333431e88991681427601f82e29fc71d7450796569d7b003c2ff8ebc9f2b1fe42384187816a061c04980e49e83559c5bd985511710d0e0ff947e82cb05040b281908137199cafd974d11ca235c33385f30f1621bc3ba809b017243b47ca8c350b724034aa8924d0e1e39d47a0823106990946181825081371dd4ba6878b0cce026c9d68fcf2bc23cc204dd74d10de026c17a83431e62228cc1e43438cce17ccba688d711ca1e043c5886f0eea30d405f80c10686196c17a8f0b01323f8c91d9097b07a00c27f1c58f097e039c6ae800f0e1e178c01f8f2a868724bc2498d63001e1b642c7803f0bc63574225409b8f161dd461a8781017e0d0cb00892f005a1b6404d8f0a868717cc33387810f16263484b8775186a0304ba6886f11ca235c7f190210e1e00fc1a186310db2227c5c484ce868702fc00f809b005a00ac26782e7001a07a41a1823ca12f02ac36891a6986b199c2f991f918693f8e3c388e321dd3f3e2f986332d1e01640058c352226197a7b7c67501de03ac31b814324bd3d4e3d794569e3f02e4b8344659cea119486c4ed582ce064a688c1e1006131661018c589883071c3d6922284d323a468842119882208ca41826904226122745cb5716aa2d1490d8e8b16b938ae42e85fd13ea0caa70ad50516b52326464968a8a5b14b40104db39a3626f44c3831b05de23dc1ed8918997349c43dd4ca3a1f257ca45ac77510ed1c469238097114648ec26286368aaf1dd4a9a4547a586080cb07877501b658f2299d7df0c2914a62288453057a22d218fd14d2cbd0b760ba870a81bb34e4a058435185d035e0188cdf1ea502be0578d2f1daa035c33980af05ba100406e85330a520c7c6da8030863f10041c5831f1b7a4bf417d800f09de160c919431f8112100418f44ef90ba127a18fd6fb044e328a06ec2dd08023b5406b8673015e0e2c00d80dd05b60b5401884ef01120c7c00784b905ea62a41108435069913be20080af0716006c6de8f8325fa0bec0c584ee81bb0b74b948ed527d6076c018838b0036090c16e840101ae022406e89f51c56385425c44ef801e12e625c804109de32e216ec0d70ce619dc1c582dd09ae151c7f2871105c253940f68b5910c6299c3478b531a7e2d522a3c0d705ba148429486730cee0e2c00d808901ba151c2ab8db303a20ca400784ef0082385412182e10b82019c475843508f138561108dc09b6719dc3398db327d5155e0ef873e85bb0b7422ec7831f9d0b7606b845d01ba022476a86730cee02bc1c5801b0aae36cc12193eb035a352419482dd11d6385222ec0af07163e0c65f82f508ba0cb276ac0af0716024c0c68f829b8310d476b4db385c21c462e080672821155e3c48f1e8a8f02bc00d838b01ca0b54715832927d50b761c5801b05ba00c400d85d30a8612e400740d7815e1a2438885471daa36cc00d838b015e03ac044809700da035c6e08067113a2fe47b78fe305b600c42e685570a9212842c684c70d5a5ccc6e185dd1b393f8e2a380af00360e2c075809700ce22745fc808901ae090c9f581ad001e076c5ef84ef2d7e00c22a3c0d700361ddc27b85470b9a00c40ed82db27d537069ae8db3015e006c1c580eb0112025c6e08f6f0b823f3e17a8f749edf0e2c00d82e10ba2090c9f58547035a13bc0074ed59b6602bc00d838b01d6025c76a90490f061e243bb878b1e3f2fe42e04ed5815e1a24388c18b2e851c2e38580670e2136ce00d838b015e03ac044809701ae0c7c0078689031636cc27797429b67006c1c580af01d6022404b80d7063e003c2009401097215142a087890b9a162c2c488ae980f164436f40d78716024c059c18d1f9d02be06b80b30716006c05882f5180e36cc04980d5015e100418f96fb304a076c11a803108ea12e4b2e84ef1fc502be17a8c07015e035c3c58bf91b831e243c185c09b670bd460380af01ae1e2c5fc87890f065ca42e04c0781660e2c04b959b0c663c7c2c6940297f3019c7b74bb18bc2177c59a45c196b22d5c5ad921316a65414755431f83a20be420096ea81af02d4059838b0036035c6d9831f008213bc0589096863f0e2c00d85c081af02cc1c5801b0112024c06a831f304a035c2a284ef0082170616a8bf8863f003484b40d7b04a12e461c803105b64272057c0b30716006c3bb9115015e010427b85470b6234e2057c7770716006ca9180b3015e05cc0c5800f1f9e13cc04985470a8a161c61c879f006102ce1c5801b0cee035c33980b30eee548c18f8b5d1762370401e90df078a10041f58c392712301c2e04dc180360e2c0598777222a035c02084f71b8230e48938ed50665449e3bb8de29b8302cc3bb801b180e370288ac20105aa090a2e0c0af001e13ccb5f85430c02174c2e050df81ae02cc3bb838b0036548c06c83331c5601040578173001e11d42798ed584421d7a6e0c4f7197317342a14c0781661ddc1c5801b2a4612e4bca4bb1af5e131c64b45c1a22a170441cc86316ed1706a828b5316ae3aac5ac431f81661ddc9a740b381b219b406b838b0166)) (q (ReplayFast.packedGroup 6 0x3c0c1e08d0904ba4c6420b800f1dba17f490e81ed04062d548298b5d16ae51cc5a94e2b910e1f945a5409d813a1f246ae422f86e20cb2103c09d1aba0fdc1b89348813b09f446b852d05ee0fdc44f82072b56027479882792685027611781af04f2003c04e81471c560cb44378fd7a80e1cea04ec09d00620cb49b1858d10de1cea13ec3f711563f5c13e8067040f1b441034fd787ee22ac98182f700123ec4715c02b028e4d8a13ec3f7115222ac2c8930305ee56ac13e8f31006208bc0a381af26c514b617b83f707124eac195832d172a024c044928904f200c429688a90b2222aa296c8d716ba0bdc1fb8389065a024c19593ab172a02249448279006206bc00788d711ca14b4829936f1fae4c645d298f90aba1e843f18e2b1a12105c4604e2ba6ca38aa944c2f707ee4d3a7ebc2f707ee0e24196808901264eac5ca832b183e3f5c0ec8cdf001e357426085830e761d9c9e180b50232342420b92890f414dbe1c483f72756239417b832b065a0224296809300da4dbc35c8ba51ab94dbe54289ed00d538ae51a81188a5b52643378389236a52fc05c82390a5a38ac32f4d599ab22a129a7d5cf1eed4d263e78fc6a6870dc41955315a09255c2981c3f718c94bce855849b0ebd4bbe66f873530d54bb646f94ef29e24e740204231a93219bc8da94bf017208c42968660a5b3101c45452cf9aae1fbc2d18750a593215c17682ef11fa439c49487f10e994aae65f84eca2071f2488152a981ee34b2690cd211d514a9e3b5875ea53f07042f689bca51f0a0c1734a09941215f448c86c904e2507a751c5e70dd64194751863ca4ff0d5c13649938f9e5e42491c2eb0bce03f4052806f240a248c4c94ce985d633a2860d31d0dd64302939c5e7110e1bac7594cb18f0e32c2934c67104d1497e3d595069fbf00ac12a957e9f0b239c7ef4d7b90f235ec43d4f0b8c66163478549af9f0a26bc11e524d85ea563252dcebd042e2d3a425c84b14b65952925c65902ea2e5a919c887275222e2912c3c525bd3ea633383892022025c7d480eb01de239493951b587120bd473a90d902d246d28a2c7752289488e00e8548a403502c27f82030ed6283c5cc93c9001e0bfc7a4955b073547e62c683312f6618ac36f51a9a1f205243a0858d092a5e8401851278bee130c31a90f90e8132e66668c951106178496f88930c2209cc098857b1232240c014893b138a28ec89391a901020c3465c89bca353000c0249426a24f32542f086110af612c43dd50519106000c023960d23e2167e2cf8550a03b179c7594fa98be619d48088b7f2d4a4f54778c58d0dc538361b888a494b7175401782e2928b00ac37148a5928a061c3b68c5d1f5217147068a5b203a4144452428d87960a32452c6e716022d745ad9213164e44d45758a7714e20f344f68c8b133e47e434191a9166e01ac71b806d1d6e269c3f18a5105ea369c9988ef1065a0a14ac391270d66296400488a4a35327b420e8b270cd63f8c42a88591d6e342c1ce829b235147e65939053168a19ac2f08fe2a0a3407452d85c51f522e548289052a03b4074706876d0b8a251462e8b5b16022d7459b91f92a3a2baa8fccfa920a31db47a786491b4140760c38e0d14b61db44a2901d14a241445988ebd23bb38dc4f48d8127be471a828c76d18ba061c4a285c514b640745289050a34353244fb50518c722c045a98b5d24262c9c7ca89a72a3a38dc57589e913da2e5464589b919fe29dc5a288bd0d1a3bdc92585711ba5407631c81871c1a296c3b68fa90b8a251462e867b16b62c045ae8b2705ea5474575901d20a229dc4f68d8500d6449403680a31a5e2962828c5c516ba1db44a28ef70f564d1c3fc939120a2362280ec20929d63eaa52dd1a11f52199c3b68e0d0b8a25140c38c5d28f6559c8298b0116ba2d6c59b8b450bce54745758a5b13ee361466689bb150a225c3489317078a03c420b8d0894b7179c17a8a5b263a18f405184d719d6388421f800f14b217dca808629093d251617a901d1ae62512452c75d0eb60824452494586e2061c80e91a114b61db46af866714aa51ac70685c505ea3174ab39053166e2d744a294eb04122f0a4a2c2f506e2517c67582090146296403691a7128a322c6c088b90c861f8c26b875aa34f2c0455c8a9d06be3cd28d0c76d228b0bd4a9a501d86e238343b68d5f1c2a40743378a511c9a18045ef8209215540761b88e0d1c2a2e542e282f50eda357c35c818718ba3bc499891272342407432786ff228a0d2a8d0c76d0d720dc417a8e0d1c2a2e5462e8ef126621ac28a4ca5900b23faa80ec2f506e24074795945f19d60824bb7800b202d449eb0786b10d6a193c88ac5b505b9437e3008603001e07f485550b393ca4b927f1cb27134e18427cacb370bbe2c9a7c8c6eb238d3d6e8a4806717613bce3d58f9097633d6c5d88b229d7b2c7c2588b64830f061c3b683712771061e3b68ebd00163bcc6af837105ea54d43fc908d2a9e4e3c27f849309fa082c33d80210e7601040c387d69eb72ec47ad4ef39f2a3af43b68d7d23ea130c2fb80310e76403404c88710c6a43e47794f958eda523275ec76d291a3af43b6800f05f632446be8c5d11c6217c49e805f00ca3e543eb80310e76131c17d8d5f06e219ec19690b320a210427cacf9511c61db4007893d05f6217c3018ebd00d2) (q (ReplayFast.packedGroup 6 0x356459386b9172a1b7474388e311ae151c5a2921b0bc209f4373830f153a01f46d78d3b25f2184a6d7c639162a375c9ae4d3b964e1ae45ca86dd24963a1c47188d70a8e2d1490d85e104fa1b9c1878a9d00fa2c041aa8b5d1146227c04e850d003e184c4f489ef13e6311c604899505fa5efc6d78d3b0942269c3c0873a9b5f0dec17e8b9510ae3b7472e85fd0bfe06ec6ec800f2b561d040fd89ae9a770dec5ab8b011cc636bc5a9878126de58f45aa81ed1a7536be17682ef16ae310c185855716aa1f946a192e71176137495f430f96ba2d5c1c88e610cde2c547fa92c316a6269c5aa87e50e260c3c54288bb082e36ba13ecb27172a2d142f086dd1d0e235c90d854711c61ae413e83911cc219bc58a8ff525862d4c4d38b550e263a2c542830f944627b44ab8c43061e185a13ecb27153a01f45ca8b450bc21b7474388d716ba486c45188e30d720bf430989e9191626e434880f1077a105c13e855716a9151e5ca86dd1d0e235c471809d0d72151c5698b2720a62cdc54e82fd1bfe27a464585571d15151e5ca8bb10dba3a1c46b88e324960bf4bdf94530a8e3bb45ca86dd1d0e238c5ab45478722151a776d05316aa2cdc5a2921b1dd93dee3f293769d0f2e5436e98c1172a1b7498f8b271ef63a1c04e86b9168a2b4c2f0837b25c622d443c89e919164bf42208e8aa63f2c9c74386b9166e3c541bd94fd162a22d45a9891b16a92fde5fb9278a09734d446895d120954bf617e83490c963b72743cb270dce109c5ae8b95168a17844438e86a5c7184c308807d134e636c54e4e87972a414c7bd86b91e2e0bf41bd94fd16ae22d45a98fe316aa27a43f28c8b188e22ec7439462a4972e5436e83f11f1623942c8842b2c314216ae588e52109023e047800e9e833d045b64f2f86e24ee40ef903b05ea4f0c6af8f2f018543a6a0b954ca0770bd41b893c3007605cc106945e9fcf0bd49db446588ca083c7eec66f10e6199cbe6876705ea4f0c797c64b1c993866b0e847c9ad755d40c744658a1a083c0108a2d1c3235ac1c18d1d05ea11947ee81ed06960d1c797965d06560cb40ec8737304a17f427d90290cb53f763b383831b920bd45aa8b5d22121d4490b84d71fba076439b9811001e17f424f8a1b0cb6158c3874fdda97640ecb884d6b92ea2c041648b010ece143410780211ad538663b3850d041e00844ba981316020b246b5d1b505ea0dc454e94c50376532ca5d4cef8bc24b74308943900f601c49714cb38c0232ca61bc25d1ad52e5e3f884231175296e38c90e8908317e42fb800f099230da3f0d33d0186059c0a545c18cbe492c32d44ef8e7a1cec0f08cee850f0a1c0f2443b8d4e2e5a190c85d26fd0b56405938929bd08862c2807527d9046e14387e08113401c44a405986fe046c0448059001e0be4af4405980b2046c24d82210642217a110c37f1c31016608d8089280202bc02c9423249213541bf8221101a50ec3b181fd001e158c277832a844301641bf82210eb61d8c3ba8201045a4c7c020818b087623ac23f42218236500405780592846492426a87ab0f32202c1bf82210656217427797b68443022403681d10642003c42f94250bba55cc70a8b2716b63514309411b86fe0ccc110818b02363b24a1d411b8442062c1bf8059284611cc2c292492b0a610497e9401023600fc27e85b905ea003c7f393630b81046e97e837f0082509c40782d50402139c672825b08ee23ac0338f7d02361c2cb3d85ff1fba6082110c37f00b2508c239858506664924ac29841280202bc26a87ab108208d41108a0f27e921061bf884114b550ee3ad82270ec550c635e8b34a84f509c672804094b70dfc23a92fd015e296c1965427aada0abc217c42f0081296e007841705ee5e6c277956d2cf61ea43f1880b2ace2d7470a905311725e245938a8513da296aa11c02d00560ffc04996cf0fc1016602c8ba501265ca298fc201045a3b5c02040bfacf61d8c7828d2a80b3016420082f51a5e52b405f81d1001e17f442f40599a5e593cb948059263d501e331865d09f21a02782c1771e094946020950124a133164728cc49b0f179c6c3540185ea4fbc2c78591280e0dfca00800d03a252c442f85f32bed501e04885f90c69500617a93ef0b1e161400785f7093e13f49fad65d2c9d4fbe1bf90431872425a9f6c7990eb54f7e31b86350be619fa9ebc7f90f8a211c2bf87a0a767041c35a53af8d7a2cca8a7c135229d4eae101877123f54ea659786bd1699339e67385650df617ec356813d101a3f54505960b174a6102613c80311c23b84a4585b5319a581c613539f89ee40aa9ceca99156a2c445918f2716714e4619c88cea71f09dc172538d86de436262fd31718be4c726c3c6eb1b0e4c5a847c1c100024d441898131211d38d622384491c6a01029c4d14d0f51394e00d90eb0172394c0b594faa6df2e649008203281630bc0b9834b09fe29026fed59d1bf94d9645c82a111794d3e3c09310a69325ec47c80fd1a594d0e3c18d4e927f179c49f4fcd9216274c7218fcd0a31366e3e488a70e7616346cd507595fe41d455b46219e621884aea521d823e064c0a54e2b8706327254ac58f0c5914b62588a9484fb230471588bc813b0fdc17b809d06e20cb402f885e840f0b241af8218813b09f447188d70a5a0bdc1fb8207172a02741b8832b065a) (ReplayFast.packedGroup 6 0x1db43c3823315f214bc5af8abd15422c14c238ad70026071c1ac8991132a0f1c175890b10b6248cb6894c50e2e26dc15e946c8a5f08cc23387870eda33ec445864f05b22be447188310a5e134460686e71bee260c5a9871315a620de17589608a5f1fec297483188ce1e1c16c84ec8fb3138c7688df68c9f036467d87f308ce1e143b687870466238c5898b0f15c6222caf28aca85b3238caf2415786920d1c80b800904190366471846702ae0ddc16c88a718d6181c3f9876d0f0e0364872911b218a30542c487d920e6193c060865100824d9c2df883108f91f6623388e302ae0ddc16c84352b6628c216cc7d9106e32a468a847e81b3181c0ab837711c631ac23387850cf6289c16c80d9177628c43ec8837195211fa5ddc8e302ae0ddc233847908fa32a441b8ab1982a1e8216cca2702ae0ddc30387f308ce1db43c388e31562229c8628a310b1241cc16c973a9563055c4718c6b08ce1e14303867b1a960634233883702ae0ddc30387850f0e00844718eff1c9e11fa518c1570c0e1fcc47188a9114e431422d8f08944f055c4718c6b08ce1e14303867b0eda0ddc3c38a270ffa2022513c2b7056a539406c834c9013010405a843520e5055e0ab86070fe6238ca2687c30ff643343d0415788ce1e1458a860702ae119c3b687870466238c4048a2706e2349417a94bb1b923fac0d68c4f0c96217a513c80902ae181c233878511c619ec692480988ce1db447181571cca20243f9905316aa2cdc48d86b9274120261198b5282af08cc5a988e302ae439467d87f308ce1db43c38a2710122adc5688f271535289e56b8abd1e4e2a82404c4670f0e2ae411984670f0a33ec3c3860711c6055c8729447110e202456984b11e4e071c6748c7d1522289c9d28c9f0d723c4a0abccfb0fe6119c3b68787046628c40ab8b5c94632d1c59a8ab716922b4425881c718fa287c82993e482af119c3b68cfb0fe61e143c3823311c628c49d290530d722d4c258861113d227bc6c08c0915622eec48d8157018a452a5ddcb3b1c8a2b3a0abc887096218444f489b923e2360464592c5263a45bc0ab94e89463221c233876d19f61e1c11988e315f21bacb338a3115ae2c145dd8abc99f71fcc67d8b270bc22d1267dccfb0cce177447184670eda1e1484d8d251bcf3f3c43c989f186933ee3f98b370bce2d12235c46b031656ccb9d4ab195622ad46fb8abc977733ec5774b17964a222c5dd4a319462246a57ccb3915ce2b3c57e8ab519d22cea565cb1715962b8c5588af919d22c625ddcb2915ca2acc5958acd19d22bea3f9c4670eda238c3f983b68a8f238c2a38de697373024621484da73a2b3a233c7c308cd20265498ac91e4e2bea297c8cf02ee2332268c0410e16202461040bb8176003a233c8e3114e22a40a4887508ce00c46548281109a62343388525218a019c7a78bba88cf238c43b8149005e134436c858908ce564413e8f21081508ce47187790fa614bc43b88a7115205241408467006216342c48f0f04665642297c7d30ef2238c4268875114e22a42688149311a00c429782851e1d1706335877309f22e6c2de85c0aa1f237ca44405b85ee0fdc97083c100b604e4944516ba2d6234288dc03b22353da63bd8f6899f30bd41a48cf902ce35aaa7dd427119d53b617e978d05c953a69b28942a9cb0b64b6654db8e3626f40d1874e8a5b14b454b51f98dd6459250ec7c9235a28748fc42fb85f20bea9b1ce4d03de2e14c034fb18fc62f22603c8ab180e22a27bfc8e5080241e47f48fb10fa23dfa783d4f129e63c1a8f0d36323c144a646b9128a4df0e1c0ef8cb7048a0a0c937519d81264672937c1df24dd3f5e006956e816302c47eb800ea9a34d8495b9372a993077c65b8cdf114261aa953c6050e19431645390c51151088e11192a6a98f2e1476e54a585c6211aa48c09306de0cb28fcd1f9115d4c0e03386de988b4c0c3e493a118ca31140a48e7ea9170234007547f8fbe35da6efcddf2b2151ce28f96e4a8b31814a66545789ae502aa1dc0a32181509e2de870aa84b239466d54239a220caaa0fcb851b410bee17b82fb2af2125400750b78f8242da80ac13f1c153dfe0a383831efe40528f0c7c918ca229c0a48031050a46a48f053ed8f4e4d845038bd904fa46e29bfc77522bd4d8e3e788a7263f305497ec58d22053d762dc8f5ca5f30de4b3e52e3801a42aa96ac1d30e7e186c84052bf8e761cf49b08a0724cf4dcc2db87a2a29f3de409d98c2860b533442f90e3060a403a6d9c87b10f21e14477408581a2034c0228084941f283c3af90ab2e925cf26aac353038e1c4c68b8d1b1cce1cb499d83170af612ac42988591b6508c617a837d21b252fc6aa82309d433a845308d1b192a01f41ae87b124ce36745ed8859229d499e03e835d26a21c9c81c831b026a49528dfd1bf1125492e47788768fcf1f9c9338820895323e42548bb69fc31e8c2db87a69ddb20347f04e878bfa17ec731c7a30f5216142b44e6187ba507a6d7c37319e5356621e92d49a7702540a486308a8f2f6447186d927490c3e33a838f10f50c2601e803f089508460d187130d761afc108891d24aa25b4396984906160c22108d79d0f620842184c1a330920c2497381f484fb2e5436e809d15a6151c5ca86dd1d0e235c47186b9164e2d1490d85e104fa1b9c1878a9d00fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x363c5ae4489821a0f1461b8adf0dce043403387ab2fca1224c4d8be1110222f435c8d9095bf04341e28c3700ce1eacbf2848917c21ae44338a61199a3bdc56f83dd16193006924810d082e412c1e28c00a09740843d58ea7015222525e7d249021a1f345e750218f922d6a5e7c5f52b3a1ad42b397e28913043417e8d5900823edc21f814907861e749d993e9179d0456924810d022a630c61b81492fde1aca08ad249021a32cc5ea87cd0f925e2c08a800f21f2051c3018488a02f492408687cb277630dc9314115af162f7c2b286b7027a045401893cb001d3fae2ef8cfe929325240204091828e3cc4368809104f24a22304c85510a2224c30487289fa7164423c847702860a0c0184f1fa90e164445447bd8f7a46e2787c2a92c5d3c2604b9487070257ccac28f309dff500465b4ed190ae138c2f089f71456639c62b86411aea1d3c376804f053e250a74cc0b906fa00846e491b52e0d3a1e04a86d30c6139fe2fb86d91e621f44c0f82531fc215a2727c0972cc537e633a887a9bcf263480093790f4134d61c78ee89a631a443468125090a2eaa5c7cb8f0371345667d83f917ba433a67dd375115530be21b88cf0eaa2054b3f80408dc31d9c83d4659886211e205fc37d017202fc42e8d9f170902fe1be866f21d62e0c05f86e10cb102fe3378b830a0243ac0bb9229185e0bfc18080be887759bc21a875f08760d14b244659acf619647a44ce782ee1f6a64fc4a118f9326627c8e21170a1702589c66f22f60edc5898ce709ce0102635c09b17e5310604b9260985319c46d94bf38cce43bc43d838d11dd2eee8c28730968f3784231964e95af2c5c5558671003e199c3ba8ad683d35cfc0f4802f31192b2e3ba837b15952c5e33a8fd2962717ec33780b7267117062e08d3095f31dd41bd8f631ce6007c565d2071596378256bc37b0406481c6f092e3159709fc0f44abd88fe11dc0b4936695570dec9614a9f89fe1d6a547c145050a0ca42054a31872222d2088c8d11a660444b8d4a2fab863cc43ef93a6932b1de477c452d8a5a2e1442e837d132a36c401049958cde17cc2ff837d1e3d19261a98b9f07ba310453b452d8be617ec2ff85fd170a21742ee8995153a2c9c5a28b1515a601f42968b5513062ae41ac8f2716a61d9c61889f5035e1d7c324887510f62394234846116b60eec4d7cc9915d5260e1c68a308a5b17cc5938ad3153a01f42968b5d2422260c4ca85fd170a17743a289af145e2a3ca0849af93062d5c2968b5d0fca17cc5938ad3153a01f490885fb170a17742768aeb135e38545ad861313d227b46458a771176225c20b83c51ef126be2ee8a9d162a17cc4d78b26951f2c9c4d38b530c2a1c4c4f48df912661eac7c58e1694632e146148649258528be3c096ae932b2b4c29685f30bf617745808b5d153a2c9c5a28b15242201f45138b5b132a26be55c8f2708ce2d4a4cac5fb0be6260c2968b01164e2d145ae9211153a01f45138b5b06aa007c5c2885d0bba0af45a989a70c2a27bc4f98c09132a4f4c1bd81fb037626bc0dc4a27aa0a505c6f849838a5a17cc2fd80d92ace38544c18ad316022a745938b4516b637c403e941693074604ba7864b1ece14b42f985dd06ee33cca9584ed1305264655c8f2716a5260e5728a9115c62ab47938aec922b2454585496190ba155a491d6e91551238e8ab86bf17e6251a327c64f15266024547464f8c9e0d641aa8aae8c9f2b241af8aaa8c8f1c14a9d452d8bf617cc2ee8b850bfe4e14323864f1e0e235c4638e150a5a29dc5698b5b118a09743d187ab11264d6c4418afe918b401cc58452d91ae1b7470a88c713da1104224840d023e064c0a58ad3164e184c308807d094214b4b128a9e8ca72e14aef8e868c9f17fc2fe864f0e0e1c1432a98788c9f217446a864f265a2efa327c8d10c9e235440885fd10ba1414a7180c128e21982327cb8510ba193c825920f0ca6555402082092659194e2ff85fd0ca61c1c46298308c9f2e1432788c7106355042808e228c9f34d4aa0464791be31ac32397fa88cf0af406c87c9063a1d9c23383b70c9e478446b88e510da20c43f98b850bfa17fc4719767235a281c7f087a30ad22064016858300760adc08c98c32375238e2fe8b850f92440c9df94cf1bb23cb48dc48318f92513c88191f70f411fce32d865f02ea408438785b50f41193e233831d188a21bcbe6852f970a3932233c31d0ece199c2f9885f08ce4eb47e7900d013a39fa233c767098630d40319132863b1f2415e915108ce125433385f310f6217c18e81b100ba2f5405592be892b1f2439d91512a1a5d9c04e90f688cf1f2439d91510986130424a950d013a4fb215ec09b0f020af416c87c922a21cec260849527d90b663c0838724990af615e81fb170a28ba15ed4250f02457c06c837b1ec6007c121963d05523a649e4800e855f0abc89e81cf19c908ce9a2880b1dc205dc38598cf206103661198cd501b22c9a119c0d911c60af41198d250cce2c9a119c2d911c60af487280d919f61fcc23387850eda1e1c119852f0cce17cc6f3454789da2ab2297cb1715c90b6606c82d8857b036415e82d98a8e2c9a15ecaeb01b22c9c3278cfb0fe6119c3b6878704660b6415e8b47156e2d2457f8ad1166a41d44c58ce91b0241c46fb86e71b150af6445864f05b2238c84d8cfb08ce) (ReplayFast.packedGroup 6 0x492404f808d0f9a04dcbe8429782f61f2408a809f2ace02343e692490f961f043d5829716da2d3cc2a970b1dba04dc6118a4719164ddc45d8b41082e453c5c2413786ee10acbf295cb026e53b423a4297811a2b4c0bd809f022a1f043d5829729b20cdc32f8489154614f45a5465f969214f45504489822a492409087c90f5601cc32f87e529b2559c2448ffd07ba4bd453b8a711eae3d5455b8a8d13da322c35e807d0c2e47f445d857308424df232fc5dd0bc23b7457444898fca5364244837715262bfc29ec07d21d112263bf95671ff2414c70a93d911710cde14b94d902f61f2408a809f2ace02343e587c10f562cb4595978315661f9497a8afb06ee5f946798ff926790a5e59387c100421f2408a809f24921eacab38e15112629dc4f6829700fa4b745a24297aace38544498a9d168a29dc4f6837d052e3664477818d01de0b9603692dc852f29dc6c2866f20a603220bdc09f16b9055e5388c8b1d15027e3e4811502ae1b740469249013e05eca6c877f0cd631d40dc90e3097a003c180885f270a01a403293c310e253cc106834f2aba11040c9848882f7027c3e4811502ae1b74046924902f63c1c337852d11be21c476e8dc9081a0cda0bdc09f02ae023408a87cd0f961f243e087ab0cf60df40bd88df29de10dc172829682f72d5c70a8b01168a486c5698b5b15723c3c44983530fc629dc7b88d85082e4a74064409f8f9204540ab808d0f821eacc5e809f06fa2d6c5ab8e1516022d1490d8ad315722c9c44983dd144e0b241a98a7d00da243cb0d817b08b1027e0ab809f0f9262f408a8e15011a1eac59b8b5b16022b4c9ad8a7713da14f459341b98c0a39ca04fd8bd02ae023408a92490f921f040dc852d170a53643bf809f0882453a04fc5ff013e00742ee8e150dba1eac206921d007a162c2a484a116b6226453b89ed317106e678398bd0f9204540ab86dd011a492476e885f1ce61034180800f0372438c3bf886f1d320cde04f921d00761124060907283731ccc249887b066e197a0abd24902ae532c2f986670fc1055e046811524921f243e087ab037219d4693885d0bf217dc30d800f02ae37a443688731f0223344679387018661dc2da84412c1137a6007808d022a49243e587c90f5631d439f864f037606bc70e8b5a82af204c408954102ae31d47918b5a82af21b4439815711a1349e0dc8de9011a1f3476e885f1ce60c0400784c321c621b469388110f3214248564d279e8e233c2b19540837349240dc885f0fc339cc8068301201d06e63e087c9317a023408a92490f5621742fc85f7001e06e4399861f0c4621ec1be8b5b1e461f8422090448fc310343f08d2708924872693c85d11aa0d3cb0485b526e506e6c5e8de9004249240dc809506fa3dba0dcc5f70bf22174c5e87c11bd2023408a92490f921eac79787350bee17e4007885d0c9e2d6c5ab8f231f02030c52e9017082e1104803901910f20ce40dc824715a62bac70b8d26a0331104327886f270e07b455c8b15153a2c0492c801314ee25d47215017919e21bc8394f818076112446788d510de055a791c7e310262044aa080411e460414c614f2f801e1f04046811524921f2c3e487ab18ea21d439f864f037606b40d78b5b1c3a1f8c4098811118e01041a796d91e47401c787cb5715a6490c55c4e1d8f5215a401e85b50326300c206811f1c3a1ae40a5806d15a652d45754e1d96b62b4c8ef8aea9bd353643bf86710992007491f8bec9133401cc3888989b232e745694d27a3d60f4c4d189a5131e29f418a889b00da1ae431b408d85ea02325e1c1d9037124f68038892863f24f45e1408d811a217c64887cd0f960dc490b93b5277240ec9e180651e5e003c65e849d1a4e111c18f93629a4f097c02088110f51227633385f321de1ccc806408d85ea1f243e692490f961f041b89217276a48d461c9443065a02347974603adae2caa300c47f1e1e11e208ac7cd00ce045408586010c06349c44e46038c02042c3b3860307064ee47914adf828e0392301c10b0c021d9c03387c90f8248d2300c10b022a019c92487cb2fd60bd456f8e4d0c06180400781d904125c44bd993b503720dbc3ce879b2046574c184834e95bf1f245ad81150f562d644318a61199a3abc3e09249022a042c5ac87ab00ce1f245e782f510c629846668895078a297c64588eb06d614acaba9727082e11e2295c06716b9042e08a87cd15be36445ac87ab0f9204540858de915d62b4c5ad8e17153a2c9ca5583d300fa29dca5a898f06a20d64b4491cd157206ec9b7940b240e14ac33d4de980ce0454be88d9102161f245698b5b0f561f2408a80670f8249d43e587cd272649245ac8b2716260e4451894532d622cdc86f88ef10be06346f486e72fda30c4855800f044a021c03180e49bd329dc6c29457238d364656987c916b61eac08a8ea724e9042e3e4811502161eac5ad8aeb1c3a2b4a085c0670f8204543e6810b16e2227456fc5f50e3b2b7cb15410b82160edc5ac410b8f9204543e692490f56567456f8b5500ce2d740338bcf16b61f940858a83199a4962085c5f511721b9c6f4810b0e39349e56f85f53099300689c82bf1f012f869dc948b06592f3e693901915e92b7e2fa8567098637f2244c40d0295045608a8bcf172904565ac902100ce405c08a86e724921f2c3d58c010912)) (q (ReplayFast.packedGroup 6 0xc8402f9635278120de38984b1194220da991c6bd12ed478662291e099df1af467752f5a6522baa96ac7751a714b460398ac8a57f0bf476e9347204a4efc12e8e112ce20104b6c8f48a53b38e453fca7f26ed18fe2f386ed014e18fa944c6bd197131061c28c4081d7526cbca80ea853f1d3c14f874aa4eb1084b6f526386de4912928c66706fa0dc47e7524791d2426a773c6671dcd490e0b89324a093022c0754e5786e619b400d8ab705a2395c5c2818b21d6412402052298bc2392a7d2c6c31f4948862f38b8aa43b17842589322991b219c6469376a42f59646958760a41f199cafd520791ba13b222dcc3908b65df28fbc6f52881427e474909e97970bd45e551dfacba2272808c0970cea404493051bb91c22004a445185a30a05b444c5185b13a05b408c517b92323d4c0e487309aaf355c3f792d08aeb53ac1a340ad804e15f42ba84a9212a02b228ec4b110aa4fe46fd81c70392070487e8913123215f42bb86190a3a01f400a51578ed62fe28a7c19d0395452e4318ccf27e131fe3f78c7ea28b47ec6e3914ca2671dc41709121aa62211a88dc6f1084222f287bc7131a2e33344de8d0706162252877c3dd25bd422603e8a269cef1dcc73b908895f3451457c50df86f64dba119d53f046511be08a962b03121cf20c8c37114aa0bd458b86752136025c923802101d6404474080b508de0642867c37105ea0d1c62781732aad43361b882f504120d1c62790c982e6030a862c2f52995424e76487a4a10b1c34c05431d863a283a837d62b281a159c3538c530e15415e0d681e2a0971d9ca8645c18ee617ec2e050458212155a813ca410aad3f361af801312163f348648d7e99fb1bcc67e50239bfe2fec7bd4d998cde366280ec77f1a9d35d690f8d74a0335d2c61a50178b16353a651ccfb19464e82807c37b1af5316e3bc8c5a9f034d844e84f71aeea2e727b7c1c1075a261a5e7caf5179e019c8034f55a61a51a27a3c88915d531563688c549e83169c14a89249e7b1ec40e2912c9e5f1574abc40358bc2220c348868d20a203fc01a855099ef0b8447084371a923cbc67b81672c893cbe21b98b49e47409cae04f0f8d8e01ec6f94ed1841202ea760c86714c2333436289eb0af63bda730c7f11cc13a6697598669d0f1ec41ec81c924413a0e2108f3c9cff1fb4730c41f117503763b580dd283532e664a8cb925b9394e1ad90950e5a43cc139938a9c670de43368e529c3b0bbc03b8316875b214442a8859075912a64db872b0e52070425441038176040cbd24dfd91ae233a6f7c2091bd3409442f4dc98e261f62294c35f0a5136c6890905691a722144694d99817e3a62471c07b11c536460338ec09ab32904b4f47e78e261f9a6a3c00d24a1136e3ff84da9a4f019c7414c238bea37f25f6c3531ee12f0e70b8dee972f587cbb74b8791122e5a5a4c3551cc12bfe2fd90de95d3202c6c4492d855624b255bc2ff1b612a8617c8bc294bb17d47434215842a39fa523c2f5292127d63fc903293074214a6b493d8bea4cc21dcc3b917a922b617e8d58913b0bd49c6411d90161e82084d6871481003e084800e8207040c007410f821e003a043c087001d022e045800e80d301a4007406380c6003a02fc05f001d0196032800e8087010c007400b8016047208cc00b02310026004811c9133002408c411f8012047a061c009018520ce05f914513060ddc9b78af8836b06d472647e1952e2a6c96f8aa68e670bd40da938d017252fc22484472d064134b24870d041a38cc00745ff89ea19b433041b5970a21740da834b03660d24aa085ff24923f822ffc85d036a0d2422485ff00ce11041a58b8514ba4134aa084370bfa27d40d985f3005a22641958733106613d4330866d270a48743f086dc906730c426695cd0e8220cc323489990ba06d41a58b850692550422084370bfe17f44fa81b3028a0cbc20687e1911a192a399cff90a59192e8108fe0836b2e142ff885d00ce03043258441298206ccaca81b48c97192c5c285f301725f3457580c10bfe02e432a85fd10ba1ccc46a881130091cce2f98437153a2c9c56997551601192e3258b850be602e4be68b59142a14b232fc1d3047a08fc3c1801e8bf3300c57a453d8bc21aec2568ebe8913178435d85731d7d07be01f803b0e1607ba180c01b170d055e3d587c10f920454046809f02f612240ab921b1689055e59381571c2a2ec43c08b5b112629dc66689ed060203148b68b010c22128439f81bb166e2d145698b55162a0f74768909286032ec45e2861282af0e349a795671c2a055c5ad8b570602224c2538a7115422a6c54c8aa919163dea0abd0532ace3854062853d02ae224a29ed84317f63d020abd05302ad12260bd809f0f02023408a87c90f56457c70a8b5b210219ac2968edd127a29dc4f68b27153a2d1445692dc82f7027c0bd82978cce42020bdc09f2966027c0bd8781022a1f243e0829718ea559c180cb5720a62d145aa8b15166e40745ae4297813e0a5c76e8781011a1f243d58e7310be0c0400784c30e7e06ec5698b5b16022a74575925906aa351c6244297813e1e042fc85f725aa003a0bdc78110822fb209bc8b920de5d9204fc1370f821f24924809f052e05ec08a9567011a1eac477889d2fa22d6c82982fd1dba3a3c2fc800f21322a0c66683379b222c0209bc7c10f96) (ReplayFast.packedGroup 6 0xc1c1ca820f314242d413289b100661fb464581010d0a22fa90ac31506320d4c0cd8b5712422e7c90a40f581ea1e1c1c682e10cea19c4b79551b8d0e26f2a89c06d063206ec4e851e98e4647a2a76c6c319a545065c29140a5ef0bd4a5f92f721b1533e25d94770c6552d61e68cd2a92f1dc45fc546d90ba50645c2493d85ea0dac49e885ea86310049f3c2f52e1d320e4318c8310514ede08a89d0a7673c8c2039496a6c71c5c968c2f1126548564b481cc9393272445351c9920624744aa88fd090a4ac27bfcbdf029205149d985672f493b46c1c985d069104b6096813101a5305e75b8c171afd3b36006944083630a1490a40ab8bea27440c485a880bb17d4033885f03620174055863311de039c43a4d8383a6077401898692fa52e363f0858b246a1dcca084ad1b1321fc420f93e6959f1edc5c692088fc3162c3f087731efe50424a4cef7237e29c44dc86910f5a3bdc5388c8b14ee27b445c88bd26ca1fac0ac8b9113ae25242b684ab0aa125269f18617008e26da3f0c58b0706397c43d86770fc20bd4a5a945f298a33aa3f0c58b070621ec33b8e5f1941162e237858b26c611bc3f0858b8efe0e0c9dc858b013e1cf439d81e1098e12f417d8c3928da00c22c5c77f05ea0e0c9db81e1239a252481b8ed10a4a162c406908c92931dfc1c193b9098e12f461c94cf00611f86237877f0f3647241bb8c992fa233cca76933d0f965f92237c77f2a3611bc64c95128f371dfc04f94ec88df546ca74877f0f360edc5ca810b08de40dc5ef8e210a4239da3cdd51b29d22d743cd8aeb2e164b44bc1975b00e62b4435e86eb2a391e6ea74956729b2546c3bf8b5d1dba0bf430294ed21c61eac0ab9249094212f4007804300ca22b44a4814d087e0f0c1de879b078a0504846817909ae1b9c5d8864f1d9a1f8456e8acf15a21af48d047e197621f8445c93651b053b365988b231d9a22526c1cd83112a29dc6c2943115322a8c32287eb128550c64f6807d2c4250c430b4d8396822a9c6c18cec8fc32a145418ccd112a1f8459896211681546ea74877f2469068608a81a11dd5545e2638548aa2b4db401f9372aa271dfc04f83b729db1cf439d8a07098e12f4a2054e9a9d253b43bf9267a2a21f24503873b24ce1e9aa76d36329d31dfc04e98b3013a1dfca72d1510f924d8439d9373098e12f401f936d2881533ea45822ea98b52148a454b5870610d4a6295572969531617a838306964f0ca4281ad0ce2386c22f8d1ca96b030c5cb44958ece1252a48c4a121c343845075489894246b2a38c097240551b6a4597dca8d301b411754179dba0bf4747902504ba51047f0941699430dc417a90cd1941515e8128edca88f05bc44c54418f461e9c2db8568a82f0ebc9b44a7f94fe209a9b4d6710775318e6319369220223ba9b4cc63143223bc1c6801d0a89037e3bf84c91992037c8cf5305814e02945c9416991ca0e0c200847708fe05a49b4818e9c6b38d41bd81091e953b461bb9581260a13ccb2e8a4130720d1c1a48ed1008146868d091c69df73bec6738dfca7db16e477d4d8d871e36329f4c8d710e94f961c19310a79333cc99e9668a74f0df46fc539d89ae3e7a299cd17192a14cc3964cf99e6243e41418abc8c030bd467c8601086a35aa808c38920214e4e2f98fcf275a40340dd8e1b2e5e1b8a5c6cb8d1ded4426c2a8b6ca1270bf405c90d927860974b3885ff2cc216d43d449af8ece1cea12bc66716ae4e743d68b53135e2d142fd8b9504ae11ba4d7cab90cde2a743338b270cd6424c2968ad3178a3b741ac89aea127199c59385e116ae4e743d68b530f661ed43d58b5d24264e4c446866f0cd60bd41b897cd170a3b74575910921262d549e194bb2e9607847ee873b27b213048fe88bb0062048485350939dba0dc417a8767276e1cec92581e12ece10eca2f8ceb229a0304849510986e22d5c5ae87e30fca44245aa8a9f0eb6492cba5850117954e765ab8ab916ba199c59386391bae484c9c9888d0cde19ac4498a7713da263c9e493a7168a1784874939d1fc62f14477910929194e9e55c8a9d274e2c9a9e4d2130cce4e4c4498a79149a29dc4c78b570c72375c55c866f153a2d74593866b1c722c049ce8b45274f2e5457597eb1c2e2b4c5e283d306b20c529ced213112629dc4f68b270bc243a43088fe300da2f14250822f08ca1cec1ff9248a727199c33793932a0a2e54bfa4a1bafd613b212bc5fb0cce0edc12b962b09fe286a9c9d5050bf62be41db538d8ff21e8a57cd0df15f139a64b0906e981f4eac5ba4be3981e2df43588be30d69303e0898c0e87c70f8c734921ea70f1ddc6f0460188021804195520399e207849018633065a130cb0f4cf1865e33c41994ccb81060004665536f9ef6396c69e454589921dfc33885490a8a16b480b51278eee34e26b9cd731729364e44387eb0dde3462615cc2b2a52211a117c2f5045d33c6893961e99bf337c203cf31080e4dba66fcf2319e2337c04c84090c6a1ce426196c899e34e349c38cf098cf344c6c98c66a71b3c8c31a938789965bf29b7c6db1e62337c0f0936f0662587c9bac4c30e814dbe79881e10db6337c315874098a3314418d5367919a233c221904ca6c713b45ca8aea827304e48c2535b8d8624727a2c7e91e894ce608c8bd4a6630adcbd653258f5a504a650c85f14b2))) (q (q (ReplayFast.packedGroup 6 0x1a1c4b482eb060e26f4a7091e88477123c18394e104762d4466694ab0f5a22141e988971cde268476a423b872a0c1c66680a7091e52ac3d587ad110a0f4c44b86b912f2181c2be8e6f1342346c1758b4d16c65d84b5b934322ae1cf4a8981bb22ea0c640998903124224ec4bf8ccb018a08ec33f4979999a029c763848f165e28444bc894f110a4fc45bc8e9107a6225ca5589a11a360bac8058e9b0632182c03b8643137a06a41cf4ec79d22333424794ab0f5a221473783d3112e26845a88ec71666402c76ace9b02525cac14c819b25a625f274dcccd29561eb444283d3112e15f473789a105d6240c49088d312aa25a44bf89bd039a0a6402a8e9a9d8f2d4466694ab0f5a22141e988970afa39bc4d08d1b05d64fc45088921129e25e44b482990c860c541ad81cd00023a6e0cd988e8c87333444293f107a6225ca5589a105d6182c03b89bd020205643214b51999a22141e9848f112e1ae4a55857d0f5639bc4d08d1b05d63c0418c835106b60d740998ab91206248448e8955127625fc665860b00ee26f4321841703522d44b5b8a411e964c2c5b741a9884610940d48e9a8c8747ac6b4864303513a46666888507a6029c2478897295615f473789a11a360bac34192df0d864ea459989031242247449d897f2016339c780831906ba332a673cccd110a0f4c44b86c3295615f44d082eb19ce3a42132c26523d50a6644283d305d60e7cb95829904c93a4646989bc9c7f2cb43d68b2898331df49e24b8b8b6a4dcc3a044d18efa0b841b98244891f019c5a28b8b00ce029c666888507a6225c5ac84d116a6223470a86b929561eac247835106b60d5c1ae8ab916022a745d1843719862d5459b85e726862c546df86e71c7d123e1e98ccd110a225c3618607295615f44d08d1b05d6312418a8271124224744bf893919ce26f4469819f183212842648b1510ca299c4e98ccb1a5a004c24780f699cf1a1c2f6819b2e552e2e1e98ccd117e221444b94ab0afa1b0c68d8ce7189209c448e8939124225fc1758315111a019c70a84d116a6181c0538b590f56268466592051832128426584c30992510458a8865048e299c1d189d30d0e2e2c46991710026123e247851899cf0f4c66688bf110a225c3618067014e2d642688b53111a385435c94ab0afa2684175835106b60d5c1ae8ab916022a745d1843711c2330c5aa8b57166e296c3da85e7124226f44bf871b255122fe0338b4489a3019c5a284d1014e333444283d32956225c514857d16b21b0c3fd891d117e2fce9748b00917f346c44283d305d60d5c700938b253d134666688be861f1eb45ab40a7814e0c3c66694ab134213843d5888507a6225c35c84d1164b2d5c4d8c7ad16a5234e138965323d1134646e95f51b161fec467841702ee47ac12387a52e2616d49d684d089c31a9c270430f861e1a9e03380a7814e2d72327c6a719cd0c3e0538b5d061e333444283d3111a0c1c46994ab112e1eac70a86750c36306439d87810c9d186e261861b0b51234e666837711be4d3ca14843711be223444b8e150cce5feca79840d919e5c3440882dc861f0c3c3bc8b57199a22141e980a716ba62f444b86b9111a019c70a9169148252ac2be87ab072a0c1c20689a11a360bac73785a9299640940f7819711a60d441be831510fa30640368921099625fca208d2d048e06cc12980f1073a00c420b814b1daa0d3a469d0251482019c2a38fe128823c6c2658347035a1d022a3c24703663b1c1ce430f9a36333443d8351295631243d581bb0e7903d61c68ff4814f151c0538d1b07a60c3c58088e911a62d4c07a8f0113623c5c55c49b186b2426c54e40f58376071c07a8ab891a70c3c053918116010c3e666830f117f61445ab464380660402187c0a71602333444283d3111a22cc44b94ab0afa1eac2a386071a360bac1878b5516a62d5c6318e6f00e62c543c08bf30e7a2cdc0dd8319026649cc8c6430f8a8e3334a5587ab1a360f4c5a987670e7a26bc18781bb09862a747808359204e2ae22a3cd1b199a0f4c1758307072a13841db8547164e190c5a994ab0f5626bc4e881bb26c20c64bb391011789190e2a38ccd30a22d5c4748ccd30a22d5c27083b7199a6144321839529561eac3fc91450f45190e3b68b568a8f029c58044e1999a223470a8e90814f2684666888505d63ff420e927d0f5647ac6b48247117e26c490a938d014e2cac1db87132a362c92053c9b11a36293c4598307072a151c20e89a1199a3ff44d880a705d617d44698d6901e249f435c924f0d061eac8f58247117e4e34094857d234a2214270870b16aa053438989bd12320154c2f40a7999a49f47fe87ab134210748f58247117e26c49c68d69089a029c38f8d1b110a0bac183839520ea4e6c343905e814f22fc05384e18f0e483a053c8bf0f0e0bac666927d1ffa1eac4d0841d23d6091c4d8938d1ad204a42be91a5116622148298b3722ca2a146c28a2d274e57f45aa8b1509c65124389829f0c86138454d80a71771485666683d30c0e4b7c5a2938d076d26c6666927d1ffa22fc40d89a1083a35a4094857d05d646948e848bf999a49f44d0841d1ad204a47fe857d23d60bac8d28d1b110a0f4c90a80471242247448c896912fe24e44a78b57173e22fc780835501064c8c3058101006606a44de48bf8336073493e8129083a) (ReplayFast.packedGroup 6 0x32a42e980d907e22bcc17583c511ce41fc59787c323b60c64552806d0cda11ac87d426781b22bcc44481c70e8a0bac597881b111a18e42ef94f709d224cc24689a31696287c4c589f714561bac39583d123b60c64c4c8d0321e601dc1339125073a05744a1460b91ce182a5edc8e701b237943898b6b0c171dbc3e193c50c152d2e5a580d916992a0603a8a8097a31d6c9fd81cf15012ebe39f849318612e0640592d496a31d6c9f68efa961300bc8a6455785fa155a551cf9f13ee325466692df2a9a205c948956095371b1483344d989b2006252bc4d7170128e61f88f8493c71e0c0ef976306552666007803092f31af471b4969800232aa4a8c5b92cb924061b68900926f077ca184935a93e290206ec10901b924063c1924c91a752c40e8902491970bf4adc487d8fc64a6a41ac0c118691d0e01086751c564042352c5f30cea43b473a816b0d491c9e1b88fe68e4712ec316471d9f864612343c7c127190c768a8831d28fe1f2439d936129ca1604bb38f312df90c765e888ca80bb366c3e4915101b2235c3439267140e0c745d7805d08de1252343c7c90e76454404e98b329a10c763e4915124ce281c5d78a570f921cec3af85210639182e3fc87c30f461e8442288431b8e0a942bf82e319523e122a3c4bb0c6513467cf8b3c87470004851436985ea4f1a14cc0011b59099613286c30d822482132c89711260f843db892083d3287c538872b112a06ec1e296f683532174319419b8722025c92293d516fe18cc69d8ef08203007c6f040a78f024932041ce0d11de20d202ac38d11d20b843c38cb11e4209140d681e880972bfc83740118ace2f52000c48f16ba01cc02a8ccd110a0f4c00888971a36083c000953910f9000666694ab110a0f4c44b857d009609c44d082eb1206234c4aa800080ab33340538011295622141e988970afa012c138823b13420bac584841d23d635a40cd8129124228e404189bd0d0e0152041c2712761004614c8369009606ec11d80a71342346c666888507a60baca5588970f5609c435c857d0a8e020c9f886c3025221f40d4839f2e560d4455c841703360b845a28b27292e330c12293eb166e004458a84d110c62d4c0e68a670e8625a44e984a113c64b92041cccd295622141e988970afa012c13889a105d6240c4aa8073041e234c000c9bd01060154000819b073a0e8c212810080ab012c66694ab04e222141e988970afa24844bf890312aa26841758d2d00aa0404019815904c9134613889a1110a1c8c69689bd12fe17ac2f4890086d308ec05383d305d613445b88aa32016020c94c836889a30a64039820f09a2020c666888507a6223444b8e150c0e0da454d44d1814e0a640398ccd07a652ac3d5804b0376325434194970c161d0c25089350e3a45dc00f84d08c171a0c14c8ccd07a652ac0258c950c162d4c393871d126b2f6c54e471d86d22a5a305c60705321a0c54e8369999a52ac44283d3112e15f402582711a360bac1ae8fa323190a660538b588353012c66694ab04e222141e988970afa08ec68d8a6d06b621f48e8408380963334a558271110a0f4c44b857d19ce4d6a025cd1b05d60f4c18c823b199a2214a5588970afa04cc0d4871f23a2346c17583d3063233344428897026652ac780848f014e268413391a50746056402380830d7a5a2408089531332012c5bc841d06d1012e68d82eb07a60c646668885112e04cc4d094ab04ce0e8c02391a502b2020c35e810112a25a2402587ab0a8e3c04247835b15722a7430384170d7222144468b5d1c2a5adc9d590cb14822d54ac99161166d020e68d82eb07a60c6444289a1199a52ac13383a3008e03c48d281590352225c09987ab0a8e01b47808351111a182c1ad835d1572020c49a894f02021a0c70a877d05321cf439d81d309862904bd297951539182e68d82eb07a60c6444289a1199a52ac13383a3008e469444b81331e02123c0538b79165e10743058083126e265c1b4d00b06d1182e2a38ccd29561eac0d480a71d760bac4d091a5091e2de420e8b090846346c1e98319110a099c1d1804701e20564025806d1e020d440628359003e2b04268877d27560a640e9873b2c0a2dac26189bd0e361c645208b932f4a165405d8040809706a468d82eb07a60c646668885112e04cca558f010476029c4d083950bba182c025897904c2099c8d283a302b21a1c08089531272020c1ae8b2f0e3a2d324bcc71f255d06a668d82eb07a60c646668885112e04cc78080a70352182c025897916a2020a4bccccd110a0f4c44b94ab0afa123c4d082eb126a24ec4a789031452099c8d28b670746109434381008353346c17583d3063233344428897026652ac2be8f01014e26f40d4835d00de2d8c321d2712ed506a644282eb137a3334a558d1b07a60c6444b81330afa151c780823b091e029c4d0864316c62d9c8e8835b04ce469455c93ab07462d7c023871b0e3223fc4808955127625fc0d492df0105190e666888507a6225c09994ab0afa26841758a29130e240c4908955127625fc6658d2d0d7a190a2a3c23b16ad0a6642e902503a6151cb76423b814e268468d8ccd110a0f4c17594ab112e39bc2be89790c0e08ec36182991e020c644818921127625fc6658b5186ba2d6214cc23b134233341e9848f110a39bc44b94ab0afa1b0c490897f0532)) (q (ReplayFast.packedGroup 6 0x2f64ada8250a42b1b6479886d104a63b3225dc35b097546762f3921b137941263c485d30a9102ce1c580b2994b0de4bca834a9883006c1c2919d188125064a089288977071c65241ff80360de413f804103fe090401884c50a9216243164301816a0c0213fc01b06f2485401894dd097609040fd979520910906120827f0485485626285cd0a91483e1ef94671f750ade3b78801056e5952901cd25291a426c33886671df61e4283ed07d0f2241ea8f6d31917ad30063f68c008e3b0ddc679842b0e3a59a28f5c7ad05924bc27d8c3c507ea3ec47ab51e985fa532a8edc5f30b5146fe3f58b908e870bf404e92bf1bd21f44104825d28c11c4633a909b0e221d0a5edc0d911ca0e0c2008bdb2742050c6034f8b84ae5e5a762cde72759368e2f98667275a403437142d589323e2a110c3831ff21e048af801f1b4502361c4808d0f9a1f2c110880b1d8a307c9c442a7854e007c16a808d1e7546963c08b8102f61cf439d81d309862f546f45197a9b219bc84080210d4a36628bbc4c31a950e1e04f9416854f077c3c083870482091415393711c3545d6ac78b90a2471104891949d02ea490a8b9c42722af362c8ab51718b6a1c2a206d2ed29de10dc20651698efe31d27c5c4fb2f09260ea6b8f8b0b2210ac4c15157a9e6233480388d09997376c66551458f821df43d085ab108543ee17b92a0a19700fc01d870a8813051c204832ca19332a48dc50c7871a4d3a6e6c8dd1b99180637386b320a505a606c8371286223940b482350c0141860d68c34a00f41848034c3585fe30d2851c37129cd4276bbb8ceaa0eb2904ba593c2a0df602c81d95569097132491f91728b5f2374610884b0b5e5952833c2f704ba37a282fc157277e3652813c67507123c02763cec70aa1401ec29844a8e2311fc3884ff5a4f21c3a06fc09b01b2151406f801c82b305643484fe7a04a18d27d1c7e52539188631090249f1f0a1c1984f81807e201ca524945805e25127bfc1151f013dd617a92628573110415c8c0a9e37602c3184f01812e3c04a384f17812e39341b78f01a9ce409277dce4d219a4092778c80d0f513b5644f930717490a2e457828b1e61352e74d85a8822f1c2c08b804083af18dc3198f3103ae409206fc0df0a892af604b83852b36500a458c85d11a50b7e6a588b11e620b7c55e4ec793ae2e4274dd0250be608249794e9189fe42b273ac097070a077c67845d5ab22623484e85d49c931f8c5cc4e45a9660e3450c801f1b46336a0fec1fd25c50cf6520833d2f4937962f9809706de19a49014d119a225c426f0c1fb3221374604c92a50061373ea2290249b2b4d843a04a8f951e1d026b7c6730c6d35b62618739187b587c61e4d3b8fca299c52f8a4d191644dc4114c53807e0dccb2e8d6e837b04d48c6417782ee17d4b56856718a6567412a86af051249e20bbc11302ee5f4c5ea843f246105de5ea85f502ee05d40de8c5302260ef4918855f31863dfc01848c386960d240f688c297c717d45f14ce783b235b263ccc79287a24622cec2530061049e4dd8ccd1c2a224c44b86910d1a1ed43d98127091616748cc4c6398c6162a665d0c70f024782658cf8f16551f7e36c8f3119521f7c45448c3882e230a53dcb6101b22d92461c8c328c5261644091610dd61af445e9365223624144ed89851c92471c8d089f7095648ca4c2c7130dd61af444084e5159e15448df868d0f72261453d8dd298ff138c7244c4ba77e160c766411f82de047a61ac34b21920d1a619cc4f28be1124061453f8f1214fa618c7a90b6a398a5e7c37f13c50c6618c8bce975f587c5d740e9831602dc0744be1ac2200c25edc4011c160a0c96c465991c2019c1c083eb05ee330421886591f86062c08c8899175f526c1964b79854a4e3a5a7c897102e0f9a32cc3eb0cb12d2e4e684ea929319cc4a44b2f801a55e21cec39d074a049c8cb4ab7a52256b24a4cab72e01151e35e85e111021eb44a4447fac3e21743398546850711fc1418e0a956f587c42e8547812e151a552c7cb0aba4d8250fc1bb27cd2696b0f8be093173c9442dd6592c650b561c491cd0ece36540c38f7524de325c91681df29920bdc07097672b0a2ebc16a88ee8c17233c46697212099180e3fd94f123da233a274c379156d13760ef94ad0efa077c1ff8c3288d72f2412e8ee2856f1dbc6e882a919b10abe184844b056e0aba1e8cb6d0c06635218cd00711162d3a082c25d04aa043c082855d0061099e1a7834906f24b320ccc7c301b2239c6258adb06320f440cc826711510f463e188e711521fe43e187a111ce305465443198f86239c62580d916c6229c6328d9b19521df42c192fc833303643e188e7163a22a406c88e720fe2cbc2588b6b0e261f0c6258adb10360fc45798dcf05d62d2c2f0888b0632066417089331582287c72243199952239c2c49078833303641f88af3103632a46e78b4b1116239c83f8b2f0bc21f0c6258adb05d615ac1e28b6b09621c4c18c973b16f21f8c246893310b628ac50f89a518fe1d2c3a6872d09ba06640e480f72692432c1cf42679952239c3e180d90ba6557c5b183d116d6099c5608789272d0f463fc860a84cf036418c826716f10c6665488e70f861fec5584267838e2f6c06c88e720fe2cbc40d8ca91b9e2d2c2f083f115e60bac2b583c51112099c59f89331316) (ReplayFast.packedGroup 6 0x2cdc5ab86e90dda07a45a98883160211844d18a7721de39bc6f88b270d0a1b0436191a512322bac49284191ad111864f68177166e0c9c0f48b530f021184840446982764612230c1570e76128430d95051c6e2c9a1dcc1570e7907a61938b55041e05dc5a288830222414c46e8b010e2607a45ab8ad30f5a2e7c1ee8a7714f24f345118a4d1a0e503c0e08b37145a179c3768957279e0bbc91e874e83d30c9c5aa8177168a220c088905311ba2c040f481bb0272411c5ab4139878a0f341178aeb0882302c09c8cea83d30c9c5aa8177168a220c088905311ba2c043738b370bce1bb43748b570f5a0c1c389820f05ea386cbd881e9078a05144998895279a29dc53c8929144629344b38d07229e2234130943527061042193c1771702414a13cc077175905de0338b5d02ee2bac088888d11de09e41938e0d26510c9e03384ed05a751ec1db427980ce044444688ef04f24eac1db427986f60444446806711de1e1c58081770bea529cafe801f2c0a09e2155d5310f4909e67398aeb00ce2d74373885f0b520bd4659856715a603c481687e3221905de0338111111a23bc0bb8b948447555cc1241778bea05dc37383a72b6653343e3825531d21e94ba08565115a0102088c6e70222088c6c5905304f22bac5ca88750ce20a2a13cc22302221b9c6c5948d3159088e13c86e704462d7446888cd1dc2204c803422384f22bac1558b011166414ca92910705a604544d789d118d2088ca1442d384f222cc82982ab16022bac44695250fc6441c088875d05a6504c538899f083a0f341dc8b1b1166414c373913b064d0ee67ed8523229a3b6a193c885073e0ba442f42d38156422c5e88de7005e157c61140ab822a02aa13cc2792fc22e5213cc6e704f10aae08886e70f562d5c3d68b5310ee21d439e873b0556088e169806701564d841db976708de148411142d38dce414c466936110224dca155c24304f309e48294243972a17d41dc885e82232c04373824302221e14155811791a223342228807022d0aae3739053172a0a2e0bb85f5074e5334ad987c704aa63a41dc87a52fb654c4c5d4111911a1b9c5ab81110516414ca088b950bea217c0bd83b885171b9c13cc8d1119a111440881168223484c37387750ece2ae45a9864915a609e4088905284f30bdc6b94243a4262cdc58086e715d60f34121905316ba018420e86f30dea1db43ba87730ece2d5c55c8b1516a613b416487ad264a47ac6008a7d06be2494487895908aa480c59381830d8e54ba121cb0115d60f3412192130dce1db43ba876716ae2ae45a982c91c5e3a12121c6e722e5089eaa5881d1bf501e642e8eb509c61f8c69f87a303da2e3a02dc07900b62e9404c972880b701e420088af1e62016c13c943083a70e0482d405b80f20bd402d4091962a30445aa405b80f210044578f310db6577466a970100b65ca43d187a730a616dc0c7804105a60aac193847480b7577466a87a30f4e5c84c7a40118802577483f95e319aa0bdc00881d32dde3cc412a95ff00b611840488dbc83a70bdc83f87c9174a1f3c821809927de118497093191eed01e6af18b5903a60fc4008862b20fe577466a886314be322c03c86db1e621b6444f8255220e484445d84170f4657fcc5b9853267101e666a81d307e20044aee95e32dde46e43d58b4500f22d5a008c5f50da2383c086923700222f8a0e9cad319aa2d5c66a95e32bba089c315828b16b2218c52f8c8b153a2c541ae8aeb09da090c38f87c903a63cc436c92152fd240945aa8e8b0986297437380e91405090e83f95dd2bc618ac66a822705162d645a28aeb09da007c3c680790f5611a44578f3105b60dcc12181ed220e2d4c6388b54851718ac11395e319aa1134368828b2372383c45781210f562d645758ad310c6298468b8a5f1916299c5268b5710422cd61ae8a9c904344e48059107162a2d4c5aa922f10465e742e38bb4851741fc4519077195233542fa855f1a4d01e666a907f0c56578c4318ad314c2346c3c68227003e2a741ae8b3508d2208409080791c0a2e947078f3105b62bac12a828b03760c5c17490d488d3100c236846928a12086443886314c2345c5338a4d06ba364c5aa87e51a7639e441086f116a62c542e389252f3a246259ac86314c2345c5aa988516a5089eaee8cd516ae2d7406a822716aa2c5452ecb352bc6335452e8b3f16c649cc62a8bf916992cd6aee95e319aa414c5a98bf918a929763f28e7930fa3d1c4438b3907e24f7459a422796aa2c543f2871f2bc630446438b5883a741fcaf18cd50f9231548dc8795080a117c2348ca9099646b49b081d3044e15748128635011647bc1a6462babba2d72282d07120aa2bda074c0750a0a16ec3d040d58be641fcaee86691daa03a479886d90da2228c31580d52fa118ae12a86af288201d42b18ff51d7103a683f85f31daa22bc22f8469198503562f980d5115e18b43188ca9097e160404587a7036e217a06ac38b0be62974aee907f1e621b6490a88a305b603a4315808b049e3704020870f2e4261b43cf807501aa1982127c4fb1ebd03a61c585f3233e03a412784931705093eb919441049e0104818865c816702540594a5d8da22974c138e0f0abe32a2916c3730212080cb324c55abba578c3e491510e76132c2618ca918aa51048dc82791e61094636c8f310da2)))) (q (q (q (ReplayFast.packedGroup 6 0x24bc91c964d031e314c8a145298cce4eb47e786cf05ea4fba291c7e328760d32290c7670c4a189c4d790f9045e438226cc3771f965674734446f86ee332222ac3772302037452a858a84d309a407a8c6281a3136406844298cee470208bd123022d103646f832f881a5fea08dc06705ea393408d8e1b065e0e9c0a28441298233ac10691853185046e98c83b928be231c3d487a30b0a046a1dcc1ad04190e9e17a80671c360cbc0a2972f1dc610449da881104f6530c3d3438788824b1a193c8010b86432c2d742f991ba1db44008d2905f2308432387070c9a485a17cc8dd19b10a6e43e8ed2848717cc33380670f56090c40888130082413441a9601275a3f3ca2789450e1a3684abc42438f56019c76282430517160c3d042439bce368a0fcd1e508f107a62518278834f17f46d0418985f250620bbc7d52e31042e04f86e72ff6414c5ae810b0bea069c08a93b7048606249b0885f15d6157cb0f8d8309d9042e373809f2ff6414c1db8b9515d6042c70698dc82171b9c04f97fb20a62e541db817703d2042c3b3873d0e764d84bb380dd0b1507a604f86e72ff62d748298b9502ee0edc446811125ea06864b0962a82ef2d5c373809f2ff6414c5ca888d070607a4b0f81a116a61eb40bb83ff1872157c0fc882f007a606c5e541f98dce027cbfd9053111a07a4b0f81a116ae2d4c3d681771872157c1db8eeb10be0e0c5ca8fdb1faa4d843d383211e4a577a0f4c3b7172a0444659940d022a1d9ca7f873a834f22cc82985f510be0bd45a981a703d22b5c97a41e995d622cc829809f0dce2d54030850f16ae3174c6e41a79166414c04f86e7172a0e9c2fa8255034e2d542878b5711d249a414541a7afc6159c7788ce503f105de0338b5d16a62d5c2878b55013e0e0c44686e7172a04440bb961f0ee65f74195885f162a01b40dd85dd164e12c464d912c82ef0edc0338e0d172a0e0c088961f0656217c77581d1035a1f8497941118e06503204fcb01022205dc8298b4511ba220c0f48ab916ae027c53b81a716a619243d6832715a5069e14d8177168a069c4468b370dd21bb4a8286c30d82027c53b89b5160207a455c811120a623745ab82c911062b4c1ee83531cde2e7422889190f56249420c941715d50a6e0bb8b45013e29dc580905311060a6c193c13911290a6e0f48ab9160205dc0d38b372a0a409c54e835f168a1ba437686c30d82027c4da811120a623745ab82c90f6a224448c8451124a105c20c8aeb05ea419c84e41a782ee2d144419053013e29dc5808df115a6048e09c8896813f04440bb905311ba2d5c0f48ab9168a220c58086e702461f8c46a8417013e2fb45698139022205dc82988dd16ae2c040f48ab9168a220c37381230fc6235420b809f17da2b4c0d3829b166e1ba43768b550fd224944ac8f4513da0b241c38327004a0ee44d9852908aa2a74095902700d50ee64418906864f0e1c1648bb7064e1ecc64043878592008c3da8c81064d027e0bb9053034e07a4373829b013e048c3f187a3048e235420b8b45166e1ba4376811111ba2d5c5aa87e9124a25647a28b0115720b2444195050d0a1b043618bb707be0c9c4d98ccd134239bc1d08ad320ce2baa193c45108aa0d7c0c14123966e1b9c0bb905303d2069c14d8b55013e2d1437486ed145a2c0455c811111ba2d5c16488830246541436086c3203a2c54271875103e2249448c83df0f6a3d5a14dc76710163df48468fbd00ea1e8450587a92bda300cab6412382462cdc0d3817720a628b46c289ed160207a455c811111ba2d5c1648b4511060a6c1a8835f153a04e417a9479204e2c5459392a71eae38dc3d584a1135e2d544cd93c28537048c0bb8b45034e414c58081e91572044446e8b570592220c14d81392f92114214dd0530dce105c7be963b11aa027c40980411c9a517c81d81ad254e428c3118740824705dc5a28b370dd21bb40d3871f145a27b458081e91572044482988dd16ae0b2444188b3111a1b9c56983dd06a62fb46f8841714f229c453e8f7d149a267c4878b551c7211648a987b50f66209c639812303e24b9c20c875115d60e1c4e38b26824724a4492891f007223f448c89ab12fe0bbc0918d2d0851069e59b817720a61b9c0f48ab9022223745ab8b530f5a2c045a28883064e224c53c8a4d1c721f8c46a84170592209453e890f14e2267c376846f0772008c1f084550246300c57583a1073e0a6c0d3897b172111be0f48ab9022205dc82988dd16ae2d4c3d68b01168a220c193889314f2293471c87e31dea288c446856b0b8e15cc58a950716aa2a04a3743b982ee2d143768b010222414c46e8b5716a61eb40f48ab911060c9c4498a79149a3bd416488251c720ee4593952f0b92277c4f08925176e0a6c1ef81c504e90ee60bb8b4520a61b9c0f48ab9022223745ab8b530f5a2c044418327112629e45268e390fc6235420b8ef5059220943248ad31446181c1dc892723d614341af802120222a72193c1e9157205dc5a288830222414c46e8b5716022d4c3248ad30dce1ae4a8283270fc6235420b83b923d60d441af8a9d0322025c6fc90110cea1e44230c5370c6d0ee60bb905302722c02193c177168a07a455c88830222414c46e8b571602192456982c902723a120f4c32703d22d4c3c0846115a6077c1dc4461822205dc82988dd168a) (ReplayFast.packedGroup 6 0x439c10d423b8cf6357a0f1c607076e54145a280c52932078c65c89f682b30c1c580860702b20edc5aa8b452a0a023411d8b5d16a62c543898acf0bc2181c4d392131fc637b451286a113d227b43dc819d191629dc8fe911b287a31e4c248ad1124908ee58a8b5303d22d5c2f08607134e237476c8ab91cca2a747f1801306be37b44f788e30f6e1ee44e98029216507a659b810b12350566303815900ce2d140468b5711ba171417c8d29071219ea0acc60716a62c045ae8e0d16ae02343d68b45172a5fac575810b2a3d055e580881b2426181c4468ad307ba05645a989a70c922e7c3d68ab914ee288c4c781570e5223bca08885714625ea20accad31602206c303888d03d205645a28067172a2d744778aeb285208ec4d9917f06f62ae20f4cb0115a6181c1db8b45024643bc53b8d85232e078e08580c882b3049c5ae8b01011a2b4c8778a771446055c4f681230d7a1a0c5d191970ece5244b604157962a484c5a986491dbe2ae45c08b54811b1af42f08b152426078c09183891602206c0938b5d0d7a17843418b152426181c1538ab902ae2cdc085815916aa1d9c0f48a7713da1844250808d135d07a63b39135197a202c7de41598d7a17846fb8c7f13ee333472588970e360f7c0f441578712484ca4c846514ee225c89a83c505ee0cac0ec941e8247049c5ae86bd0bc22c5490988831dde048c5a941278d06484c30381271602055c569815921122a720acc1270d7a178458a921303c62234459881b11de0df48cb9429105d055e44688b31036049c47786bd0bc22c5490981571cca20847778b550dc22d4a0abc88d1166206c09388ef0d7a178458a92131dde2d4c0ab8b55024620820abc5e124261af4777942b16a5049e35e85e10c0e055c1c1812714ee27b40ac81b51fc64734091867a82b3055c0938a77162a095c0ac87810ece2ae45aa84651041095e35e85e1162a484c0f141578d7a178458a921302ae078e7778b5282af078c4598683103605643c0876716aa2084276866f0a5a2bac0ab97e305aa1fca0acc6bd0bc22c549098d8d166e042c4108eb116aa4f649bb931726ca1f8c84684d71f222a8c4fb8b91137605620f1c6bd0bc22c549098607036a2f14777861321d22d4c4f687ab0ece29dc4d7873d31ae5d9c9df86af0aae078a093c6bd2426224c3d68b530f5622cc40d86071e760e0c0938269239a095c33d412787061af490988930f5a2d4c3d58897078a181c093866f10422d543b389af1fae35dc5d782fb0982510a093cb1510f64734093882f90422d52093c607076e2d142f08b552a0a206c8839213024e1bbc41789ef14f22a1c96e94390c223bdc44b88bb0f6a04c4c44887d1ba60f9c176871b126120be30383b7168a54142f088d1105e184a468cb550f022ae440d91070d1e31cc52691d50c0e0edc5a295050bc2049c377921303d22a0c45d887d0c2220be4f6882e90fb1e0455c9213094612b413c8ad308ca29dc44b8dd3026262245a741e98bc2325466689bb2872184444b84a30262247448c88fd13aa4142093c78115722d149098607111a22e45428a83150e27b45168465024e293496e94390c22536c56991d503d1208658a9273166d1f1e8808b15071e484c303806711be48345a2950528522ec459b810b16aa37dc2718c7f13ee27ec8d089bb0d1e128425184ad0d221a34a6d8047024a152c47f88fd1a62417c0ab895513b20984abc8395006909a61348b5d218e45a43e3883484d32a745aa8607076e2d1435e888d103622cc88381b50b1609a43bf88211baa042c8118be515a60f145e741b5962a181c0da48218c72181c1db8b4522be431c07a8b5d1042375a091cb150c0e2a74446881b02462ae443e878106f6437c5ae924b036b0edc4108b4482472c543038a9d2426206c10781b50ece23445808fcd14f2241c03388352a0a048a483c88d11de095c43a48d18ece0ddc63a8257239906d64688b010c0e0edc5a28b1510422d740da883491a3181c1db8b45041e2a74909888d103611348448ad3036a3e2a441c067168a178430392132a0a2c547778b53153a21f441a87c7160219ec08583710272473444b8f9301911f1e30388df30261f1c33d483580ce2d143039213153a2b4c41a90890cf662f4580487d80ce2d142f092130c0e541458a8eef16a6206c43e8b59218e2c04153908915a521f65a285e12426181ca828eef16a6218c75f8a61094237d466697f315a520d654e8067168a181c9098ad321124bb458041b586e206d2410c5e111061af47778b5316aa206c4599273166e20bc4f688210c262f141c182211572119412b887a905f2d549398b371036441c4418a77150a553496f881723fa22ec3da83c5082e622457588259ef2531a410ccdb20d61af42f089ed0c262f146928fdd29191f1e1c188771fba34723c6d3c100564052381c13f0329193e3898a2b14922a0c6ab9899117222ec3788d79124a38e416489df14c919365ca8111171a4bd2323c10f077918ae3f1875a8c4b12cc35d8e368c372a0c4dd8a8513da1afc30981250d21170e8c192708b5f446c9b28b9083432cc470a8f1282232e541db837b0342080c3ba88b52756139c0888d4711de05d4327934c8b0b433c5cb4573871a1dd45a38aca8a5312d4396418f8ce23d82073c6670bea31ac8078e730a5240640738835097e)) (q (ReplayFast.packedGroup 6 0x630c456820c82733de412e94470781049e4188501170a5a6433141239016217c7be88311709044646f8f15065d02fe4b080bf15f103ce023812501fd023603e928880d72e1442f405581e60154046860700d6162c8b6888d16ae53f408888ee822b019c3cd406b80ce2d140358ad300aa03cc3bf92130c0e10a463a8bc5144e2c02035c0f300aa51e43bf808d16ae181c446806b171a48d4088c0dd04d101ae303805501e60dc47fc8f9502161dfc6af8dd5011a51e454e871f16ae1434909806727ca2d14a828b0102724b7c53b8a7914e229f44f689b9121e38dc035868d0d2212142b6806d008e049425b8da71fca26fc4e281bb1572253c01482c906be1ed4161827508b2054c1cc80fe81e702345ab80552426181c4468b530f5a04443c5877315720edc5aa94112a0a03cc1b88115160204e416488931d0a29dc3f18a231c9a341c0dd8e1b074e0fd47d8846b2982045e156820c822b0dc417a88df1a92535483e94c481e7181c02a81110ee60edc5a28b5316aa5414046888d01e65042088c08d16a6181c4468111076e2d54a088b450bc202345ab87130c0e54143d68055242603cc1b88d5f27ca10a472f8dd516022a7444993e3021604e453b84ab12ae4f345118d851a0e315c892819d260903ce0468b570f5a01549098ad301e6045453b8b9f11362c041e98122822b19ac5698a231cce4d7455c40f38bc202345ab87130f5a01549098b37021604546ff8a9d0cee34d45808b9f07ba54649f190f714ee29c49e682ed05de12ac5158a49144626e447e89c10fce1a440798928822b1c4c3d689e913de27b44998c0914ee341c185889a822302345ab8b530f5a015490986070222541408a8dd50cee2a7408b8ad31a8a37fa091c18715d5045e0468b5716a61eb430381112a0a015408a866b0cee484c44682f5291a0dc4866889314ee27b4035806d045e296471a964f08be020a08ac111168a02345ab8b53022a042c08b854716b9045e5a9808d16ae01549098d5f1c6a2b4c55c864929422c0208ac08d00aa2234b598e7682230234446806716ba181c3268054811b0154303808d022217041db411180aa023433587851df22234788900f1572397c1b88ad306fa2f1454e9603160221d43038b452a0a17848778a7713da263c30b8b49094206ec0e392411aa62d4a046c11116ba2374303808d076e2d1459b80550f0a60a443b8a9d081e2c041b8811715a6385c4f8411180aa1e14214808d16aa044459b8607076e54145a28f95021601543c29213153a103c580951d21122bac56982f706e204544c2931721322d4c20b87c119223fca08aca85150636147258747238d04460468607076e01543c290bb153a103c3039505168a042c59b9213160242245f2937715a60f1454289ed28d201aa046c0550f0a04440468b5d11ba34a408a85251c6a0ada08ac8dd100217149c88c6e811b0444580808d168a181c7ca810b166e206c9098e0d15a642240d241118d960152046c607021601540338b9516ba38345758ad309c22a0c36592ca80ab181c0468055071e044408a909f076d0456046811111d2181c02a950520d604443038115134e2d4c58a8b370216055c3b691dc822302345ab8111168a049c5ae88df29de04545a98b1500aa0e3c9069311185e055a088cb5700aa181c0918111166d048e5ca8aeb00ce2c4c50d41118c0e2e54575806716ba04545a987ad162a269c909888d0c72177ca97810b1d621b1c3628123117a429c08883d5157207145dd41238bbe1eb45428a83144627b46c28ccd0e5218542e18a10822b023402a838f162a484c30387c702462d7459b810b1f2a316c5ab81271d662d145aa8b95022a3dfcbb389ae82af181c1db8b552a0a07a2091c0550cde02341c78607239a21ec3e383b70ef22d745a2812716ad01560918b4500aa2b4c49e808c8247055c0918b5682af023402a8ad30706181c54e8b152426206ca5b88a51ece2d4c4d383b716aa2ae45a295050e26004c2f08fe3144a37b44f489ef037606fc3db89d31fee4b9498d8aeb2516277a02ac607153a023458a830702b206d45a283b7172a2bac70b83d32302055c5a980551572215470941b5811a05642f0918100a90566183883502b1061ea8788df06ee109c4658cf30b7a53d20accb57011a181c5ae8127036a2d145ca8aeb00e6055e419867b1555015600f8a9d162a01544c8408da426181c580808d15a6055c54e8bc5030e2d740f18b9502b1078e3038a271689061e3038067030d055e046815716ae078c46e91550c0e02340ab8b5703c6086c033950511ba2c545a981e916aa1db483d423b8eda0c9a10dc8dd0cde17c46cc41e3818a181c4468b5d03c619bc8078d9883c702340ab8ad31602181c59b810b1f2a06945ca8aeb09c25e9a0d2c3dd2426181c5a29505144e466c9448be500ee108420f89f722c6250c98e4187a1122d120acc1a515d50236446815903c6061c3b38b57011a2d14033923483c7056430383b7168a02345ab8dcd02b2181c1db8b45011a2d5c3bc85e12a0a2d545808b1524262d740f18a9d06e2086c64a8ccd1376392ca1c92dd0c22224ca1e889712ee1c6c03882732391086e1b882f50c0e0edc5a2823b153a2d547eb8b01162a251c4b98a8323fa446c16c8ab92786028c8d3801300e20d7c1b88b55041e1c9c83a81bb0902) (ReplayFast.packedGroup 6 0x2af406c809d130609f44e4882f10da036c15e8f6322be007c1738e0f115e00ac947945085cf0fe49b8945081b72af4446827d172a2724417886d05fa036c2ab82e710be51648108f7300c90b9e55e80db28a6155c99e80a304fa2e5456589c9105e21b44c1809d01b25efc1bd8b4505fa2be420b85e32bfe0ef4173945117b22f7429a853b0b9a164c020855d01752be65ae8c5f166d155e55e827d0aae2b2c5ca89c9105e21b45a28b5d110e03641bd82fd1c5a0d240f684172e4e2a145168b5515f22d4c69e8b568b9b22bc1fc8bd926e251442e685590a6a164a57cc88d1625036e55e827d0aae2b2c5ca9053139220bc4368b5d1306027406c97bf06f60bf433d80db15f12c4e81095eb0e75036e44682fd01b658f40fd83452bfe0b9ca289021016120be55e827d0aae2b2c5ca8b5d01b22d149ae852d105e2d5a57ccb45110e0dec1a484172e4e2b3e5428d85019114b604e852d1db92b2e46b89c88b5f47f42d74abd96b62aae02a8b2695471dcc64c4743a28e2d7406c86b90d061d0c5519053220e221c45c8a85145a0242551c2fd1d1e17cc9d694cd20311d0e2ab874288873cc422145b78f4e1e8c2db936895030d5c9414a7d85ea0d2ca4293c294f34b1c17b8f510f8221f43d081051a1129968268c0294bb1f043d18ebb0f4254c4b614835a47a0bbc41a44838e260d5cad2825703920bbc45b93f911f2120c6a0433d81720bf4875866309fe59cc86c834f1e92038c19e810f227d292617a923b148e425a513c36f05ea48ec52394228e4b21543928d9c944b0bdc1b78441148e302c8c283488c9b247492a89390c99286e299936309564a2a508c4f50081282e04b97449407345444f87a304aa3cc24f8c27114c2346c52f911f12325a7438981c121fa24ca185c7fb11b20c2c46749d185de23f24e3c4311ef927069cc904c935f236c9cc8d3322d526ae1018eed2cba506c9a68a4101823b24b3649a387e2236c218915b119e2fdca13499b91b61f246328ca9182a131c6ca47df91b61f7c4ccc8db18d9264689087a0930b0fac17b8331065a0dfc0f24147828e5ca2301c8e10c0525ee2008f8492cf0dac17a834692c32e1412e8fe0928f2f5c601825b2099094636d8250928b16f4c29870e92230d2c2ee95bd1dca244249ed8cd05b924be21b88db2689246eaa084fd0ec507361ab886514d6243c5308d1b00460f6c88f807f18a2216417682ef1b3a37cc25884a3025e23dc22c896305920732483c2f51b422e14104825d1dda4da247fc1df192e32dc2c795f891c724a417988fc91a305740b091248e471f9452f8c8b14ce1a3cc458722913761bc6ce48839c524cec30a85790956246447e82ef223d21f69dd84cb0e8207641948fe68e471f9467e84e33059110e8128723088521d64828d6090770dbc67a8f0325c111a617e936908d20f0a41ac5eb137920ce1ba82fd1da120c6bda9440820b096c12a8105008215642b18998885f10b4217482b8f6e2eda3f9c42b0fe5207e7819668900307b496747f3997e46cc8c28ba082cf0dac17a965d08ea35ac0b38bca8f8f369c830879ba04a3384207478da2722494508471da5ee02e48ef889d2cde2e14814866286030ef413fcf6b31d909d63898d571d3107fe3398c41157902ce33980b3060209d400d81ff04fe17dc2f99571245a142a13ac6730f1209d2180c18b06011b8614e87508d3304c41f342b587760f0c1fd918485630bf415882b5115a0eec234834e8cef209c41182710aee2eda337c8ff12bd193630a96f1010118764338a5f110233fc7608bb88c2f0e2c04380e48a8f0c0cb6e41d7970a198a061c1d70186042442f41d78ed213240eb82f505fe438a0ebc85f0187210426486990ed21cfc2a390572a921fe442e861706a21da442084c90d321cfc2a390571e86281c2f985f5204a353c3d581d7003a187433883932cba0d3c06196d90f920c645ad864d16b11876264876922b9075e42e86170c3a210426486990ed21cfc2a390572a921f8c7a18a071a9e19cc1ba81d70c6e1ae487c880b26d25c2c7728b5d30e22f9230ec7691a9e187404a92488c3b1da46a7884109921a6439f854720ae552430e866f1e86007480b85488cdf13243eb882b012a488a326c8671f7629841e28ccd0776402230bc7690aea132434c87690e7e080c10490570be3409472645c3868a53aa2e0c76909f22e14060974b097a540424f4547899240940ec873e89c30dfc926446b8f4e1e8cc2985b729c5110e812862d0c6213140478030881f409478d43d380725a9a031d4cb11aa1e8c1d985f30f461e84ba381b7289e130c0318662874f1c4c69f829f279d0e6625984ab1a2e3554bce8278871f1e1ca53432f89964eca193d4fb1b7d0c2e22284430082201c3e18c0d0b6a1e941d488a885f71aa45e042d9903e3d140a9c45102a61162168d1311a250b0e34387f918550ade1f098a4855b0d9488e42a79026413213ac27f05a20102134ce3309d22e12131c475107611e212bd3fd25b6389a10dc88d060e403c27640e98996130c26485f300ce05ec42f80e91b2107a6131891883c709747bc83af1d99073e88d91fd12490716a428c34837f1bac3898c471b0226e492b98991a06507434684e51d8d06d695b81ce834b0ccc195878d2c3d05663d195291091055e1bb842b0e3a0d241a383ef230a))) (q (q (ReplayFast.packedGroup 6 0x66e5aa8ab919262d4a0c3c7e5217905ee469819a82af44a4a74410f8b222a5207cc7a117121574806803081b716442c187a4813b199c785406980d25f84034945701b60274220806905fa09447bc825d187d036e04e8441030e0bf456580db070e3de4c61825d177e04ecb6c8ceb082a078a06dd45700d1027e2f38b36813b0bf40348de9013e2d6c06c8069001a027406d825d0c9603e46ad40db81861d9c6a5409d81b601a417e809f16b62d145ae8887013a026cafe837b20a61c241a390992ce22a0c4dd8e7304ba1d0c2ee8e710545027606d806905fa027c5ad8251013a151c93b90c303d5036e04f8b5b130603645a28b5d110e01a417e8209036607ec42f85dd1dca036c84c846b15062a1c3d58bdd137629347bc8c37068a0ce407886970a961ea43f18b5511862aec53d40db813e2d6c10480d902ad027e04f8377021e036c62d88cb02af01a417e817b1bd20974235410f813e036c17e810f1ece23a40ab410f81b648aa04fc0db111a043ca08888d00d209f4a0b827d00d22d745a288870f560cdc5388c8b23d201a417e8b5d013e42646f4427d80d20dc413e87c527763f1a13ec06920ce3f84b38846919d5043e06d888d00d20bf40bd94171bd2043c0ec90b681b7036c03480c30ece050e74d8edc81b701a406d837711960824a2b40db80d20bf406d876d1bde47ea09ccad316a62ae47b88b0081b7036c446806906e238343f988ef2136331c77d410f80d20bf40bd90671bd211ac55040f98286206206dc88d00d20bf495f885f2c9a409420a813880d32af45ca827d1306027406c80db168a0e54173806901f2043c1588429056a37f45ae8b570a1a221c5808b5315a62c9c55c8b55220e2f146aa864e856b036c04e89830a1a2e5406c8b45082e11045ae9053110e22f45428a8313da28b45aa910716ae14b455c8c7316022d4c5698399310d0ac606c8b95168a0ad420b844105622d7459b8d872e4a5bd215ac0d901b602745ca82fd1bfa2d748299107168a2cdc44390c11172028c5428349069e36141be81ed0d3a2b649b78b54821f2e5413e81b901f201a406c80db05fa1f8c0a1820d021e0ac41a78fab06fa19ec42f93e900ca614caab42b1972a105c2208b5d20a62b3c460410f972a043c0a1c43d0561043e06d80690852007413e87e3172a06e407c809d041a043c20b843f08823ccc0208b5d20a616c44608543150a1284a49410f85fa0d3c5ca82b101b601a4214801d01f209f406c82fd267a630c1de82b517b2217c0328655092e12e491f985310e2109a07cc06905ce2e5413e8983168a0bf442f860501f214ec5ae8709110e050c8e1810f0fc6150405190c1166d15064c1806905fa217c5ca827d0c0a03e429d870905ce2d740a191c3021e203406d801d01b20d241a787592ae221c44e4855717b216242c69580821f0bf4a90875b1b1213cc0878065077a05e41fd81948a77202c5a84143972a18145d8809d01b2036c5a288b30e122d4c0a1837d0a6b2b4c5938ab9162a3c9c54e414385fa14d41a440f9972a09f40348b45082e10fc22087db16ba20343ad84d71b0e2cda034c2e7172a09f45d8809d01b2036c5a282fd01f2217c3b98605004201a44e4853b06fa164c21f843d088201045ae8709101a14d42a08c0702862b7a2c9c9c905fa0d1c2ab87550a8114ee13e82e701f20bf442f806913921dcc5ca8bb1013a036c5a2867b109a21e429d934516ba221c2ab85410fc61d5499b90c08aaf3ee4603454197b22f74558449b89361d5c5f4453b972a2ec45a28417087e10f4220833900822d74829880d262e3b0c3b1406981b61dcc0108b950c0a2ec44c1809d01b22d1417e88d710de21b45ae90530e12221c29a834b06921d543ab8417087e34ac7ef91cb109a4e140c99317150626ec0348ba51f5a00c2034c02d07f6176c2df854b093a1a3403486b9029514d617e80650936127429a80b5200a3b241a287a11da21f3cbb445358146221c426933d2aae43040b987e3077a2f743d040f981b2036c5ca827d1762260c5a282fd10be181429a93c310de272435c853b082e10fc21e844100822d7482988872e4e2a145418a87151636144dd8a4d16aa1a4459b8f9f09ca03e45ab453b85fa0d3c966820d174a096c9bd4535972a09f430280d905ce036c3c880650936125c29a82b506fa21ccb01886f2aae15044e4803d0bad14d65ca827d0c0a019417380d901b610fc29a907d2aad0ad606d8b9505fa0ad47d5825b041914d65ca8b4511ae2d74443827d20a61814032848101b20b9c06d87910a1a2ec44c1809d05fa105c21f843d2e4e01045428a83150e2a2c5ab8595137629345aa87e50a5a2ae407c86910d2e15bc35f8b3716a61544580929d13aa3d4a07ccab90fca165420b888701e20a8c12383a901f21a3435c8b37115e2c043d5929c85473f845ee83c081f328b455c8b01059231cc71c85710aa2276c4eb800701f22e440f882a28a5b2bec5598acd16522c8c0e395b085cf09f404e80db172a0bf4a2c8ccb24ce217c3e4886f0ece4b341a58065093a125c881427d9306027406d8b9504fa465c933877f08cd09f6296866b1546027406c80db172a09f476e80d912c22e1412e94952ce2312c1588acb103109f63e88bdd03d63b745c285fd04ba151c7bc967117ae0d1427a8661128a30c206dc37b2f7e) (ReplayFast.packedGroup 6 0xa340bf8b90817f020c02b8ab901122d5c2ee88511602019c5a285e70bc22cdc5938cc9198e235c5ad8e4d15a603a4324877f16a5022606c8b5b00aa2c9c0448067168a2374055c5e7198e2cda044c0d916b60154593808300ae01a457584ed1852078c59b85e705a62d12041c05700d22bac04188a50b8a13b2041cb0100ae2ae44288b570bba020c3b38b5301122d6c053c64901373934569408980ae17740348aeb0112235c72c408980ae17740348aeb04663962041c05710ee21ec0418b5b11de01540338b45164e179c3338b36810717740348aeb0a76396202bcb01041e015c041837b01122d7404d8f63017e2c9c02a8b5b01b22d5c0348aeb11122d4c5aa83b7220e1c4c5a28eb70bc22a145438a8b144627b45168957149a243c7f18d3d05e6084204dc09b0cce35ea044c0570336019c1bd808316a6015c02580c5160201a45758b5b00aa0f3459386671992063c961878716aa090c5ab8713011229dc51187291a0e12849c9408380ae0af45ad8055052e2c9a02bc06915d6020c06c878716b6042c1bd887700ae23746b88b5d15a64b2c0008a8280af2d4c04180d916b60154593810b00d22bac58083cd110a1e1c59b805716aa21dc0c788dd162a2d74271841d1b1e4b2ca8e8d870f6e1ee45428a83231a36144d081290c5e37da041cb3700ae2d5402580c5160201a45758b5706f6020c0338b451116179c0538b5b11ae53f478a887916a62c5433d871309c602ac70b893f1c6228f2055c8d71945029e1bd8b3700d22bac02a810b164e57f458a8df713ee3334000932515a6029c5a9408386f6015c041941111de3d92041c05700d22bac5ae888916021074b938a85145a441c4308083168a176405595fd0121020e02b806915d62d744448b01083a5c9c5428a2d131e0dec5ab8b55166e012c0629273162a1e2cafe8f151786317c0518c4f03da34f45a989e303be3efa02bcb8100d22bac5ae805716b6042c9658a830002020c5694057a08a139c06c804b018a007c3ba837b03cd012e580806915d62a7409c805728a6058c59b817b0eea28c446b8b5d083a012c54293171d6e45945a287e30c561b9c57f81b52345012e09c8a9d00ae514c0bd8b1702fa269c0b18b371462235c5808b270eea27b471b86b900962d740348aeb083a1dd45a28a571b0d05f609c8a9d00ae05ec0349453162e412a0bdc16302722a7402b945301b22c040348aeb16aa0b9c5ae8889083a441cb938a85145a02443c094b32a19058e02b813901b22a74580806915d64dfc04d926d057a2d541db8b2711ae2d4c5a2850516ba1c4c2f091071d6e2a144ab82311c2d015e09c805711ae01a454e90e505ce08cc5aa405780ae055e03497d080af2a740ab8a51004246d40348aeb1602058c5ae813901b22a740ab8a51071205ec55c8b57166e3e540be849511122c54758841d060e2c9c1648b53134e086c5a2835313d227bc4f98c8b133e4d8c6048a4d1d063adc73f8f3d0072247c3f18b9112fe25544c9824b2476354442b8715073a0ad402b4353968a0b244468e370c2a1ae4099806d06a63adc8b287e30dce50b4a0688a12c3e0cb21a9ca85150e288c5268f3d2f0e0ad62e38d0e84374c5c3758a850c36288c4f68d851e7a189430a891d23064fca0becb3700d22bac20e8b272852269c9d0956b0d722d14b608bfb262d058e09c815700d2235c119415782722a745aa815711ae3994173415782f62a7409c816302ae2c541db8b4516aa2ae406c8b57160201a45758b5d0fca3adc4108a8508ca52620b1c17b164e0edc5a285e100d22bac445813901b22d5c55c8b55153a0e2458082c91b2e2d4c46b871316ba10743f28eb715a20bd41188a8515062a2459b9053145a255c4dd8a7f1f463b3c461915318e6340c17985770f62028c07b90ff247a46640be816282f704e454e871102f5061e0c3917e82f72a7409c806915d6426c46b84ec82732a74580806915d62d6c02a8b270cea05ec55c813916aa1054569835306fa51ac8e68b570353338c5a9417b953a2d6c02a8b270cea2c040348aeb072252cc1c78b171af62d4c5ab8b55264a1eb453b8a232a0e128410d8097035205ea10dc055164e514ca598b53162e2d540348aeb24d60e44b098b3721da02e44644139953a2d6c02a8b270cea01a4575839906fa4e9c20a8ad302722c5401086a50216086c46e82b516ad04e60348aeb110a2a743c284a716ae26c409c4415a74e19d40349011012e393c010822f2b1211821ccc05521362c9a173ca9d0e8a235c1cc89f714560b9c93598db28a6032471880908733235c59b8d17192a0b9c93598db28a62c9c4d38b532a0e41a471b42e791ae03643a2909b23c241f215acb3709c61d140338b450bce2b4c0348e1716022bac4458b5b00aa000459389b313ee191405182b529662d4c389925326490ad6580806915d62ae485a837d03de105c83942b180d22bac0338b4511162cdc5aa8ab9162a2b4c2f38ce916a60ac4373810b16b6235c8ab42b189c6019c5a285e700d22bac31e89f700022d6c46b8cca85472c04074c02105461a940748ad285472af40cdc8d71e0d03a60348aeb0cce3f3c25080e90335078e06c8b5b1556078c3bc806915d6199c4ca8cc904fb0dc427641e381b22d6c02a8b27218a2b4c0348aeb03c6481c66341e380d22bac58092510942)) (q (ReplayFast.packedGroup 6 0x37c02580e9164e199c07a98bd16b903d6333804b00d22bac45994752e9e504407a84ec81d3037c5a280a7009601a45758b2715a62d5459b95e30bce2d6c085800113ee37da06fcb45014e012c041806900aa17845ad88e516aa385c665907916a61ae435040a7962a029c025837726221dcc08840a7814e037c025877f16ba01a4575837708aa460463b8ff9076e162c5ad8b4500aa2c8c5958b2d1ef62a0c92680011599037e05380df01d2055a08ac04b06ee0d249898e9281d3012c06f86cb0fc1037e074804b0f163d9c63b80de81d3012c1bb930f1579037e5ad80551b8502feaf1804a814f2c540258069014e422c52a88df071a0e0cbe840a78ce2012c9348377009628547748c9d282102265ae804b06ee18e40418b170eea22d410181fd003e378c2b984d908c62e642918b44810701a4575888b111214ac5a2405da9b60e9a02bcf59177d012e02e837100ae01a457584ed00d22bac5808ad3078e017402b804b018a022459b808316ae2ae41af801d017e037c3b380a70a8a04a474d833510bd029e3b3806700d2385c5938cad0942029a06fcb0100ae2ae4025835f01062d5c0448b37017e045415840bf80ce2d142f3806915d6222c56983c71c2e0b245a981c70c92348c5ad841711ae4d146748b54814f06e4871408980d22bac580808915a6015c55c808316ae029c5aa818716ba019c5a2888b01d202fc5ad8649022a2d4a05fc0a700ae02240418b5716022ae40348aeb15a62d540c3819b16b9029e02b804b018a02245698ab91602020c5ab806915d6592c5ae917f136a26cc4c78001149e2f0c5ad8b5301be119a044c37100b9020e02e805700d22bac06c8b5b00aa2c9c041827d2bea0be40f1408380ba0dc406c8b5b00aa2c9c0858083150a0224afa8057160208ec158408980d2616c575408381b22d6c02a8b2700d22bac580805d0096015c55c835f131e0dc45698a4f18922d4c0dd87790a2e020c8bb873e81072d6c02a8b2700962c0402b8ab906be263c0348aeb00ba0dc45698c490376293c5a9851700022a0c08582b130b5017602b8b0100d22bac041808916ba029c59b805d16ae03645ad84ed00aa042c7068b27017e2d5202ec05d16a602245ae80a7166e01a45758b01083a2224025805715720d7c062881b0592046c75b8e7f1a1622f474197270fc62e44492905302c626d4525917f252e149c5698f531dea171c58a877314aa1d7417a94851dd5058e053808916ba01a457588891602107408d88bd02162d6c8298057157201745a9881b2e4e1b9c02580c5131e293c56991bd1941046e02b805d16022ae40348aeb01122d741648b53014e1074025835f018a2a145458975131e243c527845115a60f141178e1b037608640f68c4f219e30d4c12405d81122d740348aeb16021074444804b00ae2ae41af871f00ba046c5ab91072e4e0b245438a8b149a243c71c882708a24a5c9fe8577079a5a7208dc05d16aa02245ae80a7166e020c580806915d603645ad805502162c9c05fd16518522a144fc8b1480bb022402b806915d601745ab88a509d90176a1487670112015c40d805d11dd029e02b80a71ff202fc8e78b2700aa12545ad40bf80ae2ae402580a71ff22c540448b5d160201a45758b55017e2d5c88381871d6e305c5698a850376119439340a780d22bac580808916ba1074444804b00ae2ae41af8b53014e2d5456880bf16ae441c1648eb7150a2a1c5458a2d149a243c6a18e39104e115c94b8f530b2e05fc49240bf81b2078c3358db2814f2d4c0348aeb160202245ae841d0096015c55c835f014e385c56983c7038e348c1648b5701b21db45ad8cc91555029e02580c500ae0bd48628f6d1c9a2e142fe8321290a4c64776945f189e4cc473140899602015c55c806915d6019c5a2888b017e022466385f311ba235c5ab8b5b0236029c5a9411b817e02242f98cc900ae1d9c7fc8e4d0545022605f804b1602015c55c835f018a01a457580890b8a29545ab8b150026046c0f68e4312e6346c104902502c650a446b8b5b0002026a0b1cab900d22bac5a98a4f1df62b4a094c7672156433c507411b817e02242e28b570252046c26b94de8253028c1a6834b2a82290440a891a82372cdc0258a55162a020c580805715720d7c062806915d619044fb89fb13fe346c48589d3129a35fc8d88f35037612840368c351b4e409456986330c6a293c2908b5281132cdc05f808300ae2ae402580c516022d540448a19162a004c27182b11b9a2d5c08d81ed189e30cc051906f0c8233c44fd81bb121635fa08dc35f1c8625c46238d810e9e1d448b186410e361c643f4930481132cdc5aa80bf00d22bac0338b451116020c0258b0100ae2ae40628b530e2633a4569812916b6042c04481ed027208140b1887911ba046a0b1c6710fb22c5209cc2f514b241bc9e1412980ae036446b9202817f01a45758067168a222c04180571572012c0628b01164e01545ad88d710ee21e405f867b0efe1dcc5a98b5519d22b4c17a8a7d038a452205fc057164e01545ad80d911ae21e443b804b018a19ac05f8b2700aa2d6c46b953e817f119c3c84089989e30cc2c2408381062d5442a804b1602015c55c835f00d22bac0448b57059202fc5ae841d220e3adc5428a87151628b4526890f0e961d3471c882708a2115c0f885970aee) (q (ReplayFast.packedGroup 6 0x413a0abd41315d5052e03087ab027204a422687fb00ce0bf41c3814b1d4e05220a5c13916b505260548893066e0c7c70a41398ff623643e1944d1c3e04e41458ca882732364a26813906161fec0a4983282731f0c46c87fb11524e84145923a813b0274b5441298ff62fca08fc60311c21fec7368c272c2a1c2a07cc29f0fe9018e07e89b6807b00f4220804b007a047c07c81290ff61f04a4a87a1020a018c09c8bf50e821dec3be80210492342419193bb07ea0ca42c1926114f219e209cc03d0ff61f043d0806726e616d4601411f82521fec3e094950f420414033843111c23064660841304922e2a07cc04b0ff61f0401e94951466018c08f8ebb204a19fc07c97e2823f1fec3e087a1007a0c2c0949495020a096c03386dd023e235422283a9076601040c9885f0ac6156402f814b1061047e01e830b00ce385445980631eb602a403087fb0f821e842a58b450dce1a346d48a04807b1fec97487fb0f821e84033812902f64db43a09373007a05a43bd97670b0263fc3b2813902ae01840318247168a30340c980a910c6298466689a11482235442f8417204a188c30f8b5b04a6047c0188187029644d41e2868507422baa0bdc06303dd05a63e0816882731fec3e087a10252019c09c877b02d31cf4a8a8bf482731fec97487fb0f821e8403181392a620314030812910365b0c46c816902f6061e4318a5f1b0205f60338b45166e179c5aa8df7162905ee1238067168a2d6c4318a61199a268489a868515d65cac0f78ad326da393a0b4c067168a38544318b5b164e32e4530415780c61fec3e087a10252019c2da90cb26e65c52031c7fb02ae235422087fb02ae2354c6c87c10f4204a49b6873d0e82445c3bd80632ecd055e3e087fb0c16236430180610f4204a40338707209a1c1412d892d0ca64dcc0ab81638ef62fd20abd531108e1df44318a61199a055c1838a6e82af055c7268adc82af44d470a90c515a504e62388765036904a63e097d6823746ecbb68846822b125c3a04111816a099a085c2fd001a11140d38e4d146a125c3a081df259a530419182b881eb2f5432340e98f4604143d04087810e5e92073d04d2229037e0258438817b012c4799344815302f4054831881b3012c41c40bd80ce2d6c4408b5c81570d8c55440a784b610f4bf8409f8c22184c03d9254813b5a942c68a0b29625a049dd9588810719cc425405580aa018443381f3017a2b22030c04b16b101565308ccd118a2d6a025c055009601840c880831df502261e28a1e8097012c5aa408380c2431402a404b813e018402a80a70a1a1d14044820f013a1e4406c8b5b00964314085404b813e2d5c04f80a70a1a02241078745013a1e4403080ab0096020c3f288b908ca2a12055c0ab166d012e044820f0e8a037c02540ab8112083c3a2804b0156037e2068b5c8157027c053850d0112083c3a2809d0f2203640558b5a81b30154030804b11ca100420388aa81571d1404f91070c72029c041810b015502760538745013e012c03080550706020c9f28cc519922d745ad810b013a441c055d17d11710276025806100aa0e0c6648b3681131d14025806100aa0e0c053850d011202ac06c91791a3a38ac43d80e92b7a037c04b8fa9013a008411c8c3903a5037e04f805500c2012c54680e712450366044806100aa03645a28b7f1539036604480ab16ba027c5ab9273014d02ae02580df00a9022655c80d9018a1d1404f804b00c2015407380ab01125042055c04b00c201541c18067168a237c05540d9818a012c03080550706036407a88df27ca331c55a94d505ea10dc1169013022903d655c804b00c20e0c02a874501b2031404480e9198e027c110941081d3027c02a806100962ad47c480e78f02391206cc0e701b22d72044c04b01120182073c04b0c72039c5ad810b11be029c55c90c716a61c4c14d40e78096578c02a40d9814e18e404f804b01062d5c9398eb3168a042cab18b5a813f027c025806107062294169409f8096018402a8ee7168a027c0258061070622945aa804b00aa01847738b370096018402a80d916b63b9c0858383114a029c92388e91e4252dc09c8c3503da37245a9405580aa012c0308383014e020c55e9563198a1004bc78bb1164e03a43ba80e71aa21c4c5aa40e781ce2d4a074c04b00c22af4ab18bda81cf015455e804b00c20e0c662840125de3fa202ac04b00c20e0c593805516b603644728cc50802039ca1281a50e6a3fa2073cb5300c2012c593805516b6558c5a285e1014e10041c180831aa21c4c025956300c22d5466e8bda811305a466240698a6a2d4a030c04b00d201840448cdd02ad01a60348abc8113012c46f948100c101a6044806115ae01840348d1f009501a65ab806900962b4c55c835902ae037e8488a9c817f07e423e4069811201a45758ab9017e2d6c0d48ad2814327044d7408980c2012c0348aeb0ece028447488df011231ac27640898096028446f8061014e14340348aeb166e022427640a180c2459c02540618096037c0308f6700ce055a030c0df00ce2d7403480f501d201840738f7f0d360282073c0f501be01a403383b701d20184c06804b2ac6029c286815701ce02e494240f581be012cab18b5b0216037c033804b2ac62d6c5ae808300d22bac8838ad311721a9c54140e981be012c23783b681bf) (ReplayFast.packedGroup 6 0x34e2114cebb099219cc420900d0fad088656e819306ae2c2a10dc8891179084e05c887e810f5c8c0434211868e0dac1b984ec8097012c9ef42058096501a0fcc04b0df107ce025892a83cf012c29841e3809635620e9c04b2ddd071602590d68373012c33c41b780960e4a0dac04b158106a602588f0834f012c33e41a580962dc20d0c04b11d5066e02588ec8327012c5bb4191809623ca0c7c04b163905f6025867e82af012c59f414b80961a020a4c04b15b504e602587948253012c5b5411b80962d8a07cc04b0f2d0176025878e80ab012c3c9404da50a10cc955403d8182367a019c04b007a04e4094804d00aa00cc5ac88b31eb6019c70a80a9168a2d6c5938b53166e2d54431871319a250cc8548a6114ce297c1e683e107be12ac25989bb0d1e360448c8c61129e27542a880538d1a1a540ad80528067013402a8139025200f40548067168a22cc40d80f9001a12042fb806102362cdc2f38b5b0d861b045a98b550e26218c8548a6114ce297c1748d17199a242c3478d8118ae017455c83612106099448e8a4300660bbc18f8ad280bb1fec01e81390252052c026805501f2018422684810bee63fc3d0854b0236019c24c8b5b16a62d145aa886314d6243c52f8d8114ce1a3c53089bb1342333459b85e701521c4c85482e90d821b0c006820f00ba055c54e836302fa1a5c8b7831f02922b4c3dc82ed175505f66c08067166e2d1454e863f041e315c054819280bb019c5a28b55166e360462b85e7015205f458a86ed09c601720abc7891b95046e5ad80a910c639345308ccd1be22b4a07cc04b16b2046c0338b45007a04e4094804d00aa2d540a580a90ff6206c4318a6114ce297c3478d8102ae2cdc62b8ad306ae2d6c0338b450bce333445986c30d822d4c0b4933f0e26261ca4a891d1232010c47e8a2101f1055e08d8139025202a45ad8c0515a5046e01e81390252013402a8b55029602a43fd881b2c3e055c030818f012e234c50594b1078a06ec4318a611a2e046c35c8635193e2d4a0c7c067168a1fec09c803d0252052c02a804d16aa206c0ab8061041e02a4459818f166e179c5ad8b53153a1c4c4318363215229845338a5f14d626843478d81121e318431f819103271b9c3428067168a179c60188d515d6105c1e6936305e60e8422883a7051e48f20c8d61f00ce2d1482e80a306da0d2c1a481fb08821124812980b2f4a5a8c196418f81522d6c5a98b37153a1c4c43185e706c633445308a6714be52d473e83e107be26ec3478d8115d61edc48c8c610c7e52544a789d51442010c07f80f90aa21a520abc04b16b2019c5a28b55015222cc4318a6114ce297c68b8ccd12161a3c6c08157166e179c62b8b5b0d861b045a98ab90e260d8484190a904ca247452180f900660bcc021949515d503e627280f922a500ce47e935518e600cc3fa415796b6587c0548cd1078a055ca4a980b23da0cc20abc44d0e5d01d631a9403099d01560ab806100aa013409c8129007a019c5a2818f00ea2d6c5a9836d1b5a385422680a9199a0f444bb871324522b920c7cb5b02d236b20abc0550ff6300c053904c80eb17cc386806706da0bd4747974b210a5e941a4832d02de5a8a02ac14b0ff60154940804b00ea04a409c80a9007a019c0ab818f113a2a745ac8b5b15d60d8ca5a418f80961134054818f15b62b7456390592969063e025844d030e231453b898f121243c45b183b515e5061e0258b7715ea2d948508ac282af04e40ab804b16b22d6c5758ab907462b4a0abc04b0272019c70a86b900aa00fc0a587fb0076608c329804d007a0bd4747840f210a199431a879309b501d622380558ff6413446a80552a82012c026814b0252113401e87fb09ea16cc2d687930f4a211c13b8f8080ab1fec8268c0300aa41343fd88d5027204a4033954102ae198c1a08075299638520abc14b025211343fd8b851fc21e8412985ab1f0101d605c8061030e2baa02ac04b0ff6413446a88cd009a052c09c8129089a00f4033883f0f2601d4a4a87a326da06dc0d995412a8a38540ab80b9067652ec02a418781521aa4a5a8b5a82af019c46a95412a8a385422680a90bfe0d2c74b805506a22c9c0308df300da0cc41e2811b99a22d6a03ac04b0f26413446a8b852dc23c1402085bf0ac65d2a026c14b0ff6055c9a38a6500c201d409c804d16b501d6025814b02ae4d1c3fd9495023a04a4226813900ce4e7c6dd876f20562ba42798c1326e601d45ea80f511aa4f5c1d7857f02363d740b5822b04520c7c824867d29363e0a026c14b0ff6055ca4a80e9023a152c09c8129089a00f40548067168a218c5308a5f199a26ec6c082fd1806302c0a486e7078a334470a8b370d861b045a9831f0bce417458a8ad30f721a5c0268213130e2eaa0bdc1b50eb5055e0a5811d0ff61e8c09c8129089a00f40338157229a06cc01780751e9e1dc4030886314c233340bd82f5063e3854269417b9a3605a457a8b651586293c56e416995d6123c56941578096052c08e8139025200f46dd94df25ae12642d9850316b2055c4318a61199a346c0b48b5315d62ae45368ad282d31134033961f299638544bb979f15ca2b8c74b936a82af019c5a28af516ca2c7c561886314c2325468d81a1149e2b74b0f94ca8297012c09c81290f56052c5ac8b5b1d4e055a04ac669012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd24b1c80c10082178c3cd980b0c521944682416580c20594185ca9d06c62c0211ac6d902fa17fc3cd4165846a1b6417a83511c9e025c7ba832f0c06074431a84bf2f2a5e940b280e5044a0c2a30dc3611571185e58683611589182e2628d6e865f0bd442f8235065e0bd41a88e4f005e517498c802d073a56f41a583470146105c62f8b5d2a822e947f0423580c20bd41a8923b1eea0cb419580990062076c17d40559086212411a80548c0b0bd442f86038be6409445885ff83f630d2154c1fb0bc60d2c11e81730552112a2fec85d03f637722fdc161287d17de1048c3488d73ab423584cb1e623e822fac741037631422edc02f005a383c5d283f10aed17668768cc312a239aa2ebc407048108fe11e823f0f12007a2e6d61f2bd2602a2e2c3b70f4d170e1f58565268e10bc02081131a1116ce08685af206a116a2d8d1330f4116be1e887a0816f062c05b457f876e5e122bbc565076e55e4231824102e215da219c2550d5e10bc21998b6820f05c4083816f04821e7c2bf45ab84b62f1a2cbd347292a1e8420383d1076e10bc02095cb01e9164e3f691be8acb20342b2458b8afe1e822c2c7a1146615fe1db80308aef0104aef8ce485971fb4165457387a2118a2b4c7d7031a0fbc13140b7816e19b4344453983163b5c05b82890a7205e22b3c3b70481035e20280d68acb101c3d04561821a118a2afc6731e01156e1ad8ab881071e0c061801b0105088621783bc832702a40c982211a31155ea05876b2e921cea0ebcf4903ad1516c1c839b0691150622d84608a770dbc60f4535a5a24a2a298c203269914b6bb38bb28a573da46be96bc8a4f5a94261961f0be619a4b5293d50b1a11ccbd9813d03b2021a291ce6b222643b2181c36f27720c0a290c76b1e3a2e64101940b0e7620542498c2d2a82290405d834e85af12f406b818d0c2d08063b5880504020b5c3b0884704ce1cea28bc4c7097a30e44d28d108937130c39d446b8ed63f12223c49b08c10f0e21c8446835f22fc220885f204a571c12881ad035e22bc1a783c307f602d42354143945e06a43b281428a0b174ca8b449b873a429431a84c3299a116a223c40f0061103608c846b29350eae1fb8f7719ea3c0c196833106da4c621aac07d06aa447c72e935120da2462129c14b0cb5082e20683e3008108161048b8504160d147958204845b22a4453840f19510716120980308c506d62f6891c829305240e2822d036906565698195007700ec01f82f51026194c42f41958066039c569904d032a094a12cc6bd1d95094e783819103e635240608bbe832b1eac00440578d72228c1d54009a18a3c1c8268e9f05ea22fc1298811177e231c9968a3501820d241b683b9041a20ec00681b30f4e119c01681950012015a129d04d05ea235460195411c9a3f845c287a126da094c2ac80312f665bf2093d541102a59dc09340e9986a01941a540e78f562b4c17a880b0f46039ca908447227a096424d885e81cf1eac08e880b00660c7c746844101d233d4073431f90161e8c08e803305ea22fc11980e710be048c24e831f2a82359c2338b09300d0c7e40587a3023a0bd42da963b0ab23844ab696fd063e00ac98140e7832207cc0738d4889cf13e4710914089cb1cec3a08783140d136e43186bd14c51366a96804089a7236c78389a3133512e61ae8aeb00022a9a253c2090ae912264318a61192a166494a84890ded12664118577104d0acea5f82b3113912566a18e5b1ef50e36006838c891f0bb4847405390b2014a161c76505850b5627f82d486771ff48a240e9a92a03a219ac33b06690a7e46d829e88fb00acb7c44738d061b8a238c6830e1d11be34186de80171a0c00540098d060022235c68311310466341811888d31a0c30244678d0615a2232c6830e11118e35a8b4488c31ac45a2445bae822d1222ad869168911262b08b44888b1b3c5a2443d8da62d1221cc6d7168910ce3518b44820f041c5a2410d821a2d12089c113168910a634f8b44882b1b445a244138ab62d12207c6d51689103637f8b44880f15945a243e38df62d121e8c56716890ede2af8b44876b2f7c5a243b38bf62d121cec5f516890e6644680a9112d0e4e44680a91d110e4644680a91be10e3e4438ea2815b15e405640358d7a00d21c6c36f0e39014e429805285871f041614389909e0f8a1c1c6bd20a10df644385ae86f70f54c4441cf910e073a193c437064d0dde44f8cf885730bf415c43718ede262a1afc5f7299d0d6622f845a86af0d5c743435386ea20221a0cbbd0325021e5c28086866f1df437e406780ce289219ac3410b850c661b28dc4824759dc091430b94823292081ca4102050c0e1b792f685ff221c88d42f98f12395a173c4332a4d00f617f803c85a70dbc52442bdacba20ca15ac77724590ac617e936885470dac5e5429f88023c7a14dd0f91fa50a5e46d8f08851f200c9cf428d8f0632ba145c37f08e508e61bc8238820b0974082427d8db247fa128c30304a109de3e68d76842b08548124267892651ca132d02f0151092e37380a320b90926b2c822c848754e45694239817213a45c28238845f006c3bb822e84831ab45a2423b8d662d1211cc2032c1e0d3452084ff2cda598433142318d6e2d12028c86309c6297c6c08fff00a21fbc3f88940845f080c084938704824bfc7a5422d8ee2) (ReplayFast.packedGroup 6 0xe1c5eb98c3177e20445ec8bdd02da142c26293bf069e0d24a8181fb036e0174858407980c23b74812804b0076090cade886514c2299c68b868f04ba01e4070c80b070d013e0e093f880972d74025850d00760384030839d110e3b94812885d048656f4027886709da297c6458d81117a417420b81fb266d03860308b010076012c0708129023604dc1218234826f221c12186e71d3a385c5808b5315d62b4c0718b550e26219453089a1137a1a2cbac41298076090c070886714be322c09b811b81c23d1c01d824310ce29840708a5f1916268420a811b01c622f208dcaeb11121b9c5698b0115d6118420e92ba81c32d7476e8ee5204a0e742ee88871a2a426412e81a915061f0c4dd93bf1fc2152cb38869701e2630a027c39d110e40940cb85dd048656f44338a6114be26ec6458d8119fe4d9445e88b923ee3e7c82e8b911252000c47c89cb009e13ac3a389bc8007000c2459064809700ec02580e116ba01841ce85f3204a090cade886714be322c6c086610c923e7c3f198a709ae138c711989681c32d74070804b0be6055c0c7902504a23b941ce85dd02364e941228a851b0a3e7c6fb84d702523a6c4168e22848b0e7444390992049038602590251dca0e74443803b0486219c52f8c8b2131012e5ae806100963b7401d824301c2091213ec20304f903f6739893510bd038612188871c2e2c045a98aeb15a6038c1e3886514c2297c53589a11916243c1cf8c1d08a603f43459395136e1232025c0610076090c0708edd082a012c373824484fb59b42d4427b931a0712122cb01046b3404575404b846a11841208669214a263402540e196ba018407082890076090c4338a5f191604de32480e384fa2c02070c415051204dc01d944d0f8622bc1fc840b1e1a09ec14282d90c6a18b40be80e101c62f2441682452fa10a261448b5d00c2105401d8243194e19843f18a02851304dc01d87c3115e2f641fd8061046e11945ae824310ce297c64582370c92198420b87e3258e110c5ea82890c6218d40be898d0b0e5c4c4fa825b0762141cbd285bf09b10a26963808b0511110e2ae87a0851305f438190a528ee47bc3168179131a161cb8989f504b6141cbf34237876e118c117c5b3022656ca09bc03b16ba06a409b84151e621b6c67d827b00c2090c65386610fc655fa09bc22f03522d7401d8cfb114e3cb41448ba507f2051409d88870c6a26342678601001a124c0308b5d0486219c68c8a5f0fc6322cb898137227a097a117c1a91a2906961bc822e82370e740ab81a5031e046c11b84430252138c24a4443873a40942218a851b0a1bac42e85dd1d36082407c83791fe2583c21f80a30c8a135c80244438dd6221c84c4237a04a00340ab839d10ba06940c7927302523a6c10480f901d208dcc5743f9828a04ec31a898d08c50b664c687a6846b0e744e782408303221c0c086312c7e40943759098830342940c0814507f252f422141819c1e30dc015844282cb221c2f393770dd647dc34885930ade2774366403b82ca018401d83c507ee48ec36c8629030218bcb5482352d42393c0dd84df05b22c0226fd5bd1c990b6645f85e710d629ac4878a670d1e298468b8a5f24362d4c5758b1516ae12949b187cf03de0c7c5aa80910e26389c16c922105e623e211acb01007648ec36c806103025aa41fb816510ce297c6458ca3035208d433c827db1262d7211ac7cf0db20e741db824108c605c4ad987a083034314580803b04fa5a8445f82f524761b64314856b07ee0f1403081650c0e08d428684c510d629845338a5f14d6137c68b868f1b02243c3e78e8f03de191c18f85dd2b7a113c2fd8b5316aa315c3898a9d16ae2ae4a04818125ce24944df89191ea623ea26fc06100760f1413e96a116ae29ac48790dd1572113e1b68604846b00ec13e96a1117e22cc91d86d90c5215ac1e2806102ca05f4435879b14c2299c52f8a6b032e345c526868f1b02243c11a80f916a6137c3e7870d0c461774ade8b550bf6315c3898a9d16ae2c54a0492e7089d137e5ab90dd157108d61b6823484fb2c04312803b2476188413e856b07ee01840b284df10cd189601d923b0c42131436c83f7073a189431a4621a18a1882325ca5f14d6322c487845108a62d7445e88bb1a164c0414a86f68c4300ec91d856b07ee01840b2817d0c96219c58084df94be36046458a61137619ec3108b5d0cc2107426f85a51f3e2b9a33dca5f191619e63248b5c8c971b641ce86250c61188654c8a9123f22aa2227c925089e060448c8f53104629142718a01074d137e210841f083a2e4457389d7263a02941c7433190d6297c6c08d9316422d0c26f86e91f3900ee3108061115e383c8dc87ab0f9e026432582f506620cb474781bb06da4c64143803b16aa389c5a9403b917e202c01d467588ce1ea2338cc850e6119ae7088ef08ccf329c330d377166d19565308a5f1376322c59b86538bce221c32486eb082e50dc3484651ace23d22327c85310b21a52310c6211c9901e658a8b5300f22d52325c8af0f8606a46514649a62e2cda24bc17d092d191e84286348c5f025c305462b85ea048c004403b8f523844233400980760022314d23b07ee3c8c3ee84cb151e18d224bc04b0c62125c9bc4625876e0712311c11d101605ea30fce8f210a0cc2154c2f503a20aa2197c60305ea)) (q (ReplayFast.packedGroup 6 0x2e1203fcb0101362d7401d888d0252090c4328a611a2e297c6458a670d1e2c9c5ab921116aa441c5a98ad31cfe3dbc3898c71191e355c45c81f52f3a108437b84d90a1601fc6aa4129835208d4132809b16ba00ec883886314be322c3308eb7117604a45754235a74210e4207956882370ecc76e409b83522d7404d87c9188a31946cd88a715a61dac0398aeb263e2f6204dcb5d24222d5c01d8b27160206a45a9886314c2299c52f8c951a362934645809b117622e420b80e30dce08d41d88ad305120d5454e833d01722e1408d81d6851338e42568ab918b22c5211ad211191622ec20b82fd2bfe22e437384211cfe2cdc33083251fd60c1409081af0062103c144409b8fc62d5c5a9803b164e2c040d48b5d0912026c4d38863162a299c25689d3103a145426b8763046a1d6a04dc507224e07b41048ab9170a0d84164945b14ce242c10c81c7013512b643184b114c2299c7cd8d17192a346c4e986b91bf649949d0885510ae1c5c38a813315a62a04c278279015b01dc05644898fda1fac3f18b5324222c9c3a28f95166e218c7418a5f120a2e444928d81139a27942568f532de212c425589a709d6449c8e38ab906c21222256c86314ce29345308c951a2e12b458a91271572322477a44ad9bf64dac53a89b70d7201dc9d08ad2800724a45c889bb1a36345c44389871502120c1d380030285106625684a30a6a2462122c5e10d7e600210ec0130439081e1e38db0819742fc24c82af27fa172420c8ba6804f1fa44338a5f1b02315c535890f14ce242c5268a61192a0b241e5848b124a25644ef854f004e0f24122845904e2060c10f820701961d24956454f9232152c2678ef48a974a548854541991a2cf2254c5e1110e219c3758e7914c2297c86889bb19163fac74188bd1cfe12a2285c88705fe47f473f93ce8a0f13e43b144df88ae51942294305860a1ebc5f343cb87961164095812f1c79122e468815108ad04263bb8203021215d2244c59312ca1bcc3f68925116e218c535890f14ce29345308c951a2e4a4c7a9848b124a277c7a982450966122426f873089ff2e940d7802f2df9137e394871703950abe24c82ae89b32e444928bb71ea612cca8344cf8af615f471b41f590ce299c347915314be322c9af8a4d14c2346c64a85df1fd639fc5c88929028642a488f871b17ce23e470e8bff0afa27c20d1c1a303e912a648280031695072e6418ef5058e072a24ac4ab17250d563d787b11d420d5442c8df48253105c17b81288917218c5308d171a360d5c52f8c8b192a177c3f687eb1ede3a0c2c98929124a220c03f8077095109f64ef827c88cb345c64a89bd320e310a205c85d0ae62902113c7131d6a138c11343b187ee241a1cfc1c722310c9625885df27b65bc44928f5317cd0c165f3937d0f620abe88588268513203c4068041022608ec1db87992b8909f67a9824484a3178488242458b924df44144235840603e20fed64f1a5e05cc15741af974a162a0cfc10d186d063ea4a8b8482a31bb40a88e3a825322741d5411b8a02195c32840fb972201dc47c404b876a150201dc061160200ec56982430096046c07d84c9235a06ec094416d90161e8c08e8623230e1daca6f8a0726ea29046f740fb80961f2407d8033023600ec56988bf0486385c5758b1516ae0f1c432918914c2297c5358d1b13423604487831301ee01e40dd937502da2d548ed921b14b62cdc2f3919d1d52315c38d8045260a250a0b6c04b037646b426587c926ea03ec45f811d08ce16a47089024823700ec07d8ad30486012c517811b0992030c3e485ab026e46b49a184e5177e231c1dc82fd2b7d04de3e494951fbe40947988136823703ec01d8ad30486012c58a886514c2299c68d868f02362d543e4816d204a56f410a95c7292a22bc0dd87e3078a35d20b6d5bb15a604dc0b68139060904de3e4813682db1f2445f8f310db2095423e97e91fc2130c233411b90ca299c48587c902363b72093cead2f01046e58a95bb16ae21742f990252b8e046c0dd8ab91afe06bc54e411b8ed607f207dcb010236049c02580fb0076063c57b97570efa218c5308d1b02da38020c7c03b0096090c70b8aeb078e01cc432877d14c2346c189816d8376454208dc04b01f61f4c75d811a82870bb44e8411b8286046c01d824316ba2d5458a886514be36048f48157a8922cda0a1c127009603ec3e9803b048610541ce8137915e0f145ec84cb0c6a01b42fa411b8076090c02580fb0a9e06ec093811b0253575c575412780762b4a08dc04b0186050a07dc04b0352376a07bc88b01f6628a025c04b00c101e620c91908097012c5a94007833e23d400388f9059228ec7a2882309321efa025cb0101ee00ec121807900962b4c45f803310ca29ac4878a670d1e29844d08d1b1c2e486c5758b5516ae2a041e38a4f1c021c4c52d92e72b2e07042f785ed11f225f44b58d2d03ea03ec7a28c7081ef2d4c025803b048601e458080e110ce298468d81ef10162b4c45f80f70bba179c07e8ae72f262f3207bc80b00662b4c45f8e1724362bac5ab83c710ca44445308a671572346c4d08987137a274c1018d3915021c54a6f8777162a03dc2f9827c81ef135c8c3953d0f5203dc19240e18be6048cb3b81271482235427f8ad480f301e476e90250be6217402580e104ba0034add803b0882) (ReplayFast.packedGroup 6 0x3824003412392a6019c001800915a622fc1e283c707b246e407f891d0d72153434a411d80ce0024001803b0f92202c0918521023a284cbb3412380ce002400187c91016049c8d640cb899e5a741ec8fa680cf01845808b5307820024121800315a622fc033807f8066000a033c86714c2346c68b85e116ae0d5c90d886714c232541228d1700ce261c85482ef24aa226a035ca5b261226f2033c85710ce298468d8c9504a22a044c3871500af09e439283168013018400188bf0076002417a80330f92311442f862b08d207bc02b805f259a019c18e813900d61cdc263923b143901ae17a885f1b2a1aac24e825f00ca1e8c463834e804f2c0459b8b5515722d5c5758c5706c20b2401383cb0916032c5f3406787ee019c15c405f9fca077c08a805e80af18ac0f782f510160c7c08e8c0307ee16d47db870a80132d4c1e08003117e178402b886314c23254309806d14ce1a3c5268a5f26d60bd4183806b1e0e048c0ca800916aa389c4508c2480d7000c45f85e1243601ac575936300662d5c5808c950c2212ac30982511b0226ec59b807f16aa1c4c630919d25160bcc47e89d90aa21a3434a86ed024a09f203fc06b000601fc119405780d60bd40018033060e22fc35c8b0127420f042f088630d7e1aec5308a6714be29ac5ab921b15d629343479363121e015c091819500122d5471387e717fa22845d28713037612c452389bd295a0bcc17d815280af000c01988bf07822d5c4318a6b121e01ac57585e12436297c9b18d8114ce1a3c4e98a4d14c2325468b86bb0d7e1ae49d08b01060e2cdc03f8b550e26089c630919d05e605541a88363143619344b189df1ea6015c77e41558e26054ca83872d0f62152cc248027217d054e255925511ee0b1c1e4815304f901fe00181ef00d60bd445f803b1016393418f846911421f445d2825f0f521274032948b1a5e3e3a035c2f5000600ec1fb844100ce0eaa02bc5c90395000e0308b5d111a00ec03f87c300ae01ac00188870486219c52f8c8b14c2346c64a8b01164e2b4c17f85e1048a0554897861109421cec752877b0efa2d5458a8ab923fa398429e84a322e9055602b888714be36046458a61134201ac03f87c300761ae48dc818f117222f43f180e324ba1e8c5ec81550b02139475280c8831f1ae40358ad31602015c443807f00761bac3428b3702aa2bac071975882ab46e48f987c31dba0fec5ec8b851ed240d49df882d0a59000e443824310ce297c6458a611a3632545808b2715a62d4c17f85e1130e0914001912f0c26184492a8ba909562a0470088fd1c2e254c0aa828880072b4c58088870486219c52f8c8b14c22684001841d2eb21a148b24003964e090c4338a61192a094456982450bc2297c6458b0105fe221c535890f14ce1a3c68d8d1710362bac0aa9365117a063c5aa91fd06fa2edc00181c92676183c729418f94be322c45c936514ce274c40d874510ea3facba98b3721722c520aacb270486219c5308c9504a22b4c12285e1110e261c52f8c8b16020bfc535890f14ce1a3c68d8d170dde1bac59b815516aa39840e78b91090624620aac7f9031e3b72035c06116ba2c04035836100fe2ae46b88057007601fc0358361164e17841b1835115722d4c54e93ab05a62d54389886314c2297c2998d810942269c3c4801b04d2174c59b939d0a8501ae01d807f0f86015c4338b2714be322c17a8155188a06c418e80e30ef6406c3249767288a01aa0d8c0570bc2219c03f87c307ee357435c8df300da1954a368edc82ab00ec02b886714c2325403f87c3164e178452f8c8b05fe29ac48789a1110e2d4c128815515d6038c10d8eb726c6192468581b10c22269c25590b916aa1c4c73088e3215106c635c86bf0d0a22bc1e2845107423d040f4415580ae178417a807f0f860fdc6ae86b91be601b419692e106da4c642db405780fe00ec02b835502aa5f44100820706aa1f0c3be8f1d2a1a454439d83b51ed24d840ee84bd066e101c21c8455115e0c940d881030e15081e1d9885e84030d543e18a410b5e0f443ff87a726c24a1c8a8882d18c9057e343820126d9056e3fc954e82ab1f0c622831d0ef6406c1db97672dfa1aac182405780c22c045ae807f06aa038c1e08b53007601fc1aa8aeb07622d5490887c310c636ac5308a5f1a3626846458eb700ae090c1038ad280af218c52f8c8b1d6e1f8c2d78a41046a10a421c840f114600c402b835106c20cac0ed8ab880af103c21c8031114648444318a5f19163984535890f14d2252c533868f14c2268464a8d171b561c4c12b8057215256a47ca92c103ea056c0aa815f153a0e9422b80cd048e0aecaa9860c80af0bcc178805688535bf401684fe80af216435c8057013e0dbc54e43c180762c9a1d8c7c30ff24eac3d084ed076e393421496fc86ab1f0c1178355081e0edc11b93bf07690d5645682fd17b230dc1de83c1076a10fc12a80410062101c21c8560864b04a42308305887200c2144c5e1192a0a220fac3b303ea0acc10542899376184c07991f084cb129c1da41f5a97e02e40f691e70cc506a6af396cb078501fe03f80608253103c2b3409b970a082471185070eba195c69780f880ff2c040d4807f00763114121886514be322c3e48c6501362d744468b2716ae48445aa910715a63adc0fa8aeb166e2f6460a8edd277e))) (q (q (ReplayFast.packedGroup 6 0x17f42eb40d79a6e484403980630022000c3e480fd01ae2bac10780dd003644e45aa9107162a218c73c88bb14ce105c212868f0e462cdc37b88012d2903f63e4800303020f0c207810680b7004403984150006016c8dc8ca909960edc881407396ae01cc06bc4ed00c62b4c0898aea80e7000c00887c901ba018c00d8ad3022601ca00dc003051a1e0c00d8f1d0e760b5c25e979480e72d5444388211cf213a405c8b850dce4a1433180fd05aa62aa031c0110006018ca1881d900e60ed47264073800601cc03197291e0627f4008943103c207641b582f5000610043e491b92af210242c1846e80c701cc00880d7020a5f4408287c900060dcc06e81530f0645440ee83c300c5054e3e48003045a007c0a991b9078610e420797e903ba5d9c266811502cb1e84bc298530b7a52e41184153800632a4201846d0b8a0edc8a693610479035e00887c900e6054c09184ed01ad054e00180110f920374039886314be322c09b86b9025205468838660826f2a74569928d164d04a6094800306e61f2483c91b91952100c22f903f0bc63cba094c00307e210ac41240dd973226ac06e880d0aad049e061817d1d22155405bd65d0a8901ce00880030f92016c66f80b7140e01cc2e28415219102de3e48003235a4dd42658a411952217c10a91b880e7004466f805b02462b4c05b80730cce2bac3f18136820f10cc203847c81af2a745698b2715d601f42f093e103a502de2f98011000631543e4921115a601cc4328aeb14be0fc40d18137115e322c0a887e31e6222e445d813904aa1b9c20b8ec90ea662541df406381ae46e202dc7c900064d0c235805a80232d5c03180b700222d4a05bc00328625ca417a8401148e3dd45d28e0f016e4c6408381d50f4e160ca214107a632526c0f2802f0f4e11bc1e840d585660ee4a5f409b8136033eb2e8ed0816f000c2008a471c1e2e94a1897291b6a0b4c0e88863081e160ca4d8a5f0886322cabc87e325f61982008c00300c650c42008011111202dc0678003153a2d548838ab906ca323c638841703da259a067c36b05ea026cb2e8167307258ba04dd3191fc219ac143403d970a026c01e8ec8816f0044444806300065ca4a1881d1016e10046da81bb16aa033c59b8e271cf21eac37386eb115e0ed419284151e05033e0e8852e8023000c031943105ea004498c8aeb000610ac9514011800650c40e88aeb000610ac00881b0816f593c69789ab086a088a031c06316a502b605c80ad016e4a1450840ad89d219b45c28b8280c7018c0018ad302262bac27680d524220dd44318a6114ce297c3478c8b015a2d5488387131a7a22ec24681ed082e5a547ca40ad90c6299c4e98a61192a345c59380c5047204247ca8b15134e123453a936b2de202b406740d595a6044c57584ed2422000c1ba80d5166e218c5308a6714be1a3c6458d81020e2d543898d431cf218ec24641078006049c20a839d0bb616a442f8e7319520f4420582412642041c818870a824f19847cf87e309ae5e4a089d21100060bf497d8105166e218c37585e714be39e46458d8119fe01fc5aa406380c62d4a082c00307e210ac4fe82fd1ef257fc951825b020a044a031c06310c6298409381528227044c08683b500822e9401887a10b7a04a20a9c123153a2b4c5938ab900fa071c25d83ad10ae07246fa412780c6000c1b9820f10c6297c6458a670d1e29849088a9d15a62c9c1ae8f6f02a604245aa91070e26323c6388e791aae0a740b093ce80c72d4c0f48f47153a2bac5698e1709da0d74805886514c2346c702812700c62d52093c86514be322c89c8a670d1e298468b979d0e26323c69e8d57214e10949e787af2905018e001837315d62a74303888d135604240be8127166e0d744328a611a36381452f8d81191626ec333919d02ca18fc031859283d3000c21583f11ef2515a0e5c3b30416063a0e4cea124f506c600182f7174257fc7818984834710540c0419f8c7e35e20cac3d10461063e2eb8461022601020c0c00307e20604707819f0769060600183f1115e383c2b083d1080e1e745ea842f2545054e4318a61192a345c5a98b57153a2c544d38ad3178a1864750926482a319942f981810db60d7cbf14127882a0e74316827b0c61048e8ca8ab8823b0a7415640cf8c2a45ec03b927080ff221c22686eb23ee4c5c9b284171af2506c039406b967a1bac59685412b16434471d82a10b4a057443a4067840659aca0d82e7200a59747ae85d6807717847da400980260c640678185014a19ba003c58108cd000e030807f16020474004800315a6090c03388bf00762c9c90d8b5516ae219c2f08a6114ce29ac64a8d1b134226ec526890f048a1f2409381512152296c0358007029a03dc5df8aeb18061e842d5904d22e1001e4ae871b11ee23e400188bf0bc20024569824300ce1c7c4468f4502464a6400383128247002456983d9024624645c882c109310546033811d16aa00ec004800315a6090c4338a6114ce1a3c59388bf192a1f24535890f14be360490d88b305d2215c70b885f0b56054c973818f166e0554468815108a5063e5c28961070e01043f18e032659055617682eb10ae315c41a892907a61d3c4b690dd0345054e00188bf0bc2019c0048ad3078a0c343de4127800622fc2f0806700122b4c70e80770376522430a40078306) (ReplayFast.packedGroup 6 0x24744e18921131225bc5ce8a5f1916299c4858d1b035d011e001802515a61d1402b860716e62b0cbfb834110ca19c442a88570e2e1c545308a5f0976345c68d89bb291e0f1409880f3008e2c2c0c38a811232247417e88f7138601bc7a68aa7031a2d04ade833d1cd614047db8470808f000c561844d0092011a079c011000615e42b684af0d1a2c7c37590b916810126001886514ce242c561805704c20f3ca5181eb15ea07b42a39456808f04c449089a920160fa2012cad300ae181c0d8802500221edc3dc874510ca298452f8a6b1212333468d89bb0002322c4878fa512422edc48c898912b6253c02383dd04da0bfc20b841f172216543778d190b42012455682cd05fa060c0629205036e03fc2a286970bce2ad2024c011038e391c18980f310b21a5a023c0110f721edc4328a61199a3e9448e89c3124226244b78a5f1916299c4858d1b1a2e06bc5574025800606c456980570c0e2dcc56197f7161621940c38a6114ce29ac1ca8d171a3626ec485890f004a04940244025802200942bd857d0ae21cb49e988550e2e1c54958869512a6011c47e412580062c2c56187ab04c24ff499981eb082e07b42a387f90ec64f440f140498022219452f8c8b05fe29ac4878a611376346c68b81a321e60f6c9c58e4706261cb4024812502562164176864f08a61a44242841f0dde2e4a0d1c1a9034506c6008844d15a61d1402b860710ca29845338a5f1a2e333468d890b191604147d287b90f6e248448e896f1312270c55c81af838e0a4c167821903ee00142478717208214a20d4c133026a0c6a0d1ca0d0d99066600883930f5a21945308ccd112a04d452f8c8b1b264714360819907ce246473f82ff124906664328a67121629345308d1704de0b143988829043e144c493405b856a016a0c6c0111b02322c2f3931726ee47dc96282a110e9015e02b806080ef004493a4057964e2d4c03b8057020a060445f86bd1b5a0044666830f11250606001941080af2c9c5a98ad3020a015c121816b8ab64d4c0b2c29915d505760468a6082a712ec2a880470de21a5a0a3cedd076a3de412e866b2ce100de0088037226e0aba094c01104e903f69a98af080ef01dc03040a984fe59a203bcb2716a602a412180fd15a6156c082805b06ba01dc4318a610002044e54e8107a5f62baa02dc05b003e080c124843525f103f65a98033020a2d7407e824315a6156c15a835d153a2d5417c87131f2a035c59b40fd964e02a65a9805795a6219c5308c95199a346c082933f01fa015c00880a881fb219c530885710b203f202bc8550e2e015a082c00316b5015e38a8a9b00ad040600887f12e1103f60088d17192a33347b789bd14524fc4177925530de185200ac01110c6299c3478a5f191651f46ab8a61199a28a44e984e301ae17a42f58d3f10b203bc74c89250a36439c06c891306ba0052077c0110dea36ac0ae8f3e81bb48f41d3404f8bd217ac02740d980220f948c58cd2809f00a448c89c511ee12d402740d78022218c533868f14be322ca3e8d5714c233345148d811a3642a44c391f705de48f474c8641074e250c0e3835b265502fe0868fb3045d028600885df21520bbc176886314c220d44a192ac80ef035c03b87130022218c8a58a6114ce345c64a89d30142261c2ef851d162101de0088b3b1632177c258886322964dac53a8a610d8a01dc6668643017d035e00197bd163e3af45b68713017e298406c40bf80221192054c86914c23dbc050c01110c629846668a291a2e452c904891921fa42a4177925529524fe2031c06310c501ce008886714be360464591f70c3901a62b285af0a06290471183b510bd018e9448a60801346bc251800880b70b843b88de2802302a4001c01100b60bd4001836b00c6000c47381a927fe4ad4204859108dd018e001840111ce5c0482182de80b7000c008803314725f44001801100b61f4c3be939711ce0b840348d4d1fa1016e02d801100e6000c47387c300c608b2039c00306e60fc42158db880c7221c03980112756000c4bd80a1017e14340318b26817f221c03980110f864eac001897b01420dcc17088e7302a3f649cb965d08ee32a42e98063161d02860018cd5002101ce00181990021016e02d8b5c80d3000c47387d3311a16248f9406396a617845698b55162a385c5758713106e4e8c4988311173501761b982390201004603080030022017414f9487117e018c0a3846e80c7000c008805d06d6000c6269487052e0dda02ec01100ba01a4031800311b6366c269813880d30044001805d13321ae43ef88db117e4e6405089af086e016c193816b017e0dd409b405d80c601cc00180111d3e236c21b88cf0b7a1f8c569855b11663c1caee94f31eb60d4c4348a670d1e2d4c5aa81a7003a01746a084d7262a01a2039c011125e000a031c01100b7000c46d8373086e3a7c46785bd1e0e53cc5df907905ba05ac14d834908f24a1c3d38583195100460088b5c80370e040c6809301dd0046001801100c6006c20089372e5250c451381d903c2526c260838d10c6297c64587dd2372110c1e187e30cc1006e031801100e6016c06b87c901fa628400d80030f9203f406e822d020a0f0c21c88a32fd20b6c51b97671bb20ed40b2410580061f2411680dd01fa46e40948ca90806101422f83b7035e55e4bc29853284e)) (q (ReplayFast.packedGroup 6 0x6fe00881be8743004467e439f800659321c8c011241d0e3e0089362871b004473e437d80065f021bcc01123910dde008920a86bf00448a5435b80221c021abc0111aad0d5600891f68693004456843418006562219ec0111cc10c9e0019108864b0044668431f80223a0a18ec0111cfd0c6e0088fea862f000c491431380062452188c01114b50c3e00894da861b004485443058022334a178c0111cf10bbe00197bc85bf004440b42dd802230120fcc00303f10b6e00183ae85af004472542d580065d72169c0031b850b3e0018f18859b000cad341f3800607ca165c01128950b1e00893f08583000c44742bd8022346215dc0112e4d0a9600198608543000cbfc429f80065cba14dc0032da90a6600892b0852f0044acb4293802256a2146c01128790a26008942084ff0044755427d802244da13cc011272909d60088e6e84af0044993425580222e72128c0110e41093600891608493000c8004247802224ca11ec011137908d60018fec84670044647422f802222e2116c0111175089e00886908447004445e41a1800606820cdc0030335087e0018b0a8323000c0c8421980062cc210ac00316e5081e0018b6c8403000c5bd41f780062c7a0f5c003168107a600186e483c7004434941c7800610420dac011112506c600888948357000c56141a980062bd206bc7b91055008e0088ccd07223ff42be80011376346c52f8a6b1212322c6c0890f24fe4c9c7418e61172224944eb89dd13ce25643dd802328ce09c4364818320720e3a00acb53004a2d540018b5b002a2b4c02b860701ae2d5a00ac03300060094a08802516aa00545ae8ad300062d6c40d81ab002221945308d1b07ca2c04669819f038e06a20d5c86514c233343898d17030e297c6458a670d1e24240948b01084249fa00ac105036a2b4c00a8b5c828702fc05397e4802b005402b40a7888a1f1411b401580222194533868f14be322ca3e8a6125d600043898d17199a061c68d860715d600542f9814301b226f40948921123205344bf95b3049a044c21581ab15720dcc053903f036201020d5c1c7035631f481c848711ed050e008886514c2000457587131a2e33340c38a5f1916299c347890b02860f947d28cd3017e1ae445681ca82870004575842b05d251f4975844d103604a448e8921029a050c4c495b309020b3c963974b1b5e0d3c1cf8ab8802b1c4c00a8b3683ab02fcb3441d38dce08c20e7c0bf077a2df421781c9841607062038230836b00945aa41b1849e128492f8b88835f32ac0d1c01114e5035e008871310ca29846668a291a2e1eb41c990f71a0e225498681c1026a06d40de4015802a036442c80d6802b0044287886514c24bac6668a290029067e008886514be322c533868f0202298497587131a2e33340c38a6b121e067c98084212896294c26f419f80221c4c6ab8101025200e41f089890bca334a0c3c0110f722254137872a82b300444328a5f1916299c3478a61009e0f5ca76404f80223334a8587131aae4bac74c90a7265d00563898015009e035a0a9c01110ca297c64581cf12320f84a764049833e4c5a021c01110b20bcc8fb923d120a2e447cf89db11f2154c248402596a600440128ad3117e015c024886514c2345c6668d1b020a5aec3d681311cde3e9444a8919078a2c0492c89c708623de481293531572071c93d909524e2128481c804320520af454e412b840653041bc82b8824b000c26b880b14be360453089a115a622fc5a091870f523e7412386e71efa105c2fc801105d632d2024c02500662d5a012cb5d16a62b4c012810502562d4c0088ad3004a04144328a61199a39bc68b804900ae181c3d68393024a06f444a4049804a2b4c02b8607020a01245a9812b80225aec3d6886514c22c04666935324b1012600888651b2604c45308ccd1f4a39bc5a987ad009224640958ab8826300443d986c11cf904ae00889d510ca298468b8a5f1916299c48589bb038e49ec14984a510aa215c938815312490126008886514c233347378fa514ce293468b8d932d761eb41c986c112422edc48e898913c2270c2e48f4d23c620a40e382ca804b2d740128b56808f1594ab24025a756000c0088047004a2d945b0972d1f76000c0cd80fe804b000c0088047004a2b4c02b860700922dcc55f8b0710ca071c1ee934114c2334c3dc87b71a3606a48c640498006011c02b802515a6181c0cd8105009203fe3d587f90f461e8407e876f2a622fbc0ac40fd8f46371c42282a505c5012600888651cfa298468b8ccd1ffa28a444a8aaf256606f2023c04915a6011c02d80fc808f000c023804881fb219c530800101f901265a98b5709da009456980570c0e041402480fe824b00449598ab881ff00444338a61199a225477b8a291a2e03fc84a8ab881ff15e40de40498f561fe42cb8aea804b009402493ab16c101260128c0f10ce01240128ad314c2297c4848ccd0002322c6c080ff275600445148fa515e22c1c7fe826d05fe1eac3db8417083e4d1c5db8b9104060bf42ca86ef069e010445c80c10b4a134207fc04915a62984000802500b603f207acb3d01e700446c08c8b0bce1bac9bb8cff23ee4d9443a406f81ea0102024c02500064eac5b9404780b62dca012cb5316ba2b4c02b8025008e1d143038ab9002239f4361886514c2345c3608ccd1452) (q (ReplayFast.packedGroup 6 0x22c57583a31571022e21b837525f60bf4a6081ef1e4a08345df92c680af002c831800f16ba002c27680c5089a2b4c8838b5516ae044c55c82bd10ca08cc59b86f514c2299c52f86f31af23334526890b0d1e322c84381f1183609d48a987510a224b2406c803680170e2c007808b116622fc56984370bc6002c04682fd29f2585c7929795177e010446a85630dce1e843d580a900ae2c9c7ad87cb2fca03c481086bd036a29c44dc822681534094124408d82ca0412005c437117e0e2c05680b925f65a5410992b92d064134b4696230926062c0bc8057289e3e1c0058d9501ca00b4115853881172b4c082800f16ba083c226808b02ca0e5497d9107166e2d545ab886305e229845338a5f00de1bd43798ccd149a322c286808304ea0aec5938d7906be00da045c00f0301021e883806f94be322c15d8a670d1e08bc5aa816116ae2c5459b872309c61b82011cb27001e219c5308ccd058e297c6458a67149a441c59b8b571f2a09d401b8072801f003c011806f04861fe40a4406f80c2003c011805b20c5003e019806115a6008c1ae8a9d00460d44121855b016601bc043800f0372022c3e0877d05c210ac4c895b3016a062c97c80ed044a1cf2045c0b300de008c121855b001e0552037c023010e090c0598b5d020a156c0078b550ab61df4226881b02ca0e54593806f011a27dc54191fd0cc2192459b87f111a235e2037c15d17e9003e114800f0efa0b843e08bf509361cf403784cb2f2a022c0ee9025066e4a1412f81032b660aac05440b38046156c1ae80870486015c0a180b31539050e5ae810510c6297c530881b00020e245778b3b163206340a1438990c6297c6c083e515d50d4e0ab8b1480a303bc02840b38f1202ca19dc3d70d864e02043c06115a6008c0438b3485f307ec32f40a98f8242ba04ac4f109ea597495c408795a6008c12192fb01720cec04a80c50152206c2ad8087020a05de0318b26810f13a45c282e10efa02e4105866302ee59742dd84fb0b5a290442387d708aa021a0bbc2f909d22e1405c820b0cc6513c170877d257213ec120804117d605dc29c40a995a6008c02b80950246090c1a8829b05fa070c21583c3257256cc2b1903307de02a214dc3a71b590256011824306a202e487692fb0bb239ac2dc965d21b2290404a833b04160d4c02083ab05c20a6c76b433b84864a14026855b158d074e6558ccd25be074a176c4f11f81008e01980228527298412cc00115d508d635e8e5483a70fa456641c3887e4d2a0c7c08f1665023664a808d25b9058e59982591619057e1ce8edc82bb131c25e95cb2fca0f2408698c708b505563be87c12a122fd2037c77d1e39008e030806f15a60414580815d00462c9c047c6bd05b9008e0118155011e057a0aec10515a601bc58083dd16ba0574593886705ba06bc5308a5f14d624243638d1b0002322c487826d15d601dc20f818f166e3e5418d861d124a0e444ac8a0903050576011839d275613b4050cedd15d501be011815500de057c0828ad31036028459386bd0bc2219c0ae8df281430414569815510ce298400083cb15d501be0aa802300de02840af406f804605540af815501860b84037415f8d0e281c88b40a18ff21f042cb815f222d01be3b287f9079d008e0308b5d00de058c276802302aa1c7c40d8b2716aa2b4c0828aeb16022ae41ee945b060a29845338a5f14d61b1436386bd199a346c3478c8b121e515419e807723a2063c0e18389166e2d241ab80a0831f02fc1d988ad039208d2037cb5d02c613b4011815510362c9c569810515d621945308a5f191601bc35e85e11bea4a220b1c06116ba008c0e9819b02c62d54569810516020f744338a5f14d62424645890f24fe0cf403b8417020a2c9c5698b0105ba1af44338a5f1b02298468d8ccd0d8e1b1435c83dd035e055438f881b017e0cec8e898c3115a08d41c48271076a063c59b8f9505263874373863d05da48f211ac2fd115a072c0208235087e0ef21f4c21900022b920e9c02302aa206c0b18b2707d2219c5308a5f19162b4c0828b3703a601be3e0806e83a7325435e8dff251101be215806f017e1f8cbf298c3045e0edc1da81d287d3058c1f4815480df02fcc6187a30f4216142d7825b080e0fbc03743e98f8210ac1e180a9257225849e595ca87b70dcc21583c32fca4f2c81f40a988564bec0544221817e08c41e8840717aa08820b1cad3020a25a4575402380c22d740b1860702aa1c7c40d83db10ce29845aa8ad3020a2cdc0118b0082c72d7404784ed07b6219c5758a5f1b02058c5aa83e5962a055c0a1416382aa13240b143db811e13b41e9d1e915d5023e5ae886714be322c047819b02aa0f2c8d587e314b90f2e17e83ca879f1f044c843cb8efa1f0442f8f1d2049023e0478154801f0bf421583730efa15a478e849b204a5e5404597a50e76003c2658336811f0b843be87c117ea3c7424d84cb1a9e409419b808f020656cc4c843c988562f4a153c6f1043507e6a78936718260a9c0fc4249849240a20a1c39d02850eee21582fd25f659a41dd8f6b16f211ea1e1c2fd1b5e0b9c1cd4155802a0182008c01102a90f060088418877f004429a41938022192a001c00303250ec60018526875f00447d243ad8022136a1d5c00308e50e9e00184b8874b00446d540df8006037a05ec0030179) (ReplayFast.packedGroup 6 0x315c1228011078a0f1c1ec81a908820bf406f8f790fc62efc088814d054a03b45f34011801e015c10a812300062b4c1038db714c2325445f8045043203bc12281eb14be360462b800904860054535890f14ce1a3c5268d1b0e3e22cc06381a90882037c3f18bbf029a2f9c065885725ce0042063c00315a636dc535890f14c2268468d88bf0bc2002412182eb052e03dc03c8311062a1c6c07d408f811e2cb202bc00315a6048c1ee80450012090c45f800b06090116091800900062b4c1218015117e003c02b80ef025a081c10a81a903d636dc1e382eb0bce46245308a6714be29ac11e8d1b1342274c6c0890f2042487c07b807903761d0425084c903ee0df4690851918ae01140638942825b000c56981230012090c00a80571b6e05a4530412380122c0202bc2fd0012110445f8e8f1dba40941c38f793186204416d813b08ce015a077c003001e00240c88f0680470e44138892516925012001c06116ba03bc0828ad30006008c046400380062b4a03fc2c900fe489c1574003801e03bc5ae80090486219c52f8c8b057604140018015166e2d540718b5716023dec17882dd073a1b9c35c844681df000c0778b5d020a2d5456980090486219c52f8c8b14ce1a3c5308ccd12120234a2a82750f662c045938a9d257a3e3442b835681df0024121800f16ba03bc1038215046647a415040ef95a6020e004824312d20f4a001cb5d0106000c08280ef011a2b4c011c0230012090c4338a5f14c233344848b3728aa09d49ed87b316023e3459340ef95a6181c0048243001e219c535890f14be36045338a4d14c233345ae8b37024602340778b1504ea2d54580910702ae0b2485f82dd056e5b8a091c0090486003c4338a6b121e297c6458a67149a14345aa8b571602441c55c825723aa0b2416e82b7055d000e041800904862d74001810515a62ae40048243001e21945308a67121233345269455011a09d43d98b01220e2c9c85f82bd0b323e32001c0150012003c87686e7024604b41938002824743b473585b90a46358c0068122825b00540078009029e1ae415e830522560f748ac40838012090c00a8b5d041e04b4077850d01060414011cad30012090c01140ef96ba023459b8b1516aa0024121886714be322c0778b01063a1c8a096c0090486003c5ae886514c2297c645812d05fa564c20b82ba825b0024007812d059a081a096c25915a5048e007813921c5047621b941a82070fb47d7400980120182059c425054d012e373804a80ff219c534894b14ce242c5308ccd0206004c03f812d073204bc099831880ff297c64583a1002602cc03f8bb714be322c533890b0b262e447fd827d023901fe4338a6912961bd403f410786ee01ca081c7b5058a06c4137904081671ecc2e3838d0af231ea045c59f006901fe8c983a480130024082407da36e04dc3f186e7057900960da800b8d7a2c9a004c02500122b4c005807d0ab64d4c14d407d917e219c530800115d62a7417e808b10162c9c1c38de8804b002c0048ad3001e10dcb2580250ab6080c29896852c4e24f40f9402580160024b258ad3117e219c5308a5f000236045758b372c2e092c4e3400995a600240b5800a80132b4c081800f10ce29a44a5812314c2000452f8d811916346c6668c9500162d74226810716ae2bac54e8ab9166e0bf41d08025162a01fc0af8b271f2a621c163807d06aa002203fcd811916002c2f3807e804b002c0078103004a219c5308001020e048c00e80c30166030c3b48293034e05748ae41238206219c530800114be36040058b5d06ea2bac59b8cf31196028c104931d076a3b72083d35315d5040e08184ed020e156c4c08122820f219c083810314c233342768aeb028647a40594143820613b4575800f0342002c1dd83c5060a06c435c87ab268e072a09bc4f90ed238842e081d6820f040c276810682271da427341039356002a078cd9302622ee2076c57b2d3903463da882304d606c205acb91057e0aba045c5e1046900de37a84250435002e082800b001e00dc45f8ad3086e022c0918b5516ae2ae454e886502620e8c5308a6714be2bac6668d1b0d1e360417e83af04ea2edc48c80b32996217c59b90250c7e065c7bc8f45078a454c90288f681672c9c35e813681172b4c0058b35041e00dc56988bf001611340468b55153a21940988a6114be29a466680011b02252c13a83af15d62edc6d7895b0146022c59b85e70c7e34840c280d081170dcca7c843707864134b1d403795a6003c5ae800b089a022c09184ed011a02cc4338a6114ce297c6668a4d12161a3c64582750576441c5aa8ab9153a2cdc15e86f322a61bd49648d7901b200da059c08b011a13b40058123001e06845ae844d220e4bd45aa8ab9153a0af443282330dce05845308a6714be3334526890b191609d41dd83c52b960c1435c80a91b260ebc6bc803784fa0a74156803681530ecc2b3408b80162cd4107800f16ba1134046808b12d2219c5308a6714be3334526868f191609d415d910716aa2cdc15e806f0de61bd42868d79053a00dc3a6885701b1022e0078b5d011a00541b981a100162d54432823314c2105c00092b90bc62bac5c282fd01160f6c0e18fc3023102360078b56811710ac1e183b325720f8c22484fb05da42b4129400b8016041202bc47d0061002e005805715a6))))) (q (q (q (ReplayFast.packedGroup 6 0x14aa070c00106d60bd41ce90430fae344426584451d76079a06cc01510ca297c645800901b20684070841701df000417a836b01a63444017896721b632fc0608d651ad6077c70c40e1a20e3fea06cc08f0012219400a8a61199a325406c40a1a5be0f1405040d980020dac01287ab09ba0364be6907501c20ffc1b480ed85ca2c9a070c00127822c9c912836881b300041b582f5113a477c06a87fd06b20caa069c00106d60bd401583ff2aea5e6470540cd80023444065c02f24920edcabc40c7aece2cbc26640a5907a059a050c2e506d1027e7268000811f00041d98e4c811b587cc058c3a811300041c086691e01005e3f280d0802b04145ae8017002a2d7cbff823310ce5ffc5768b0314c229ac0468ccd121e5e7ca0993fd23a5005600b801515de2c14c4b83cd10ce34340d78a5f14d6023406b8c8b121e09e42284015802e219452f8c8b0e26299c3478a611a2e33340c3801515d62cdc01b80890251023620e82ca81132c0407182ca80870e3c389868f1a060bcc1aa8f55170e12540214017820a2d4c5aa801716b900663d68d07011206c200bcaeb002a005c4328a61192a333468b8713030e299c3478a5f191651f400c40778d8e0f5c1cc4019966e2c9c7ca8106802f21945308d1702b24bac52f8c8b0e2633340c38a670d1e005c3d58a691296274c0008159073a1c4c1ab947d25d6143c1b58b37006e3a64494890507ae245c4f283050b961ae4099812f0106006458a81e709c63e5a00cc0010a1a500c54e80cd01a6028c0528019069a083c03b4083882e597411186e70bad01de0f692cd1e52065c91e405780064b7c34c92dc8097178435e92dd071e01c404f401790ca298468b8713199a061c52f838d0362541c1eb81bd0956246430483be802b0414432801516aa2d4c5ae863915d6056458080e3079a064a00acb5316ba005c4328a6114be00245758b55199a542c68b92eb0e2600540ac87e3220e2c9c02587ab1f66541c304812109560efc48c404b80020dac17a85af20ea1e843d18407036659741084017841e005c4338a61199a3abc5a987ad16aa2d740cf8b00802f2d740c08b5300122bac5aa800110ca0b84533868f05ea0b9c00a81590fc60ecc0fa820b164e005c32d86630296030402085d10047101c2df401780021c4c1b684d7012a1d3c00f8b1503da63c200ac00110ca297c64582f518e208b40f684170421004e00080d51c9d004600082f51ce63a3cc059750801f2c0400082f527de0b9c222820b01510026862800080070c1c000c06115a6000402b82190012090c007807703d6219c535890f14be36045308c9505de085410f80150006004c10088bf048a005c0d582c90916008c00881a88047219c535890f14be36045338a4d14c2346c1e382eb00f2380422c9299030625644ad892522c619da00bc00310162e62009c00100ae08640048243001e01dc0f5886714be36046458a67121629345308c9505de085410f801500061d1418f83a1063a008c494891f172225b44af808303560b248698017039a004c0258bb7099e171c77a404b90ce297c645831f14d6243c1ec818308b1005e001800904860054000805700ee0bbc0f58219001e219c52f8d811916008c0418215043e0c7418f83a11252270c48b82fd072a298464a871f03ee12a400b8769018a0b3c67681b70d7215e425384b70902012c8eb408385fa2e64101940b1e66135ca6940778002000c03b964b040101de00080570432003c10a8009043e090c00a80030e8a21945308a6714be32544858c8b063a008c04781ab059201dc6c982ff0bc224945c88929122625b4869824501060f645db853d0d7637d400b40838012090c007886514c2325403b800100ae086452f8c8b043e0bfc10a831d1b26249400180150046023c0d582c914ce242c3a2892912da434c122895914d6243c86e8459082e01f481e81f680ef00240008243002a219452f8c8b0236008a02bc0010012090c00a800f0006030c4328a5f1916015c0f580770402087c40581250ec602f419f8dee80ef008c0af9377262e1f8c20b92c728ad015e001805701c2080202bd1e90047002410f800303520b547248eb68003048c0018023000201dc02b818f00231104405801080af008c091800107ba002412181d28003008c001812307ba0024121800105fa06bc3d58edd1d1e409412e93bf1c2216dc16d8466800301dc004824300ae32ac0048243002a000c061812307ba00040d18af70f5605b202bc02302460f7400482430106015c00183050d7a592c5994057811a015c011408f9732502c7999200811b020c0118123001e023a03bc023011a015e09183dd0012090c432830514c2297c53586c3199a322c487827500ee011618e80f08047011402b88bf16ba22fc004824310ca29846668123004609d41ee830504aa15f452f8909164e3e3418d8b368047003c004812307ba090c182886514c2333412a857d1a3629ac4878a5f191624245ba8b2d167a0c6c13680770d8e3e3420f8022808b0e74022405787660024121886514c2000405040458012090c0af860702460f740078865060a298400081a315e21ecc3da885f231a0ba406c40118012003c06f400380c2000c56988bf001e002412180150e3e048c0228057040e085410c8db714c2299c52f8c95149a360481080ef03d6) (ReplayFast.packedGroup 6 0x298466681130f5606d435c81b1078a00541bf940100b205d400082f52c9e10d403340c3802a030c06c886514c2333445f819b01fe3aba09fc001113a52fc1048d2b29365eaa061c079002a023c06180d910d2298452f8ccd1916044c00087c518723ecc3d58021117e0bd41b581b916ba06d400d86b90bee0ed41968083027e098a089c07d002903669d58014818700043fc80bb01863ecc04c843d2b06125a061c00102da1e8c2d793192c3e30ec04c859d301502ee00087f9280216c203ec00106d60bd405d8565019d01e600a80d900f2000445f8769101609dc7de95490eb6453427b84f30ce901e600a80d9018601e40c1807d0076219c5308a5f199a322c0ac81b50f5640dc250815c80fb005406c876909f21d7c06180790226081403e8b5c8307005406c80010ed2027c1da820903b255247e48aa081b3036403c80c681eb03d45ba410980020db4084416b81ce03f445f4079802a01e400188bf01ce03f400094d5041217c203cc0d900f2060c3d58865071a1af40b581668307000400a81830ed20bd4000836b04ca39320c1c00101b201e41cf801503061eac1b582b510ca0e345308a5f0d72333464581b1078a026c0c285f7050e0ed419993c1038a609420382a2830b000415a836b07662d740d0808305064c4c65f409b80020dac17a809b0655060e000839d1c99059e599816715c905e657295112a9905d600083b503a20c820b6c39d005e11142bb40798002005403c836b02d602ec0b687690a2e40da0b6c0d910ce2984666814880d701ac5ba40bb80020dac17a85652cba0a8c4b398390a8a4cf41048041076a02ec0ba819482d7005415a80d9018621940b4c01102c32d7457591c516ad00461ce801080f3000400a838105ea3c94067816100f1059e8e28b2c80f300fc00a80c501b23b2443395c914c2159403c8165071a1af459991c515c90596a8887ad238a2d9a0b0c00107020bd406784f71e4a02bc06189491c9e0ff4a2e900482bf35f4000415d90ce298464a8ccd0c224e04b2d8ae482b32c0435e8b3315ca47e459140d98006005406c80e7023e050e73d8eae81b303640cd801510ce29846668eaf0f561dbc3fc93ab2a42211480182e2825f00043b787f9275647ec7a79521041213ccb2a90253016149428f863281b30054000876f05ea0dac2538f4f051e216c27980bb0545028600082f506e1020600192df0d7a06d413985e115c20a346f98903005224ec4ed8383010101e69448b2c804f00041b685fe802b041409780a10322009c00a88bf16aa2d5c5808aeb153a21940988ecb079a298452f8a6b0d8633346c0890f1d2a01e406c8919124a3c1c62b8b3682672bc47658b06818f39ec09b40a1804e04bc00a88bf014221945308a5f192a33340638b5516ae2bac54e8b15164e3a5435e85e11e1e3afc1e0871b19dd031e063800105ea0dac099904309963442050c001002a22fc0a1886714c2325466680a1164d050e06384c90267000417a836b208649246e7885e818f04bc43280b594c2345c666801980022d545ab801916a5009e0828001025e04cc0a180b5004e04e44328a61199a04b47eb8eaf0f5609dcabc873b0b02031a013c12f016a050c09980150a1a05544328a6114ce297c5358c95149a360448788bf0242009c59341558002132404b867323b218dc8128dcf21f2062205ac143026604bc00a80b5027221945308ccd02aa02c20abc063165902c600088bf004a1eac1c093b905ea02c46a44155825e02d409981390286054600083812772053e812809e816b00041c08143026604bc00a88bf116614346a481210146219c5308a6714be33345268d81029e3d6c5758b5516ae2c9c55c8b3705be3a5435e8077255a38ec16b8c57176e1d1c37680b4829f157c0004143825e005445f886514c233340a18149964a00920a1c001002a04bc099886514c2333409b813ba9aa352400080971bd65d42099c001025e005445f886514c232546668133026e077c73a8eaf0f561d042509415164d04de5758b5716024c945a94133802a00041c282f5086e3c941a185e3008240c4b1d412f80660052083c107003904b6000836f05ea393c7ba809703b20d049e19025024b18d4261979482475ae4000412180020dbc399411b80c62a5a088c7ab004903f643480c994c233340124015820a2d745aa80c9002a219452f8c8b16ae1f948d540d988364fda00acb5d0192066c00a800110ce298452f8ccd19163abc8d587ab0fc635c43d187a101fa5b0c3bd9530819304140648b5c819b0004277874103be04e2064c0c901b2219c52f8c8b02a2000406c80c9034200541b580d31a22492406583b70f425114a739853203e1634b9b823a819303645758015019a219c52f8c8b1b02192433088b70222000426e801d01910446000886714be322c3308649116e29844dd82f506d6410c3eb8d110ad6132c6e7810703ce1ae4182839703c616841bd410780020bd41b590430fae3aea07dc0010996130c39b808c819b00041b5801509ba0364070801d004206e43e080eb2f9a033401583ff2af20da41e8948a81d7000400d80011a221f5c17a83b70f423c94ad940a580020dac9dc801b0fae344439d84c101d500763bd80f7034e0074282800101ee00743bd836b187234444d284bd0a925374052873a81ef00041b5877b05ea)) (q (ReplayFast.packedGroup 6 0x297c6c08c8b14ce345c3898aeb166e2c9c7ca8043061902360078015061600041d9800f04d20acc44e80b90416112c331816f289e08c2040c001001e00546b8830b000200541a8860303fe3dd4727829f0682076c1fc803080ef0274000400f801e0412028c06316562c8c58786eb00a1004656283651551003e007801100ee008c0838b5d10c6297c6c0835316a9008e4318a6114ce297c3478c8b199a2d4c0118aea80ef2d74000800f002213741078b5516a62bac59b871310c6179c375830d14ce297c1d2824d071e0bcc347842508460372008cb5d01020054025800f01020044070801d0372008407540118102003c4318a6114be36046458a670d1e33340088f95164e2d545a98aeb166e0d5403b950b02510206000800f002a0d4426e8b5516a62d745758b3710c629845338a5f199a1a3c645950b006e04a403b8b270102000417a860327de1114046817d03ce09ec3e3408d80020bd49f784450c060b842628635012a0ca411f81fb011a602a04ac0010c060bd49f78445098a18d42e6808d88260712040c001015e0bd43018e4f27de074422281e7097e020c79c40698462090409e9032801f206c00a800f011e218c530804b018a004c027d289164d012e55c83651539003e0008aeb09ba218c5308a6714be33343478c8b001e2d4c011c33b16aa013c5ae400f80020054575802305ea0b9c04082e1089a0d441d9820b001e00bc0a5865b0cba13ec81f974b068a074411f402f80020bd4173820b07660204a5f80b909d2198c27d85bb29365e9422a828b005e453406d80a88047000417a84dd012a02b40118069153a2c9c5a98b5d10c6298452f8c95199a542c025408180020e6c1514069800219949f785d3098a14fa011c001012a0bd417383b30416198c06080410ba21ff4011406780020db41018d2f047259b400f82a92e95005600a8104809b01341058066804f17dc0a74015802a009c07d8112804f023407180b310ce2984666806902ce4b7cc7b8001002a009c07180b310ce2984666806902ce1af40da808d0f5632dc09987b325be09cc4dd91c501e20202034c069022501e61bb80f480d300543d5807910ce297c645808d16ba023c03487e32355044e04681428223066c6ef85d481fb23fc00040e3811a038c0a140f190ca29ac4878a5f191602348e28ae1155a0c74164922705fe03c2071c00101fa009c00a87ab196e21945308ccd011a2ae407188912269038e535890f16ae038c86e8b0081fb000401380150eca057c8fa8031013203f473d800103620f140c485f081fb000400a80270f56443c0ec85f081f7000c07340f58bbe01ca046c003011a00540b580b3004e068407a80d3249103d6059801510ce058403e40c3800218d43188737098630f2046c00100f2009c00a8eff089a21945308a69199a252c04680c30f560e340d886b90d861b0455c8aeb162a0f141ea890312be03f40c490250c6a35b431840c38002023403c8027002a3bfc4328a6912962984666844d018603d41c681b10d721b0c3608ab915d62c541e283d51206257c07e8189204a03ec31a40fd800201b404b8a9d05a20c6207ac00301ea039c00a40f5811a2194059816081870004013873d09360764c258000811b000406180b3004e005443280fd14c233340d883c502220004063858f09861ce404640c3800202cc03c8027002a219407e838d14c233340d883c50d72030c07a811183b24f9a07ac001073a03ec31a80f503cd03f600087ab018603f400681d9288a587c2659717187503f607d80c681eb0004c058dd108263a42063c001117e06841ce82f506d6034c68884450f3618d404b81273015030e00088bf0342034c27740b3802a02cc01340a580020dac17a80c300421d9405280cf1b4a06e2061c0010eca1382059c76502be1a1c8a6815a80cf00041b582f5069632fc3318435227d00f62278000804f009c063803300f2019c01e8865103600543a28112807b009c019806700f2002401e816300ce009c03c886514c23334004803d142e29ac4878a5f1916325440d80150e8a02ccbcf89772a162bec0259288816702cc35e8b011122390420e916508a2169c14a8874807b2b8c572921d15d9009e033801500f203f44328a61199a00f401380f9018603d4088862281eb00f403c80c301fa00544328a61199a32540338745023e05640bc40c381fa01e401380f9007a0054061880b0eba05ecb0440c38002000c07e8079004e03e401e801510ca29846668a5f089a019c3a282f506d6129cba8806d012e03d40988165071a06c436183c5065606ec0f2826107ce4714061402781fa21945308ccd00ce009c0a4415994c2325403591c5023d009e01e80150002500417a93f505ce4fbc406802f0ab21e949b6825f1c9e009a01ec00100f203f400a815901f20bd4000836b094e00f421d8cbf0a8a5d2c4068a9e82b326ac00a411f9666381c4bc8b4281fb03f403c8015023e206c033874510ca044e52f80ff966e2c540c68b5c81fb0054004811f1036019c43280fd14c2297c5758c95199a002c9c08273164e018c0258b5281872c845628c671551019e061886514c23334033813681b307f40004067818601e44328a61199a005404781130f5606c40da83c50d72019c07c800105ea0dac25383b5050e0ccc0e2879902f5019e00080c310ca) (ReplayFast.packedGroup 6 0x3c17d82f50046077c7f29799058205140e3828105f2017c42f400f800200540158019007e0d440078023117e010c03786bd05ea0c9401783c503c207640338be0807f000478b8022805f000400788bf0d7a00541a8832510c60f145308333192a0b92015c0010032008c0ef845d1cea0bd4bcc82c1053e1d04266811510bd008e00c805d10c6298466681370209006600a801900960414001802f0046006400788bf007e00ac00e886301ce298409c8ccd016100ae011802b098e00040078023005622fc017800b002a0d4400e83250f560f143a0944500cf2a945d7403f800200640078023024222fc017800b29aa0bd400a835101ee0294aa390cb07720202017c00100460064007801506a2025ca738001204a02240aa80971a92535401581512f2a132c0618583093e1d5c106803f0a11008e082802f00460176019800e805f0064007813b0001008e00788bf164a0076064886280330004007801506a20bd46a480190046243400e40238002003c00c8cf7002a0d4421b82f5023a410c9f7801d1fca24040348627065e05f200ec105001e006400082f5023a33dc00e401f878a00da00ec0b510c50066001800f002a083c22688bf018a0d9c4cb801d0032218c5308ccd15d604140ab800b004a3a541cc87b307ae2eda00cc00105ea047473a886314c2345c66680190209007600082f506863c94020843711c2201c467400f802a0d44007802f003e0bec30b80430046019c037805d00ea020c00082f50039020eadb85df10c6298452f8ccd1916360418d83550f1901d600f802f002a2b841b08aac80df02a457d4067960e0d8455f402380020054017801f05f60d4404b8e4f1eea0a141a081c70282008c0aa94e70042409403a402380020054017801f05f6025c17a8043001e0d4452c806701f2008a033c001002a00bc00f82fb1eea393c14281c702820d0404b82f500860d443398e810c6e14dc011c4a70045007e000802f002a0d4403782f5003e019c7f29799053e05149e08083099a4862041c0011202019a00fc001002a00bc037835100ce077c7f289012f320b049ba8099003e602c6f081c680cf000400a802f00de003c03e82032c9e34bc0848309266205cc03395570a06401203ec09d06260d8c18b406f805e003c02e8239034a00bc06c405d805e003c5ae886314be322c5758b57160262045aa404d95660d9454b402f802a00bc0258105009a0174015800f00ba218c0b087cb00f900ae00082f51a2200aca21404d800201740078b5d0342034c6888b5710c601345759249238a15fa026c595001e2d74026886314c2297c6668c8b05762bac212878d164d01760178015009604140008015001e00bc43182f506a206040678161080e2034a178037078a026a02dc6e707490136017801500960414000801506a2003c02d809719e20784a73886302c2013400082f5018e132ca21404d8002003c017801506a2013402d886314c233340d08b5d02723dd406984ef078a3bca02dc105001e00bc0b48862809b000404b81550ce6252423f8e4f18720ff4a2e860b098a0d2c1a384450c662d74051841718be56f201cc7ab006f218c66781b0805f0004017800f16ba00541a882f511fe593cb358417006e218c52f8c8b045a1f8c01c85f7020a2d5c5a98649076a09fc35c8082807359bcb4c40378002000c007802f16ba4fd42ca820f089a0054062823906ce26744318a5f15d62d5c6459139007200dc59b402f800200bc00781a116ba083c00a835100b60134bcc80d3187201740be806910c65f34037832702c2032a034c0010c06132c08780cc80bb000402681df005e016c00782f503422d7400a83510012052c43180ef0642359452f84170cba322c373822280b7000402697990f06077c7f78c38805f000400780af16ba083c017808710c501360078180805f000417a800f16ba00541a890d9082e218c52f8c8b045a0c9c0b0802e804f00042c4858703cd006e40185cf108d003e00a801b06a2003c04a800105ea1dc410194eb2c9d007686c82b3297e0c247958209170a02e466b813e80372d74007804d00b60054013801b003a0294025401b820a003c02d801500960004013800f009a016c17a881b002a0d4406280a1019e06e401088030036218c530804f00ba0e9403483b51c2240ca034c0010dce016c050802103720bd406788030156384403440ab8002006c17a8f25019e5d4400086e729365cdc27e84492c8e07a4300405d80020bd400a8351019e105c4b38cbf04125e541da84fd0892127c26a807c804f000417a800f002a0d44821802723ea3442013c00f009a00541a880270002017417a83512086033c79280971c9e5d4498c8e112f450176000820327ea568c05d404d801e206c00a83510012017405688030a02388c5c280ab04022bdc562801116660d9405c8063009902b600082f5016d02ae007805d002a0d44025800105ea436479294bf0172105c10483a5170a1b9cb24405d8ee23164170805c81530d84559409d81562c32021c21f06c206aa007c00f0086005404ac61b1601008e00a82fb025a008a03ac12501c9008e000801505f63dd47278341053e025c17a8351004629641ce800d00e90236005808186560f141924043820a00040218d710045010e040808d00022d545ae80431ae22d4a021c86314c2))) (q (q (ReplayFast.packedGroup 6 0xa44818005061e09444ed8955006a168c029401d803a2d72023c0050aa20a6200ac02b0016012403e886514c2297c6458a670d1e333464a8317007a0b4c0078083007e070ca7c80410b2a011c35e85e100864b7c0da82171e1e09ccb49857b05fe246400a831d1249011e01f94f90106070c020804b170a011c0e5810d08b6093c2c681e88073002c01c8a968093012440d802b007a083c005800f010600fc4318a61192a333408d803925ba4b7c03683c5010d00e657d8b33165200e459540538aa2014a024c00f017e011e1d98083007e070c45681c9008100ae01e8b27089a010c01581808087218c5308ccd0d7a010c0da4045885a096c06c40438bc21af4007839510c60c9475f8a6104e615ec021403986c6067a017c86314ce297c3478c8b1b0200ba018cb3b01e62dba017c00b001e0e545868a9316062bf458291fd004f04040244021a3d2003a00fc39d001e002c04180a5014e02fc04b80af00620ef4044843d231d002e00581048007000c559401596c22da43dc8e9880270bfc022400b803e004c005800f005e020c431832514c20f1464a80ed010d004e007801300be0054013801f00b600840c8803916ba218c5308a5f199a322c02380371dee2d5c59b8135012a2c045938f95063a0f7c03940478f56011a02fc43f0155016e017800f0106026486c80b90386082489f841708822e14331805b16b9009e009802f001e027405094f90406218c20b8441087e297c5ae8041191608b43f1876309fa012cbca401f81a6003c0098027002a00840c880c30102007c01c8097078a019c19286b901e9009e0628edc803f02ec0678099047208240f240138026008400a800f032200e45ae801f00be009c4318a5f19160aec5308c9514ce29346668ab916022d5c8838b27166e0d8420f80d100f100e622084271d1a02aca134027804e007e007802f0176030c040801f00725174a60805e8073003c0618075078a00840aa8139007202ca00fc0bb0042015c592801e8027004c03b8021001e00bc07390930271004e0098077004f003c041802701c2015c06e80c9078a028c01b87ab0e825d9c26093bf016d01de00a80210322003c0fc805f80420602009c015001e020c03b80128007000c0cc400180be000207ac62f000103c6a22800081df194c00040eb8c3e0002073c30300010396bcc800081c7042c00040e197e2000206ec45d0001036e4c2800081b343ec00040d586d20002069cf170001033e6f28000819b000c55b40cb92020002064cc1f0001031e9f38000818b22c400040c39eea0002060ccc1000102ee7278000816f526c00040b586420002042c003010902ce27780008163500400040afa7de0002056c003309102ae51a800081533cdc00040a5aa860002051d4af000102866978000813b593c000409baf9a000204cd4bf0001025e9dd800081274ef4000409199760002046c36b0001022604c8000810f0cb4000408385ee0002040c3f3000101d61fa800080df0fac00040698646000202bc1df000101461bf8000807f0db4000402f86de0002013c385000100860198020803f000400782f7003e282a010c10516ba000401380210eca35f4034800f05ee01bc00a81110faa14ea010c02100d2009c000800f05ee01bc40d80c50a761f5401780511eea0f1402b887c805f00041b7800f05ee0ec406a808c805b000401f83b51b410086000808f00d2003c17b802700de008400a836f0a7600b43ea80750372498401f80bf115a171404083b5075200ba040c00105ee00fc05f83b7076a526c1de8463065246a203ac0010a763dd4222887c80df00041c2812280d3009c00780011ed214ea013c0270209017659582ff00b9016635e8b010d822acc594806f165626b41a48152804f206c062806302ee009c02c80678002025c00782f706de393c7ba8a5926320f140d68325006e244435c87ab05b218d2031c05516b901665ae805900a901761f0812880b3206c02e8001001e3dd41e293bb0c5e015e35c832480ab003c00e803f0769009e0828063002a066c02c881b018a05dc000800f00ae005417b88b11c9e3dd403b83c5277600dc01388630f56299c02a868f0fc60242031c00100b200540ff881b00bb03140bb4059809e041202bc001070a1dc47f883351a5d00fe00080bf007d013e5ae800f003a0ed4025c00103a262ba00ec00f017e22b400e403f84ba30dc9dd87c50b89007600e802f8002003c05f8d09082e10fc1d280410dce070200ec001001e0f149dd83250f8a1ae411b40158002003c17b83eb0702005460f8ce717e20cb4016949b003a22fc32c8cc10862046487d818b16f211d200ec105000200bc00782f707d600545f8803e802b003c00a801d007e00041c083eb117e330421890fb26322de419984750126062c206403f834200041c083eb085611dc5bc83c8803b0414000800f317e2c9c00a844d018a00fc45f800f072a218c00e815714c21ecc3da8043992a333402b403f8002005400798bf10c629846668043029200fa021c015030100fe00083eb00b2170a017c001001e206cc5f83eb018a218c530804f03a900ae000800f07d60752011c001001e0fac05f8ba1186e2d7420b83b5074a1b9c110401980020ecc1f582f7039d0056000800f317e0fac593881b018a041403181d4801f000400a83510032) (ReplayFast.packedGroup 5 0x28fc00d8ab31dea38e42cd87f7043a0d6a00dc037078a003c095800f1016251a004c0330007006c004800b0032007c014804d16662ca40018b2c803f00240078005164a00dc1e28146803b003c037800b011a4f2200dc0050032218c5308ccd0036080c0078083001600fc050809d087e555c07494f900824cf408490051d9263348c3942f004a08c200dc005001e020c01f820329f2070c77680408033001400ac00f0106532c0058de904ba08242fb866b0a8e01a41584009801200ac03140118d860042004c0050012002c00c82fb10ca297c00a800f0106532c40d8745033604bc07f4019a756001200ac00f003e00d2004c0090056008a004c005002a003c037800b01061dc405782e10162006c2178300800b006400488bf000a002c00e802705f621945308a6714d2345c6668a4d0d1e252c017838d03621b0436186bd16022cb454b8b2916562acc1ef87e72a0e3bd41488bb7123a0d6c2898b91127205fc042402f805238fa013c00f0016020c03780c108623c0c0818f7901b500760078009000a218c5308ccd003a06c41e291ed010611047bc902501d50076592801980660026004818080230f841824009800a002c004801900c600ec0088863005200745308a5f152e2ca45958ab316461134975802f037d0046005800516662b145b38b6f155200445a186bd13d638f44328713096612ac03d807114c2299c52f93571a2e242c3478d810e564d6499a8c5701ae2e4200ec00b001e0e54431802914ce297c54b8b33165232c45958b230d1e322c6c08d03004d006600480050016006417d886514c2299c52f868f19160074017838d060a09cc0148afb16660174594402f80b24eba00ec3b3003900660078009003200ae0148b268013003c0158009000a00d440d800b05f6219452f8031005e001400582fb10ca298452f8c8b14ce1a3c4dd800f00720c1459b83c501de2d7201ccd170d862cdc5a98ab916ba0c7c8418128806b020c1ce80a7017e025c92d931901d500ae0028015801e01bc1e49319018d001600288bf002a00a62f086bd001e0e544318043064a3afc53083e107be325466689bb25ba06d42bd80291206276c4aa8299090a022a00ac03d000a005401988bf041e002c0078afb152e2cb471f8b2919622cac728836302620e4c7128a6114ce297c3618d17199a293434782910362061c3f383c5123202b4492819d029a091c5df894700750056007800b010601bc02880c11e06021a002c181005600f400a820f103600e4027800b10c62984533868f1376333464a8a5f001e0e54017803b0d7a4b7496f803102360a341ef8611036a01c42bd837923a2)) (q (ReplayFast.packedGroup 4 0x325438f800f072a001c0098aa91686005c2f3800d161a004400a8b330d7a4b7c1d692dd042e0f7c3d584cf00e2128448c91d106f240dc4a789d50662011a00bc003002e0012009c003000a001c3a2800d002e006c009801d00d5004e4328a61199a325400783950262004c57d8afd25be0334aa6401390ca297c64580110025007607e87650ff20b0c5fa82670eb5006e00a800480270a240094017801e027c1da8209015100360018007003900165ae8b55001a006c00180051602219452f8c8b067a29ac4878a67149a29846668003057610845ab80170fca007c59b83a1004201fc55c4021841e032c3918b14803f002c54e401b8006001e005800f010647a4003885f0f962e1404b809b01520ce47bc400d96ba006c006886514c2325440d8a5f1916333400f828d00aa1af496f954d006247f417f821704e60cf487a401f80122c0200dcb27001a000c004886514be322c007802d033629743f1866116b9003600187c1001e001e0478edd170a258400680f1000e4efa004c0090c0e0066007806f0016207c06a4009964e000c0108005801e0244007804500de002c063808d085659a41dc933d0699000e08280090016001400c8003117e22cc3a280270052218c0178afb152e2cb45308a67006e0f841ef836302623334526890b176e) (q (ReplayFast.packedGroup 2 0x2f5a000cedd088200cc0418001259a037c1a78bbf01c60192004c00d000a00cc0078191010611042138e8d1bd22efc0b898c2800b041400480050006002c00c82fb001e0d4402b80b51db9002600a800506a2000c005800f00120bec02b80e501260f142658f99006d001600588650006001453089bb199a) (ReplayFast.packedGroup 1 0xc200140078001001a110401980bc800300240068005117e000c005800f1dba001c23480010f96025c07282b9022e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h44 h48 h52 h53 h58 h59 h64 h91 h112 h113 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u117 := (R (R (R Z4142 u48 48) u53 53) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z3733,Z931,Z931⟩,Z1520,(R u121 Z2107 121)⟩,⟨⟨(R Z442 u2 2),(R u57 Z3106 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1097 70),Z3881,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,(R Z2275 u112 112)⟩,⟨⟨(R Z602 u5 5),Z3325,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R (R Z4094 u48 48) u112 112),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1789,Z2422⟩,⟨⟨Z751,Z3528,Z751,Z751⟩,Z1413,(R u70 Z1938 70),Z2688⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z2880 u52 52) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z978,Z3776,Z978,Z978⟩,Z1544,Z2150⟩,⟨⟨(R Z472 u66 66),Z3199,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1130 7),Z4026,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,Z2309⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨Z1303,Z4112,Z1303,Z1303⟩,Z1827,Z2547⟩,⟨⟨(R u1 Z804 1),Z3591,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1452,(R u7 Z1974 7),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2903,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,(R u91 Z1573 91),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u91 Z519 91),(R (R Z3236 u59 59) u64 64),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1172,Z4045,Z1172,Z1172⟩,Z1725,Z2337⟩,⟨⟨(R u70 Z673 70),Z3425,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1360 91),Z4130,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z1847,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z854,Z3633,Z854,Z854⟩,(R Z1479 u125 125),Z2011,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3052,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3859,Z1057,Z1057⟩,Z1620,(R Z2221 u123 123)⟩,⟨⟨Z568,Z3299,Z568,Z568⟩,⟨Z1207,Z4077,Z1207,Z1207⟩,Z1752,(R Z2378 u112 112)⟩,⟨⟨(R u7 Z706 7),Z3477,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,Z4149,Z1393,Z1393⟩,Z1889,(R Z2645 u123 123)⟩,⟨⟨Z889,Z3690,Z889,Z889⟩,Z1497,(R u57 Z2070 57),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z939 91),Z3742,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1526,Z2122⟩,⟨⟨Z450,(R u57 Z3118 57),Z450,Z450⟩,⟨(R u70 Z1103 70),Z3885,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1650 1),Z2285⟩,⟨⟨Z612,Z3333,Z612,Z612⟩,⟨Z1271,Z4099,Z1271,Z1271⟩,(R Z1797 u67 67),(R Z2429 u112 112)⟩,⟨⟨Z768,Z3550,Z768,Z768⟩,Z1417,(R u70 Z1946 70),Z2692⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z2885 u52 52) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z982,Z3784,Z982,Z982⟩,(R Z1560 u27 27),Z2158⟩,⟨⟨Z487,(R (R Z3206 u122 122) u125 125),Z487,Z487⟩,⟨(R u71 Z1144 71),Z4031,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1699,Z2317⟩,⟨⟨(R u6 Z642 6),Z3385,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,Z4116,Z1312,Z1312⟩,Z1833,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z811 1),Z3603,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1456,Z1979,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2909,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1006,Z3827,Z1006,Z1006⟩,(R u91 Z1579 91),Z2198⟩,⟨⟨Z530,Z3247,Z530,Z530⟩,⟨Z1181,Z4050,Z1181,Z1181⟩,Z1733,(R Z2351 u48 48)⟩,⟨⟨(R u70 Z679 70),Z3434,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4134,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z1851,Z2613⟩,⟨⟨Z863,Z3644,Z863,Z863⟩,Z1483,(R (R Z2033 u8 8) u48 48),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),Z3863,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1626,Z2253⟩,⟨⟨Z576,Z3308,Z576,Z576⟩,⟨Z1216,Z4081,Z1216,Z1216⟩,(R Z1768 u3 3),Z2393⟩,⟨⟨(R u71 Z720 71),Z3495,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1400 u27 27),Z4154,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R Z1900 u69 69),Z2676⟩,⟨⟨(R Z896 u66 66),Z3707,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1505,(R u57 Z2078 57),Z2813⟩⟩⟩,⟨⟨⟨⟨Z141,(R u117 Z2846 117),Z141,Z141⟩,⟨Z952,Z3752,Z952,Z952⟩,Z1531,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z457,Z3178,Z457,Z457⟩,⟨(R u7 Z1116 7),Z4018,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1661,Z2299⟩,⟨⟨Z619,Z3341,Z619,Z619⟩,⟨Z1283,Z4103,Z1283,Z1283⟩,Z1806,(R Z2433 u112 112)⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3568,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1421,(R u70 Z1951 70),Z2696⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2892,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z987,Z3791,Z987,Z987⟩,Z1564,(R Z2166 u122 122)⟩,⟨⟨(R u91 Z503 91),(R Z3210 u122 122),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1152 71),Z4036,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1707,(R Z2325 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3408,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1320 u122 122),Z4121,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1837,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z826 65),Z3614,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1462,(R u71 Z1994 71),Z2766⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u57 Z2924 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z3833,Z1035,Z1035⟩,(R Z1609 u64 64),Z2205⟩,⟨⟨(R Z552 u44 44),(R (R Z3260 u123 123) u125 125),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1190,Z4054,Z1190,Z1190⟩,(R Z1743 u66 66),Z2361⟩,⟨⟨(R u7 Z691 7),Z3443,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,Z4139,Z1375,Z1375⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z873,Z3654,Z873,Z873⟩,Z1487,Z2043,(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z425,Z3097,Z425,Z425⟩,⟨(R u6 Z1076 6),Z3873,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1632,Z2263⟩,⟨⟨Z580,(R Z3315 u112 112),Z580,Z580⟩,⟨(R u57 Z1234 57),Z4086,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1774,Z2398⟩,⟨⟨(R u71 Z727 71),Z3508,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1405 91),Z4162,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u6 Z1915 6),Z2680⟩,⟨⟨Z905,Z3713,Z905,Z905⟩,Z1511,Z2086,Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2857,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z973 u52 52),Z3763,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1536,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z466,(R Z3182 u64 64),Z466,Z466⟩,⟨(R u7 Z1124 7),Z4022,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1679 65),Z2303⟩,⟨⟨(R Z628 u69 69),Z3372,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),Z4107,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z795 1),Z3583,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1442,(R u7 Z1967 7),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2899,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z993,Z3816,Z993,Z993⟩,Z1569,Z2170⟩,⟨⟨(R u91 Z510 91),(R (R Z3232 u59 59) u64 64),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1158,(R (R Z4040 u48 48) u112 112),Z1158,Z1158⟩,Z1720,Z2329⟩,⟨⟨(R u70 Z664 70),Z3415,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1353 91),Z4125,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1842,Z2586⟩,⟨⟨(R Z840 u113 113),Z3620,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1471,(R u71 Z2002 71),Z2771⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2928 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1043 117),Z3840,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R Z1613 u64 64),Z2214⟩,⟨⟨Z560,Z3292,Z560,Z560⟩,⟨Z1198,Z4059,Z1198,Z1198⟩,Z1747,Z2372⟩,⟨⟨(R u7 Z700 7),Z3469,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1389,(R (R Z4144 u48 48) u112 112),Z1389,Z1389⟩,(R u117 Z1881 117),Z2639⟩,⟨⟨Z880,Z3665,Z880,Z880⟩,Z1492,(R (R Z2062 u72 72) u112 112),Z2793⟩⟩,⟨⟨⟨Z433,(R (R Z3101 u122 122) u123 123),Z433,Z433⟩,⟨(R u70 Z1089 70),Z3877,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,(R Z2270 u112 112)⟩,⟨⟨Z593,Z3319,Z593,Z593⟩,⟨(R u121 Z1251 121),Z4090,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1780,(R Z2406 u48 48)⟩,⟨⟨Z735,Z3517,Z735,Z735⟩,⟨(R u91 Z1409 91),Z4166,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u6 Z1923 6),Z2684⟩,⟨⟨Z925,Z3719,Z925,Z925⟩,Z1516,(R u121 Z2100 121),(R u117 Z2833 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2838,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z933 91),Z3735,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1522,(R u121 Z2109 121)⟩,⟨⟨(R Z443 u2 2),(R u57 Z3111 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1099 70),Z3882,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),Z2276⟩,⟨⟨Z607,Z3327,Z607,Z607⟩,⟨(R u121 Z1260 121),Z4095,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1794 u67 67),Z2424⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3531,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1414,(R u70 Z1940 70),Z2689⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2881 u52 52) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3778,Z979,Z979⟩,Z1549,Z2152⟩,⟨⟨Z474,Z3200,Z474,Z474⟩,⟨Z1132,Z4028,Z1132,Z1132⟩,Z1695,Z2311⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1306,Z4113,Z1306,Z1306⟩,Z1828,Z2548⟩,⟨⟨(R u1 Z806 1),Z3593,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1453,(R u7 Z1976 7),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z368,Z2906,Z368,Z368⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,Z1575,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R Z522 u67 67),(R Z3237 u59 59),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1174,Z4046,Z1174,Z1174⟩,Z1727,Z2339⟩,⟨⟨(R u70 Z674 70),Z3427,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1362 91),Z4131,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z1848,(R Z2593 u122 122)⟩,⟨⟨Z856,Z3635,Z856,Z856⟩,(R Z1480 u125 125),Z2014,(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z3860,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1622,(R Z2222 u123 123)⟩,⟨⟨Z569,Z3301,Z569,Z569⟩,⟨(R Z1210 u72 72),Z4078,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1754,(R Z2379 u112 112)⟩,⟨⟨Z709,Z3488,Z709,Z709⟩,⟨Z1394,Z4150,Z1394,Z1394⟩,(R u117 Z1890 117),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z892 u66 66),Z3694,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1499,(R u57 Z2072 57),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2843 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z942 91),Z3743,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1528,Z2124⟩,⟨⟨Z451,(R u57 Z3124 57),Z451,Z451⟩,⟨Z1105,Z3886,Z1105,Z1105⟩,(R u1 Z1653 1),Z2289⟩,⟨⟨Z613,Z3335,Z613,Z613⟩,⟨Z1274,Z4100,Z1274,Z1274⟩,(R Z1798 u67 67),(R Z2430 u112 112)⟩,⟨⟨Z771,Z3563,Z771,Z771⟩,Z1418,(R u70 Z1947 70),Z2693⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2888,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z3786,Z983,Z983⟩,(R u91 Z1561 91),Z2161⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3207 u122 122) u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1146 71),Z4032,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1701,Z2320⟩,⟨⟨(R u6 Z644 6),Z3386,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1317 u122 122),Z4117,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1834,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z814,Z3610,Z814,Z814⟩,Z1457,(R u71 Z1988 71),Z2753⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2910,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3828,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1584,Z2200⟩,⟨⟨Z532,Z3257,Z532,Z532⟩,⟨(R Z1184 u8 8),Z4051,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1736,(R Z2353 u48 48)⟩,⟨⟨Z682,Z3437,Z682,Z682⟩,⟨(R (R u91 Z1372 91) u123 123),Z4136,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z1852,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z866 u2 2),Z3645,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1484,(R (R Z2035 u8 8) u48 48),(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z417,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z417,Z417⟩,⟨(R u6 Z1071 6),Z3864,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1627,Z2257⟩,⟨⟨Z577,(R Z3311 u112 112),Z577,Z577⟩,⟨(R u57 Z1223 57),(R (R Z4082 u48 48) u112 112),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1769 u3 3),Z2394⟩,⟨⟨(R u71 Z721 71),Z3500,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1402 91),Z4155,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z1905,Z2677⟩,⟨⟨(R Z897 u66 66),Z3708,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1508,(R u57 Z2080 57),Z2814⟩⟩⟩,⟨⟨⟨⟨Z161,(R u117 Z2847 117),Z161,Z161⟩,⟨Z953,Z3754,Z953,Z953⟩,Z1532,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z459,(R (R Z3179 u58 58) u64 64),Z459,Z459⟩,⟨(R u7 Z1118 7),Z4019,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),Z2300⟩,⟨⟨Z622,Z3351,Z622,Z622⟩,⟨(R Z1291 u58 58),Z4104,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1812,(R u57 Z2490 57)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3569,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1427,Z1952,Z2697⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2896,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z3810,Z988,Z988⟩,(R u91 Z1565 91),(R Z2167 u122 122)⟩,⟨⟨Z504,Z3211,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4037,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,(R Z2326 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3410,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1321 u122 122),Z4122,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1839,Z2579⟩,⟨⟨(R u65 Z830 65),Z3615,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1465,(R u71 Z1997 71),Z2767⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z2925 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1037 117),Z3835,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1610 u64 64),Z2207⟩,⟨⟨(R Z553 u44 44),(R Z3261 u125 125),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1191,(R (R Z4055 u48 48) u112 112),Z1191,Z1191⟩,(R Z1744 u66 66),Z2362⟩,⟨⟨(R u7 Z694 7),Z3445,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1386,(R (R Z4140 u48 48) u112 112),Z1386,Z1386⟩,(R (R Z1876 u5 5) u53 53),Z2626⟩,⟨⟨Z875,Z3656,Z875,Z875⟩,Z1488,Z2049,Z2790⟩⟩,⟨⟨⟨Z427,Z3098,Z427,Z427⟩,⟨(R u6 Z1077 6),Z3874,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1633,Z2264⟩,⟨⟨Z584,(R Z3316 u112 112),Z584,Z584⟩,⟨(R u57 Z1235 57),Z4087,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1775,Z2399⟩,⟨⟨(R u71 Z729 71),Z3509,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u91 Z1406 91),Z4163,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u6 Z1918 6),Z2681⟩,⟨⟨Z911,Z3715,Z911,Z911⟩,Z1512,(R u121 Z2093 121),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨Z187,Z2859,Z187,Z187⟩,⟨(R Z975 u52 52),Z3767,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1537,Z2145⟩,⟨⟨(R Z468 u66 66),(R Z3183 u58 58),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1126 7),Z4023,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1681 65),Z2304⟩,⟨⟨(R Z630 u69 69),Z3373,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1295 u58 58),Z4109,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z798 1),Z3585,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1449,(R u7 Z1968 7),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2900,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z3817,Z995,Z995⟩,Z1570,Z2181⟩,⟨⟨(R u91 Z512 91),(R (R Z3233 u59 59) u64 64),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1163,Z4041,Z1163,Z1163⟩,Z1721,Z2334⟩,⟨⟨(R u70 Z667 70),Z3417,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1354 91),Z4126,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z1843,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z845,Z3627,Z845,Z845⟩,(R Z1476 u125 125),(R u71 Z2003 71),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1045 117),Z3841,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1615,(R Z2217 u123 123)⟩,⟨⟨Z562,Z3294,Z562,Z562⟩,⟨Z1200,Z4060,Z1200,Z1200⟩,Z1748,Z2374⟩,⟨⟨(R u7 Z701 7),Z3470,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1390,(R (R Z4145 u48 48) u112 112),Z1390,Z1390⟩,Z1883,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z882,Z3670,Z882,Z882⟩,Z1493,(R (R Z2063 u72 72) u112 112),Z2794⟩⟩,⟨⟨⟨Z434,(R (R Z3102 u122 122) u123 123),Z434,Z434⟩,⟨(R u70 Z1091 70),Z3878,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,(R Z2271 u112 112)⟩,⟨⟨Z596,Z3320,Z596,Z596⟩,⟨(R u121 Z1252 121),Z4091,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1783,Z2419⟩,⟨⟨Z739,Z3519,Z739,Z739⟩,⟨(R u91 Z1410 91),Z4167,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u6 Z1924 6),Z2685⟩,⟨⟨(R u91 Z926 91),Z3721,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1517,(R u121 Z2102 121),(R u117 Z2834 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z935 91),Z3737,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1523,Z2112⟩,⟨⟨(R Z446 u2 2),(R u57 Z3112 57),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1100 70),Z3883,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2280⟩,⟨⟨Z609,Z3328,Z609,Z609⟩,⟨(R u121 Z1261 121),Z4096,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1795 u67 67),Z2425⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z3543,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1415,(R u70 Z1941 70),Z2690⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2883 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z3780,Z980,Z980⟩,Z1550,Z2154⟩,⟨⟨Z478,Z3204,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4029,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1696,Z2313⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1307,Z4114,Z1307,Z1307⟩,Z1830,Z2551⟩,⟨⟨(R u1 Z808 1),Z3596,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1454,(R u7 Z1977 7),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2907,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z3825,Z1003,Z1003⟩,Z1576,(R Z2196 u59 59)⟩,⟨⟨Z527,Z3245,Z527,Z527⟩,⟨Z1176,Z4047,Z1176,Z1176⟩,Z1730,Z2346⟩,⟨⟨(R u70 Z676 70),Z3432,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1365 91),(R (R Z4132 u48 48) u112 112),(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z1849,Z2594⟩,⟨⟨Z858,Z3641,Z858,Z858⟩,Z1481,Z2017,(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z3861,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1623,Z2251⟩,⟨⟨Z574,Z3303,Z574,Z574⟩,⟨(R Z1212 u72 72),Z4079,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1760,(R Z2381 u112 112)⟩,⟨⟨(R u71 Z714 71),Z3489,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4151,Z1395,Z1395⟩,(R u117 Z1892 117),Z2674⟩,⟨⟨(R Z894 u66 66),Z3696,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1500,(R u57 Z2074 57),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2844 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u67 67),Z3746,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1529,Z2126⟩,⟨⟨Z453,Z3158,Z453,Z453⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,(R u1 Z1655 1),Z2297⟩,⟨⟨Z616,Z3337,Z616,Z616⟩,⟨Z1275,Z4101,Z1275,Z1275⟩,Z1799,(R Z2431 u112 112)⟩,⟨⟨Z777,Z3564,Z777,Z777⟩,Z1419,(R u70 Z1949 70),Z2694⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2890,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3787,Z984,Z984⟩,Z1562,(R Z2164 u122 122)⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z3208 u125 125),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1704,(R Z2323 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3388,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1318 u122 122),Z4119,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1835,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3611,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1459,(R u71 Z1991 71),Z2764⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2911,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3829,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1587,Z2201⟩,⟨⟨(R Z550 u44 44),(R (R Z3258 u123 123) u125 125),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1186 u8 8),Z4052,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R Z1741 u66 66),(R Z2355 u48 48)⟩,⟨⟨Z686,Z3439,Z686,Z686⟩,⟨(R (R u91 Z1373 91) u123 123),Z4137,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z1854,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z868 u2 2),Z3651,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1485,Z2038,(R u117 Z2786 117)⟩⟩,⟨⟨⟨Z421,Z3095,Z421,Z421⟩,⟨(R u6 Z1073 6),Z3866,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1628,Z2258⟩,⟨⟨Z578,(R Z3313 u112 112),Z578,Z578⟩,⟨(R u57 Z1225 57),Z4083,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1772 u3 3),Z2395⟩,⟨⟨(R u71 Z723 71),Z3501,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1403 91),Z4156,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u6 Z1912 6),Z2678⟩,⟨⟨Z898,Z3710,Z898,Z898⟩,Z1509,(R u57 Z2081 57),Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2849,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z962,Z3756,Z962,Z962⟩,Z1533,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z460,(R (R Z3180 u58 58) u64 64),Z460,Z460⟩,⟨(R u7 Z1120 7),Z4020,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),Z2301⟩,⟨⟨Z625,Z3352,Z625,Z625⟩,⟨(R Z1292 u58 58),(R (R Z4105 u48 48) u112 112),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2496 57)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3570,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1428,Z1958,Z2698⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2897,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3811,Z990,Z990⟩,(R u91 Z1566 91),(R Z2168 u122 122)⟩,⟨⟨(R u91 Z506 91),Z3227,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1155 71),Z4038,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1715 u2 2),(R Z2327 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3412,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1350 91),Z4123,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1840,Z2580⟩,⟨⟨(R u65 Z832 65),Z3616,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1466,(R u71 Z1999 71),Z2768⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u57 Z2926 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1039 117),Z3837,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1611 u64 64),Z2209⟩,⟨⟨Z554,(R (R Z3263 u123 123) u125 125),Z554,Z554⟩,⟨Z1194,Z4056,Z1194,Z1194⟩,(R Z1745 u66 66),Z2363⟩,⟨⟨(R u7 Z695 7),Z3446,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1387,(R (R Z4141 u48 48) u112 112),Z1387,Z1387⟩,Z1879,Z2627⟩,⟨⟨Z876,Z3661,Z876,Z876⟩,Z1490,(R (R Z2059 u72 72) u112 112),Z2791⟩⟩,⟨⟨⟨Z428,(R (R Z3099 u122 122) u123 123),Z428,Z428⟩,⟨Z1079,Z3875,Z1079,Z1079⟩,Z1634,Z2265⟩,⟨⟨Z586,Z3317,Z586,Z586⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4088,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1777,Z2401⟩,⟨⟨(R u71 Z730 71),Z3510,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u91 Z1407 91),Z4164,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u6 Z1920 6),Z2682⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3716,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1513,(R u121 Z2096 121),(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2862,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u52 52),Z3773,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1538,Z2147⟩,⟨⟨(R Z469 u66 66),(R (R Z3184 u58 58) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1127 7),(R (R Z4024 u48 48) u112 112),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1684 65),Z2306⟩,⟨⟨(R Z631 u69 69),Z3375,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1297,Z4110,Z1297,Z1297⟩,(R (R Z1825 u44 44) u52 52),(R Z2511 u53 53)⟩,⟨⟨(R u1 Z800 1),Z3586,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1450,(R u7 Z1971 7),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2901,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3818,Z998,Z998⟩,(R u91 Z1571 91),(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z513,(R (R Z3234 u59 59) u64 64),Z513,Z513⟩,⟨Z1168,Z4042,Z1168,Z1168⟩,Z1722,Z2335⟩,⟨⟨(R u70 Z668 70),Z3422,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1356 91),Z4128,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1845,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z847,Z3629,Z847,Z847⟩,(R Z1477 u125 125),(R u71 Z2004 71),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u121 Z2944 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u117 Z1048 117),Z3854,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1616,(R Z2219 u123 123)⟩,⟨⟨Z566,Z3295,Z566,Z566⟩,⟨Z1202,Z4061,Z1202,Z1202⟩,Z1749,(R Z2376 u112 112)⟩,⟨⟨(R u7 Z703 7),Z3471,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1391,(R (R Z4146 u48 48) u112 112),Z1391,Z1391⟩,(R u117 Z1884 117),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z884,Z3684,Z884,Z884⟩,Z1494,Z2064,Z2796⟩⟩,⟨⟨⟨Z437,(R Z3103 u123 123),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3879,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,(R Z2272 u112 112)⟩,⟨⟨Z599,Z3321,Z599,Z599⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4092,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1784,Z2420⟩,⟨⟨Z742,Z3521,Z742,Z742⟩,(R u91 Z1411 91),(R u6 Z1925 6),Z2686⟩,⟨⟨Z928,Z3722,Z928,Z928⟩,Z1518,(R u121 Z2104 121),(R u117 Z2835 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2840,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z937,Z3739,Z937,Z937⟩,Z1525,Z2117⟩,⟨⟨Z448,(R u57 Z3117 57),Z448,Z448⟩,⟨(R u70 Z1102 70),Z3884,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1649 1),Z2283⟩,⟨⟨Z610,Z3331,Z610,Z610⟩,⟨Z1269,Z4098,Z1269,Z1269⟩,(R Z1796 u67 67),Z2427⟩,⟨⟨Z766,Z3546,Z766,Z766⟩,Z1416,(R u70 Z1944 70),Z2691⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2884 u52 52) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3782,Z981,Z981⟩,(R Z1555 u27 27),Z2156⟩,⟨⟨Z481,(R (R Z3205 u122 122) u125 125),Z481,Z481⟩,⟨(R u71 Z1142 71),Z4030,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1698,Z2315⟩,⟨⟨(R u6 Z641 6),Z3384,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1309,(R (R Z4115 u48 48) u112 112),Z1309,Z1309⟩,Z1831,Z2560⟩,⟨⟨(R u1 Z809 1),Z3602,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1455,(R u7 Z1978 7),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2908,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3826,Z1004,Z1004⟩,(R u91 Z1578 91),Z2197⟩,⟨⟨Z529,Z3246,Z529,Z529⟩,⟨Z1178,Z4049,Z1178,Z1178⟩,Z1731,Z2348⟩,⟨⟨(R u70 Z677 70),Z3433,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4133,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z1850,Z2606⟩,⟨⟨Z860,Z3642,Z860,Z860⟩,Z1482,Z2023,(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),Z3862,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1624,Z2252⟩,⟨⟨Z575,Z3305,Z575,Z575⟩,⟨(R Z1213 u72 72),Z4080,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1763,Z2382⟩,⟨⟨(R u71 Z717 71),Z3491,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1396 u27 27),Z4152,(R Z1396 u27 27),(R Z1396 u27 27)⟩,(R u117 Z1895 117),Z2675⟩,⟨⟨(R Z895 u66 66),Z3706,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1502,(R u57 Z2076 57),Z2812⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u117 Z2845 117),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z951,Z3749,Z951,Z951⟩,Z1530,Z2135⟩,⟨⟨Z454,Z3167,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4016,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1656 1),Z2298⟩,⟨⟨Z618,Z3339,Z618,Z618⟩,⟨Z1277,Z4102,Z1277,Z1277⟩,Z1800,(R Z2432 u112 112)⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3566,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1420,(R u70 Z1950 70),Z2695⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2891,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3789,Z986,Z986⟩,Z1563,Z2165⟩,⟨⟨Z501,(R (R Z3209 u122 122) u125 125),Z501,Z501⟩,⟨(R u71 Z1150 71),Z4035,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,Z2324⟩,⟨⟨(R u6 Z648 6),Z3390,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1319 u122 122),Z4120,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1836,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z824 65),Z3613,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1460,(R u71 Z1993 71),Z2765⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z2923 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1034 117),Z3830,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1595,Z2203⟩,⟨⟨(R Z551 u44 44),(R (R Z3259 u123 123) u125 125),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1187 u8 8),Z4053,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1742 u66 66),Z2360⟩,⟨⟨(R u7 Z688 7),Z3441,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4138,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z1863,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z872,Z3652,Z872,Z872⟩,Z1486,Z2040,(R u117 Z2787 117)⟩⟩,⟨⟨⟨Z424,Z3096,Z424,Z424⟩,⟨(R u6 Z1074 6),Z3868,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1629,Z2259⟩,⟨⟨Z579,(R Z3314 u112 112),Z579,Z579⟩,⟨(R u57 Z1226 57),Z4084,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1773,Z2396⟩,⟨⟨(R u71 Z726 71),Z3505,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1404 91),Z4157,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u6 Z1914 6),Z2679⟩,⟨⟨Z902,Z3712,Z902,Z902⟩,Z1510,(R u57 Z2083 57),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2850,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z963,Z3757,Z963,Z963⟩,Z1534,(R Z2142 u58 58)⟩,⟨⟨Z463,(R (R Z3181 u58 58) u64 64),Z463,Z463⟩,⟨(R u7 Z1122 7),Z4021,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1675 65),Z2302⟩,⟨⟨(R Z627 u69 69),Z3353,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4106,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1822 u52 52),(R u57 Z2497 57)⟩,⟨⟨Z792,Z3582,Z792,Z792⟩,Z1431,(R u7 Z1965 7),Z2699⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2898,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z3813,Z992,Z992⟩,(R u91 Z1567 91),(R Z2169 u122 122)⟩,⟨⟨Z507,Z3231,Z507,Z507⟩,⟨(R u71 Z1156 71),Z4039,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1716 u2 2),(R Z2328 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3413,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1351 91),(R (R Z4124 u48 48) u112 112),(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z1841,Z2583⟩,⟨⟨(R u65 Z835 65),Z3619,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1468,(R u71 Z2000 71),Z2770⟩⟩,⟨⟨⟨Z391,(R u57 Z2927 57),Z391,Z391⟩,⟨Z1041,Z3839,Z1041,Z1041⟩,(R Z1612 u64 64),Z2211⟩,⟨⟨Z557,Z3291,Z557,Z557⟩,⟨Z1196,Z4057,Z1196,Z1196⟩,Z1746,Z2365⟩,⟨⟨(R u7 Z697 7),Z3465,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1388,(R (R Z4143 u48 48) u112 112),Z1388,Z1388⟩,Z1880,Z2630⟩,⟨⟨Z878,Z3663,Z878,Z878⟩,Z1491,(R (R Z2061 u72 72) u112 112),Z2792⟩⟩,⟨⟨⟨Z431,(R (R Z3100 u122 122) u123 123),Z431,Z431⟩,⟨(R u70 Z1086 70),Z3876,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,Z2269⟩,⟨⟨Z590,Z3318,Z590,Z590⟩,⟨(R u121 Z1249 121),Z4089,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1778,(R Z2404 u48 48)⟩,⟨⟨(R u71 Z732 71),Z3512,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u91 Z1408 91),Z4165,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u6 Z1921 6),Z2683⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3718,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1514,(R u121 Z2098 121),(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2863,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z977 u52 52),Z3775,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1543,Z2148⟩,⟨⟨(R Z471 u66 66),Z3198,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1129 7),Z4025,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1687 u113 113),Z2307⟩,⟨⟨(R Z632 u69 69),Z3376,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1300,Z4111,Z1300,Z1300⟩,Z1826,Z2541⟩,⟨⟨(R u1 Z802 1),Z3589,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1451,(R u7 Z1973 7),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2902,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3820,Z999,Z999⟩,(R u91 Z1572 91),(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u91 Z516 91),(R Z3235 u64 64),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1170,Z4044,Z1170,Z1170⟩,Z1724,Z2336⟩,⟨⟨(R u70 Z670 70),Z3424,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1359 91),Z4129,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z1846,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z849,Z3632,Z849,Z849⟩,(R Z1478 u125 125),Z2005,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1051 u69 69),Z3858,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1617,(R Z2220 u123 123)⟩,⟨⟨Z567,Z3297,Z567,Z567⟩,⟨Z1204,Z4062,Z1204,Z1204⟩,Z1751,(R Z2377 u112 112)⟩,⟨⟨(R u7 Z704 7),Z3472,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1392,Z4147,Z1392,Z1392⟩,(R u117 Z1886 117),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z886,Z3689,Z886,Z886⟩,Z1496,(R u57 Z2067 57),Z2797⟩⟩,⟨⟨⟨Z440,(R Z3104 u122 122),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3880,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,(R Z2274 u112 112)⟩,⟨⟨(R Z601 u5 5),Z3323,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4093,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1786,Z2421⟩,⟨⟨Z745,Z3524,Z745,Z745⟩,Z1412,(R u70 Z1935 70),Z2687⟩,⟨⟨(R u91 Z929 91),Z3724,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1519,(R u121 Z2106 121),(R u117 Z2836 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
