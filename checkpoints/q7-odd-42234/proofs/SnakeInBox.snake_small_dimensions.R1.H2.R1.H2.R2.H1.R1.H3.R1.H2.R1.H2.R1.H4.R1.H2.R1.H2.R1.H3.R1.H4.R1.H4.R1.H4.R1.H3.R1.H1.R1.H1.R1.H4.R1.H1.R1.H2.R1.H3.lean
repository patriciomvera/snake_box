import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2105553) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 1736721) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 32439015923739) (lf 6107586579)) (node (node (lf 918828892453732484) (lf 3260675) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127004935774371) (lf 102266795671606) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 52233044189211)) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992683) (lf 125358956118106) (lf 12684992683) (lf 12684992683)) (lf 11953940561512599404548) (lf 122610245099727)) (node (node (lf 10404369013426501156891) (lf 15033171973) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913945638) (lf 12175256455500821782594) (lf 57731273498697))) (node (node (node (lf 1597587) (lf 1745077) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1015825) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 3468384250458863616022)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 57727649128487) (lf 117660227125306) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588751483038) (lf 122060489179290)) (node (node (lf 118209782210711) (lf 3277139) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226795) (lf 139653278580836) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 4722803383716721393696)) (node (node (lf 2214830101) (lf 1105937) (lf 2214830101) (lf 2214830101)) (lf 66524279136309) (lf 5167996997) (lf 136904835915977))) (node (node (node (lf 581639) (lf 8523595838) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 136349643374616) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 66526426882121)) (node (node (lf 3422724115) (lf 3277083) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 123709890928845)) (node (node (lf 48932092846101) (lf 3285391) (lf 48932092846101) (lf 48932092846101)) (lf 12953460909) (lf 118211393151171) (lf 9445746396616225063072)) (node (node (lf 8117414157133615939732) (lf 1736839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 5436465223) (lf 58830449360938))) (node (node (node (lf 630801) (lf 141304358969569) (lf 630801) (lf 630801)) (node (lf 8412526040113556504708) (lf 11275305000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956091) (lf 123709622493385)) (node (node (lf 10182836931262867980292) (lf 3260715) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 129204361715875) (lf 15034122336) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 101715094446217) (lf 12080021509) (lf 101715094446217) (lf 101715094446217)) (lf 270246767524986900) (lf 119310502125765) (lf 15638241445)) (node (node (lf 12819095707) (lf 17046683655) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 53331750395977) (lf 2089191)))) (node (node (node (node (lf 286727) (lf 17248886961) (lf 286727) (lf 286727)) (node (lf 123708011454623) (lf 14630469649) (lf 123708011454623) (lf 123708011454623)) (lf 279255615845777434) (lf 14564368581)) (node (node (lf 253959) (lf 3350935) (lf 253959) (lf 253959)) (node (lf 100617059360931) (lf 117659958689846) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 423388948615282714)) (node (node (lf 47832447049751) (lf 3342661) (lf 47832447049751) (lf 47832447049751)) (node (lf 846773498580123812) (lf 14630748250) (lf 846773498580123812) (lf 846773498580123812)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 120407060603027) (lf 15435874309) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 129206509478091) (lf 57731273269289))) (node (node (node (lf 73733) (lf 16711884985) (lf 73733) (lf 73733)) (node (lf 3615787041520735256611) (lf 92369177608216) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860085) (lf 423386199232135190)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 3837174995301750325256) (lf 126456320278586) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356260913) (lf 53332555816989)) (node (node (lf 7896026205551489900678) (lf 3244381) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564847) (lf 139653412798566) (lf 1564847) (lf 1564847)) (lf 56630687899719) (lf 123710025212065)) (node (node (lf 6241361941) (lf 11274616839) (lf 6241361941) (lf 6241361941)) (lf 31339772715033) (lf 663629) (lf 15638241481))) (node (node (node (lf 1630343) (lf 2105473) (lf 1630343) (lf 1630343)) (node (lf 99517145063587) (lf 100066832859176) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 66526963769369)) (node (node (lf 5570224147) (lf 3178789) (lf 5570224147) (lf 5570224147)) (node (lf 25841543503907) (lf 14228717640) (lf 25841543503907) (lf 25841543503907)) (lf 106115557105825) (lf 1008927826794610844)) (node (node (lf 3246879176145877762056) (lf 57349) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3959857203) (lf 8486430125394151096454) (lf 6778806307)) (node (node (lf 6375612447) (lf 15033171975) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 14027448523) (lf 7181475917))) (node (node (node (lf 368669) (lf 141304358772929) (lf 368669) (lf 368669)) (node (lf 56627600613411) (lf 105565196386356) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956079) (lf 119311307448473)) (node (node (lf 117110136283283) (lf 3244337) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053937981860438178) (lf 16644735096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 69825364418639)) (node (node (lf 7969714099905612644488) (lf 12482723845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685090997) (lf 128107132035269) (lf 57731273482279)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 136902151184537) (lf 123709085573321) (lf 2089135)))) (node (node (node (node (lf 9518817198302440767492) (lf 811059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454617) (lf 15301640209) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 1761367)) (node (node (lf 647215) (lf 3326217) (lf 647215) (lf 647215)) (node (lf 6715398561535624495238) (lf 126456051843126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 100615582834835) (lf 3162443) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 128657893703776) (lf 3154468903) (lf 3154468903)) (lf 125908377215173) (lf 9371954918371161129118)) (node (node (lf 120409073901723) (lf 16643981317) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168982) (lf 120410416439491) (lf 66527500509225))) (node (node (node (lf 1122437) (lf 8389369917) (lf 1122437) (lf 1122437)) (node (lf 93469629776035) (lf 105563317338136) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977629) (lf 122060287959190)) (node (node (lf 663569) (lf 3277077) (lf 663569) (lf 663569)) (node (lf 128104984289447) (lf 139650460008506) (lf 128104984289447) (lf 128104984289447)) (lf 35738221944865) (lf 68725987057693)) (node (node (lf 13745439023113) (lf 3293535) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215841098488869093392) (lf 16644014200) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 98530627489893313900199942) (lf 141302345474265)) (node (node (lf 12684861595) (lf 12214255623) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 14027432139) (lf 16712016041))) (node (node (node (lf 79791760533807327459983364) (lf 70927023808609) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436579) (lf 14228455464) (lf 125906229436579) (lf 125906229436579)) (lf 864795044787683500) (lf 136903762043093)) (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (node (lf 10994736874783114616866) (lf 125357748158536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 119307280507029) (lf 139269) (lf 119307280507029) (lf 119307280507029)) (lf 3691405347) (lf 44535120453641) (lf 7181459523)) (node (node (lf 4228112407) (lf 15435874311) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 13893198023) (lf 8389435469))) (node (node (node (lf 1417361) (lf 17248821441) (lf 1417361) (lf 1417361)) (node (lf 56628003266595) (lf 119858847760436) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705591) (lf 136904298930329)) (node (node (lf 6641530511650192507012) (lf 3178809) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3020251173) (lf 123159664394326) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 7969822190145161560200) (lf 13422362629) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 8560262142083443769540) (lf 468430992672604198)) (node (node (lf 53328528793625) (lf 12214255633) (lf 53328528793625) (lf 53328528793625)) (lf 9150418326558640242840) (lf 14027432137) (lf 17114685647)))) (node (node (node (node (lf 1204359) (lf 2040021) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624741008) (lf 15704342545) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 855787295844155546) (lf 52232641470487)) (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 122060556427466)) (node (node (lf 118209782161559) (lf 3211601) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (lf 8412670170696942895236) (lf 53332690051161)) (node (node (lf 1286173) (lf 17046683653) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 981897982156300482) (lf 128108608659625))) (node (node (node (lf 1105927) (lf 8590975070) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 123155503644696) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810925) (lf 1777753)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 128105521160357) (lf 119859653066816) (lf 128105521160357) (lf 128105521160357)) (lf 4722659250934043246624) (lf 123709890977997)) (node (node (lf 48930482233367) (lf 3178861) (lf 48930482233367) (lf 48930482233367)) (lf 11879702697) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 14832378013) (lf 12885426183) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14832771277) (lf 1925227))) (node (node (node (lf 7379382255801213173892) (lf 70926889590849) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229502117) (lf 125355600674856) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 123709622509721)) (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (node (lf 102815948431523) (lf 13422788680) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 53332690001951)) (node (node (lf 101715094462601) (lf 10200743941) (lf 101715094462601) (lf 101715094462601)) (lf 92484965266054652776169490) (lf 3837319124235667931144) (lf 6778806309)) (node (node (lf 10805829783) (lf 16643981319) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 1695943) (lf 1925351))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 88859811084653856798556166) (lf 128654940913716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 9150593986187843141784)) (node (node (lf 1237015) (lf 3162431) (lf 1237015) (lf 1237015)) (node (lf 4094009381) (lf 136353804124246) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 140202833862871)) (node (node (lf 50031738740763) (lf 14362001413) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680295) (lf 8560262142083443769480) (lf 15503777959)) (node (node (lf 53330676293661) (lf 12885426193) (lf 53330676293661) (lf 53330676293661)) (lf 33539064487963) (lf 6107619411) (lf 1144042963649282222))))) (node (node (node (node (node (lf 286725) (lf 2105521) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 1736849) (lf 88521357631641) (lf 88521357631641)) (lf 279256166205636650) (lf 12470404365078690807826)) (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (node (lf 100617059377319) (lf 105565330604086) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405471) (lf 51133398278171)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 126458467762266) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 102815008792731) (lf 15033475168) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945622) (lf 12175328513094859710530) (lf 57731273498665))) (node (node (node (lf 1597603) (lf 136354744402100) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1187964) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 423386749323591702)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 2066251531580122365960) (lf 119859250413626) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9371810785588483047582) (lf 1810525)) (node (node (lf 6715326495144419672198) (lf 3342675) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1433771) (lf 128658296356966) (lf 1433771) (lf 1433771)) (lf 56629748359235) (lf 4722803383716721328160)) (node (node (lf 4093911069) (lf 1187975) (lf 4093911069) (lf 4093911069)) (lf 35737953558569) (lf 630859) (lf 136904835915945))) (node (node (node (lf 1122439) (lf 17249067231) (lf 1122439) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 10201563160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 48934106505241)) (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123400) (lf 136352327729216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 123709890928797)) (node (node (lf 3246879176145877778452) (lf 3252619) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12953460905) (lf 127008023044291) (lf 6913040483)) (node (node (lf 1302559) (lf 14362001415) (lf 1302559) (lf 1302559)) (lf 94298575369917379513745432) (lf 6376005711) (lf 15772246187))) (node (node (node (lf 237573) (lf 141304358969537) (lf 237573) (lf 237573)) (node (lf 8412526040113757855876) (lf 139649252048936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211759) (lf 136904298930389)) (node (node (lf 86321931657363) (lf 3309867) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167055019) (lf 15302557796) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 52232909938719)) (node (node (lf 119307280490633) (lf 12080685108) (lf 119307280490633) (lf 119307280490633)) (lf 252230719546621972) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 14966579355) (lf 17046757502) (lf 14966579355) (lf 14966579355)) (lf 136901614280857) (lf 12396576851988690042896) (lf 1892559)))) (node (node (node (node (lf 286739) (lf 15638077617) (lf 286739) (lf 286739)) (node (lf 106113677893785) (lf 14630920282) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 14832804037)) (node (node (lf 647175) (lf 3178761) (lf 647175) (lf 647175)) (node (lf 127005338427555) (lf 119858981978166) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117047) (lf 423388948615217178)) (node (node (lf 84022336846697872777953286) (lf 3211591) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 120409073885339) (lf 15436128358) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 120410282221763) (lf 66527500738633))) (node (node (node (lf 172037) (lf 1153058409375531192) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 98966247473176) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 122610110881943)) (node (node (lf 139273) (lf 3178773) (lf 139273) (lf 139273)) (node (lf 3837174995301750308872) (lf 128655343566906) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738356260897) (lf 68725718605901)) (node (node (lf 7896026205551422750854) (lf 3277149) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 56630151012419) (lf 141302345490649)) (node (node (lf 6241624093) (lf 11275395112) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 6241755205) (lf 15638241449))) (node (node (node (lf 1122313) (lf 70927023841401) (lf 1122313) (lf 1122313)) (node (lf 125905424130211) (lf 102265856147496) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 66526426767385)) (node (node (lf 3422773267) (lf 3195173) (lf 3422773267) (lf 3422773267)) (node (lf 58827831894059) (lf 117661166649416) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 1826911)) (node (node (lf 88520954929301) (lf 1105925) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 14027448519) (lf 7181475885))) (node (node (node (lf 630813) (lf 17249018081) (lf 630813) (lf 630813)) (node (lf 30239724216359) (lf 109963242962996) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956063) (lf 136903762026649)) (node (node (lf 99516339658901) (lf 3309873) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944579064430763) (lf 1736828) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570650179) (lf 69825364418591)) (node (node (lf 7969822190145161576596) (lf 12483338298) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 128107668906181) (lf 56631493189671)) (node (node (lf 8191210140627843104918) (lf 11275477032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 14027448521) (lf 17114685671)))) (node (node (node (node (lf 1204357) (lf 679987) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 15302008932) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 52232775721031)) (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486285992611741450374) (lf 128655075131446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 118207768879251) (lf 3195211) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (lf 125908377247941) (lf 9371954918370892693662)) (node (node (lf 120409073868947) (lf 16644087928) (lf 120409073868947) (lf 120409073868947)) (lf 101167352037526) (lf 129206509461699) (lf 13282128667113555558440))) (node (node (node (lf 1220741) (lf 70377133539388) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 14228324376) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 118761685827734)) (node (node (lf 1187977) (lf 3162391) (lf 1187977) (lf 1187977)) (node (lf 128105521160359) (lf 109964048269376) (lf 128105521160359) (lf 128105521160359)) (lf 70922862469153) (lf 12839366271999406604316)) (node (node (lf 31337759301653) (lf 3318163) (lf 31337759301653) (lf 31337759301653)) (node (lf 11215908654132681342992) (lf 139654620758136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 98531217821735768159698950) (lf 123709890961569)) (node (node (lf 14832345243) (lf 12214919222) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 13758980293) (lf 15638012073))) (node (node (node (lf 79791760605864921497911300) (lf 70927023808577) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (lf 864795044787683484) (lf 119311441764505)) (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (node (lf 10994736881380318609451) (lf 126457259802696) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 88520954929289) (lf 1187845) (lf 88520954929289) (lf 88520954929289)) (lf 3691405331) (lf 44535120437257) (lf 7181459491)) (node (node (lf 6375596055) (lf 15436144742) (lf 6375596055) (lf 6375596055)) (lf 136902151184567) (lf 14966972619) (lf 8389435437))) (node (node (node (lf 1679505) (lf 1157564758855778496) (lf 1679505) (lf 1679505)) (node (lf 56628540137507) (lf 123157382692916) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 136903761928345)) (node (node (lf 7822122132367603810436) (lf 3211577) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 368683) (lf 125358687682646) (lf 368683) (lf 368683)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 1269787) (lf 13422862408) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 7969930299079227113608) (lf 57181517430822)) (node (node (lf 53330676293663) (lf 12215001142) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405299277976) (lf 15101206733) (lf 17114685615)))) (node (node (node (node (lf 1335431) (lf 2039989) (lf 1335431) (lf 1335431)) (node (lf 8265006124671490523280) (lf 15704662122) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103366643761306) (lf 47834326425623)) (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 100615985488019) (lf 3293521) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (lf 8412670172895966150788) (lf 53332690051105)) (node (node (lf 1946378261) (lf 17046741118) (lf 1946378261) (lf 1946378261)) (lf 35737953558581) (lf 1053955576194228418) (lf 16712016103))) (node (node (node (lf 73735) (lf 8590975038) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 125354526933016) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 53332287348809)) (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4722659249834531618848) (lf 123709890977949)) (node (node (lf 31337759301641) (lf 3195245) (lf 31337759301641) (lf 31337759301641)) (lf 12953460911) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 12684861589) (lf 12886007872) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 14832738501) (lf 7181459531))) (node (node (node (lf 7379454313395251101828) (lf 70926889394241) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6641602578041397330052) (lf 126455112319016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 136903762043081)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204227498147) (lf 139651399532616) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 69825498701903)) (node (node (lf 119309428007063) (lf 10201636888) (lf 119309428007063) (lf 119309428007063)) (lf 1482805) (lf 3837319128084159971336) (lf 6778560549)) (node (node (lf 12819112095) (lf 16644104312) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 1827023) (lf 2089195))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 88859811120685952352403462) (lf 136351522422836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96111964126363120197550110) (lf 9150593986187708924056)) (node (node (lf 30238247673875) (lf 3277119) (lf 30238247673875) (lf 30238247673875)) (node (lf 368677) (lf 14362312790) (lf 368677) (lf 368677)) (lf 55530505150531) (lf 123710025162911)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680279) (lf 8560262142083443753096) (lf 127558852591782)) (node (node (lf 53330676293657) (lf 12886089792) (lf 53330676293657) (lf 53330676293657)) (lf 34638576115755) (lf 5839151171) (lf 2105577))))) (node (node (node (node (node (lf 548869) (lf 1712305) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 14362001425) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205636634) (lf 14832836821)) (node (node (lf 385041) (lf 3293443) (lf 385041) (lf 385041)) (node (lf 127005338443943) (lf 109963377180726) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 52232909905947)) (node (node (lf 30238650327059) (lf 3227973) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685025453) (lf 128657491050586) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 120407194837147) (lf 15301640197) (lf 120407194837147) (lf 120407194837147)) (lf 252231819058266134) (lf 12175328519692063703115) (lf 66527500755017))) (node (node (node (lf 873787397950718084) (lf 2039929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 17046683665) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 396364601467912214)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 3837174995301750325284) (lf 123157785346106) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371806279240076607646) (lf 53332555817037)) (node (node (lf 7895918115861830975622) (lf 3178845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 4722803383716452892704)) (node (node (lf 6241394717) (lf 10200743943) (lf 6241394717) (lf 6241394717)) (lf 35737953558553) (lf 5436448837) (lf 128108608430249))) (node (node (node (lf 1237127) (lf 17114587327) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 139648178307096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 66526426882073)) (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 12885917760) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 1008927827197264028)) (node (node (lf 3246879172297385738248) (lf 3187075) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 7084346957107568115856) (lf 127008023109831) (lf 7181475939)) (node (node (lf 2214846487) (lf 14362402902) (lf 2214846487) (lf 2214846487)) (lf 94300641436780481776779288) (lf 6375989323) (lf 15772237994))) (node (node (node (lf 368645) (lf 17249067233) (lf 368645) (lf 368645)) (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 123709622493337)) (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167022243) (lf 15436775526) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 101715631349897) (lf 12214255621) (lf 101715631349897) (lf 101715631349897)) (lf 270245118056103956) (lf 128107668906183) (lf 127558718357668)) (node (node (lf 12819095703) (lf 10200743953) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 12396644407632502292496) (lf 1892527)))) (node (node (node (node (lf 548883) (lf 140753059315888) (lf 548883) (lf 548883)) (node (lf 123705863938201) (lf 15033171985) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559963) (lf 14832803989)) (node (node (lf 385055) (lf 3211529) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117039) (lf 414381199000682522)) (node (node (lf 84023517546408279781031942) (lf 3227975) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719399) (lf 125359358771296) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 140202699579551)) (node (node (lf 102815008776339) (lf 15704342533) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 129206375243971) (lf 66527500738601))) (node (node (node (lf 303109) (lf 8658067549) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 100065759117336) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 122609976533143)) (node (node (lf 270353) (lf 3195157) (lf 270353) (lf 270353)) (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (lf 35738356228129) (lf 68725718605853)) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 15704490090) (lf 35737416622121) (lf 35737416622121)) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 10805813403) (lf 12080021511) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 630853) (lf 128108474212521))) (node (node (node (lf 40134926082057) (lf 70927023841377) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499043) (lf 105564391079976) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 123709622509781)) (node (node (lf 5570256915) (lf 3227941) (lf 5570256915) (lf 5570256915)) (node (lf 58827831861283) (lf 119860189937736) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 53332690034775)) (node (node (lf 84122774184073) (lf 1089543) (lf 84122774184073) (lf 84122774184073)) (lf 3557187603) (lf 1646665) (lf 6913024067)) (node (node (lf 4228112411) (lf 15301640199) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 14966989007) (lf 8389484621))) (node (node (node (lf 9887797121271134814212) (lf 17249018049) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628003282983) (lf 14228553780) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 136904298930377)) (node (node (lf 117108525703317) (lf 3195187) (lf 117108525703317) (lf 117108525703317)) (node (lf 1053944579064422562) (lf 17047388286) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 3615931174303144902723) (lf 105784551419033653416149022)) (node (node (lf 7969822186296669536392) (lf 12885426181) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058197) (lf 128107668971721) (lf 57181517660230)) (node (node (lf 1318945) (lf 12080021521) (lf 1318945) (lf 1318945)) (lf 9150449853405433594024) (lf 15101206735) (lf 15772475599)))) (node (node (node (node (lf 1335429) (lf 6577340466) (lf 1335429) (lf 1335429)) (node (lf 8264866511433774596240) (lf 15435874321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466222637226) (lf 48934106488855)) (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 8486322024707362447494) (lf 136351656640566) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 100615985504407) (lf 3342667) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 15033401440) (lf 4228243495) (lf 4228243495)) (lf 7822338331541218279556) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 1015813) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 129207314800843) (lf 15638257893))) (node (node (node (lf 1351813) (lf 2089087) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 117657945423896) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 999917878962077846)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 128104447402121) (lf 14228652096) (lf 128104447402121) (lf 128104447402121)) (lf 4722659250934311747632) (lf 12839492374438441746460)) (node (node (lf 18143619768329) (lf 3342687) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783085) (lf 17046683772) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 123709622460577)) (node (node (lf 10805813397) (lf 12482723847) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 14832738507) (lf 136904835670185))) (node (node (node (lf 110512261243017) (lf 70927023611969) (lf 110512261243017) (lf 110512261243017)) (node (lf 125905692598437) (lf 119858042454056) (lf 125905692598437) (lf 125905692598437)) (lf 851282596235411612) (lf 123709622509769)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 128656283091016) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 53332690001999)) (node (node (lf 101715631349911) (lf 1089553) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 3837319128084159971396) (lf 1876069)) (node (node (lf 6375858207) (lf 15704342535) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 1695947) (lf 1639368545190641708))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 56628540203047) (lf 125356405981236) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 8265118743802991411352)) (node (node (lf 7822230220957683957892) (lf 3277113) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 32437539397651) (lf 1736709) (lf 32437539397651) (lf 32437539397651)) (lf 34638441930791) (lf 8560226109437932765320) (lf 56631426072614)) (node (node (lf 35736342732825) (lf 12482723857) (lf 35736342732825) (lf 35736342732825)) (lf 1531963) (lf 15101206729) (lf 17114652879)))) (node (node (node (node (lf 1597575) (lf 1876181) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 16643981329) (lf 1335331) (lf 1335331)) (lf 104466155389082) (lf 52232641372183)) (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 31338833174565) (lf 109963645616186) (lf 31338833174565) (lf 31338833174565)) (lf 140200551833759) (lf 122060556427418)) (node (node (lf 118208171532435) (lf 3342673) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450159) (lf 136354743648356) (lf 1450159) (lf 1450159)) (lf 8412670172896167501956) (lf 53332689952801)) (node (node (lf 4093878299) (lf 139271) (lf 4093878299) (lf 4093878299)) (lf 31339772813353) (lf 1053962173398212802) (lf 15638257865))) (node (node (node (lf 188423) (lf 70377267773502) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 126454038577176) (lf 55528357437477) (lf 55528357437477)) (lf 95507501207548606221221916) (lf 66526963769431)) (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 121510733455565)) (node (node (lf 48932092846103) (lf 3309933) (lf 48932092846103) (lf 48932092846103)) (lf 106114751766697) (lf 127007486189767) (lf 9445746397716005126304)) (node (node (lf 14832345237) (lf 13422878792) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 990906280989769924) (lf 7181459499))) (node (node (node (lf 237585) (lf 70926620958785) (lf 237585) (lf 237585)) (node (lf 8412490009117514285188) (lf 128654135607336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244527) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 3195179) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167038635) (lf 14363033686) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 69825498701855)) (node (node (lf 88520954912905) (lf 11274616837) (lf 88520954912905) (lf 88520954912905)) (lf 2213861519564692815892) (lf 3837319128084159954952) (lf 468429893160960036)) (node (node (lf 14966595743) (lf 1015815) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 1712209) (lf 1925327))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 96218610196643) (lf 12080611380) (lf 96218610196643) (lf 96218610196643)) (lf 96114251527134608856825886) (lf 1794139)) (node (node (lf 47830433718291) (lf 3309887) (lf 47830433718291) (lf 47830433718291)) (node (lf 499757) (lf 139652339056726) (lf 499757) (lf 499757)) (lf 55530505183301) (lf 140202833862863)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 30239992635415) (lf 1663051) (lf 1908841)) (node (node (lf 87045020344130017658339344) (lf 13422362641) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576115739) (lf 5839151123) (lf 1908945))))) (node (node (node (node (node (lf 155655) (lf 17248886993) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 14362484822) (lf 123705863954585) (lf 123705863954585)) (lf 270248416591036442) (lf 121510599237781)) (node (node (lf 647185) (lf 3326211) (lf 647185) (lf 647185)) (node (lf 127005875314855) (lf 14228570166) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372719) (lf 423388948615282762)) (node (node (lf 47832446984211) (lf 3260741) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992677) (lf 136354072559706) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 102814874558611) (lf 15301910628) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913847318) (lf 120410416455883) (lf 66527500754985))) (node (node (node (lf 1089541) (lf 70926620893241) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 17046839422) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 423386749323493398)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3837174991453258285064) (lf 125356808634426) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1581121) (lf 68725987057755)) (node (node (lf 7896026202252887867526) (lf 3195229) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1433767) (lf 15436054630) (lf 1433767) (lf 1433767)) (lf 56630151028807) (lf 4722803382616941264928)) (node (node (lf 4093878293) (lf 10201653272) (lf 4093878293) (lf 4093878293)) (lf 66524816023607) (lf 6241787981) (lf 16712016101))) (node (node (node (lf 1368199) (lf 140754602934462) (lf 1368199) (lf 1368199)) (node (lf 95119098552483) (lf 98967321215016) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 66526963769417)) (node (node (lf 3422740499) (lf 3277089) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 995415378645057692)) (node (node (lf 3246879176145877778440) (lf 3219847) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3691421747) (lf 7896134315035445444742) (lf 6778806339)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 106115288719541) (lf 6375989319) (lf 8389484645))) (node (node (node (lf 630789) (lf 17249067201) (lf 630789) (lf 630789)) (node (lf 30239321546787) (lf 102266661453876) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 136903762026697)) (node (node (lf 117108257235091) (lf 3211569) (lf 117108257235091) (lf 117108257235091)) (node (lf 837765199746654370) (lf 15705210986) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 6789122479188201341064) (lf 12214902838) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524872212) (lf 128106595147913) (lf 1892455)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 114912858317001) (lf 2089167)))) (node (node (node (node (lf 548899) (lf 811091) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 15033573472) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 990910679573102740)) (node (node (lf 647199) (lf 3260681) (lf 647199) (lf 647199)) (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117023) (lf 423388398255423514)) (node (node (lf 87421443301523) (lf 3342663) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 15704563818) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168998) (lf 129207314784459) (lf 57731139051561))) (node (node (node (lf 565253) (lf 8658067517) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 102264782405656) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 122060287959238)) (node (node (lf 401425) (lf 3227925) (lf 401425) (lf 401425)) (node (lf 101716168335525) (lf 12483264570) (lf 101716168335525) (lf 101716168335525)) (lf 35738356162593) (lf 68725987057741)) (node (node (lf 18143619768341) (lf 3277151) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 139653681234026) (lf 35737416605737) (lf 35737416605737)) (lf 56630687948871) (lf 141302345490593)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 761933) (lf 16712016073))) (node (node (node (lf 79790579942186610048679940) (lf 70927023841345) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692565667) (lf 109962437656616) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 119311441764553)) (node (node (lf 3025491222364862709779) (lf 3309861) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 10994520702001000833058) (lf 123158724870216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 101715094462613) (lf 1106053) (lf 101715094462613) (lf 101715094462613)) (lf 3959873587) (lf 40136939708425) (lf 6913024035)) (node (node (lf 6375596059) (lf 15301927012) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 1712335) (lf 8389484589))) (node (node (node (lf 1286289) (lf 141303956119745) (lf 1286289) (lf 1286289)) (node (lf 56628540153895) (lf 117659824472116) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 123709622395033)) (node (node (lf 117110136316053) (lf 3309875) (lf 117110136316053) (lf 117110136316053)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 7969822190145161576584) (lf 12885991488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148056213) (lf 128107132035209) (lf 57181517660198)) (node (node (lf 35736342749209) (lf 12080783412) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594008) (lf 123709085556937) (lf 15772475567)))) (node (node (node (node (lf 1597573) (lf 2040037) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 15436226662) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466222637210) (lf 52232641470535)) (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 8486322024707295297670) (lf 12214829110) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 118208171548823) (lf 3178833) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702699) (lf 139653010145376) (lf 11879702699) (lf 11879702699)) (lf 8412634141899923931268) (lf 1843297)) (node (node (lf 981871590655615122) (lf 1089660) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 129207314768067) (lf 128108608659657))) (node (node (node (lf 1613957) (lf 70927023595583) (lf 1613957) (lf 1613957)) (node (lf 55528088969251) (lf 119856968712216) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311901) (lf 122060220711062)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 101716705222821) (lf 117660629778496) (lf 101716705222821) (lf 101716705222821)) (lf 4722659250934311747616) (lf 123709890978005)) (node (node (lf 31338296188951) (lf 3178857) (lf 31338296188951) (lf 31338296188951)) (lf 106114751783081) (lf 118210990497987) (lf 9445746397716005191888)) (node (node (lf 12684894365) (lf 12483354682) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 14027432133) (lf 9150634525732254580904))) (node (node (node (lf 6198790635083801870468) (lf 70926889590881) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229469349) (lf 123156577386536) (lf 125906229469349) (lf 125906229469349)) (lf 864795044384964764) (lf 136904298930391)) (node (node (lf 84672462880915) (lf 3260711) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204361732267) (lf 136352864600136) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 69825498701911)) (node (node (lf 119307817394327) (lf 1187973) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 3246987285079943315464) (lf 7047258211)) (node (node (lf 10805829787) (lf 15704580202) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 14966972615) (lf 1639378441197944876))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 88858040197222780681601030) (lf 126455917625396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 9150562459341049888920)) (node (node (lf 7822230220957885309060) (lf 3277117) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 401453) (lf 128657222615126) (lf 401453) (lf 401453)) (lf 1613893) (lf 123710025162959)) (node (node (lf 50031738724379) (lf 1736837) (lf 50031738724379) (lf 50031738724379)) (lf 34638441930775) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 53328528777241) (lf 12483436602) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399003) (lf 8265082710607389065360) (lf 17114652847)))) (node (node (node (node (lf 1335443) (lf 1876149) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 16644186232) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 423386749323591750)) (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 22542605918217) (lf 14228602938) (lf 22542605918217) (lf 22542605918217)) (lf 7084410014100092207262) (lf 120960977551514)) (node (node (lf 118209782145171) (lf 3227987) (lf 118209782145171) (lf 118209782145171)) (node (lf 11745452199) (lf 15301836900) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 4722803383716721393744)) (node (node (lf 6241361947) (lf 1187847) (lf 6241361947) (lf 6241361947)) (lf 31339772813337) (lf 1679437) (lf 15638257833))) (node (node (node (lf 319495) (lf 70377267773502) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 128653061865496) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919622172) (lf 53332287348761)) (node (node (lf 1812111379) (lf 3244315) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 121510733455517)) (node (node (lf 18143619751945) (lf 3342701) (lf 18143619751945) (lf 18143619751945)) (lf 11879686313) (lf 127008023060679) (lf 9445746397715736690848)) (node (node (lf 14832607389) (lf 1736711) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 1695823) (lf 7181262891))) (node (node (node (lf 368657) (lf 17249067257) (lf 368657) (lf 368657)) (node (lf 8412526037914533249156) (lf 136350717116456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244511) (lf 136903762043033)) (node (node (lf 10182728842672787832836) (lf 3244331) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816082649251) (lf 14631469146) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 119307817394325) (lf 11275378728) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986916) (lf 114912455614661) (lf 15638241477)) (node (node (lf 10671579287) (lf 1106044) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 53331750412361) (lf 1925295))) (node (node (node (lf 1679533) (lf 3252619) (lf 1679533) (lf 1679533)) (node (lf 100616656707747) (lf 139650057355316) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 52233044189259)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 11953832472922519257092) (lf 140202833862815)) (node (node (lf 10404368998033204142098) (lf 14630821978) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 50033081278531) (lf 66527500755045)) (node (node (lf 87046200935750735069642768) (lf 13422960712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576050203) (lf 6107586627) (lf 1908913))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e40318001129204e45e0c965021a22d443d88bd02fa2f445cdc3c9072504e60328139026e03e41be8b9a976f26145d1898897672f344b04bad86c625825cfc95312961be45c0841d03d60c8c053425787b6095c15e4b9b92f20994016802b17362e7c4c4836312c22ea65d18ba5903e26125d1c74311a92e7e0178029176625c45db85589737257401780290f3e26243d989710ab21dac46a87ab1309235e1a182bc91ab00bc016875c916f1c0c31b44b18d4e20ca048c5270ed9019609c8137039603e403284b10206259404888b71321234640c8974916f09945e9896907260e5c1e98459092a25b4441c999107621fe42789948a6711641cb409192ca1df4132895312961e1c3c8898912e21dec29e87e10fca029c4cc80910a660c541cb848912da1b7e429883a8a6725440018949012609ec45184b392862352048c787131209943f0899900c6000c000894901221ba413d88d310f622f40bf85f9178112c60328265026e072c07c8063000225244bc84b1132212cc4b2810d174a22d44b0887b117a2f3c0be44b384ca12c44c8826f173e2622258c78717522622033c3ff072d019609b802d00520aac299810312ca04e40f681cb02e603e44a9894b00c62544001800112920c34033896902fa22f443d88a1116a234c049827b0b7e01945dc8b9b03f625f44c6898107fe107417180a70dea07aa1ffc9531296124c24880a680cf0c34299810312ca0ffc096894b12a6009c14c80570272072c07c806700c62544017802d005200044a486df0126227c450887710f6230c48b84b3117a05fc43f84af096207ec20189810bca20442ae875d12e225d44c285f50cc22f2243fc26500c625444b682010d9a20e443f89988dbf072c36f8065095e12c420188111785019618681cb00ca018c4a88001177205fc45d887711ca0cca36fc30d00c6000c0008949131209ec46888d310ee21ec25988bd02fe1b7c41c8bac90ff122c1cb453387fe04e409b81cb00c600044a48533021a22cc45a88b7117221dc43d887f110622f445188d7174605f25e9cba517a325845e7c349179b00b40158362979725c45e2c53f175d2e8e4bc8951005a00a44a48bc504da024c15588e5173a25c45d184af025a252c4a980270532015c017802d096207ec2018981102219542fa875d130a25d45e4c7a9178f14442bd4bc5805a00a4001894904f60c341554bbf932200b40158ba786c62e82299c0f9039604e4135826f131225e45d989710a6600164a8802f005200144a48ba68a6704e45ce43ff87fe2efc29987830f0e261440b89908a6704dc2994bc38a5e1db25dfc3ff03960c441328139026e018c4a88003000225244c48bbf04f6234c46a88d710f621fc44188bd114622e40bf8093021a1b7c2fc853317831df43bd851f0c3d2efe4c48265026e040c4bc8533175226445cfcb9f12e21e3c40b8984976b1bec39f4ba98efa1e445cbc97111c314fc3bd4533805a00a41554401928624321ffc1cb06222e5c20083ff027203e4032806312a2000c000894911c205fc2998bb512f217e45d48bb90126228443d88dd05a22ef63a58814977714a42ac4bb98bf21b7c297861e97532594188826512a2000c4a4827b11a2235443b887f1146024c2df86df17512ede28f877a9753254c4a584b3072e20f45d44bb592ca0c4413280f912a200044a48611021a22cc45b887710fe228c04985bf12a6252c259839710762ea64cc849d0936029a299c063039600041888b9711c205fc15083ff027203e44a8802f005200144a4810304de25e44c48ba90126228c43f890d0a6615644b88bb38a7e2ec64ba8baf8c9e18ca5d4c10304de0a8409c80f917522e744b84ba992f2262429f8ba910822eb63f08998975721a432a86f90e7d2ea636586cf0c6a19544c04ba78126228c43f890d0a6615625d0c81b12c12e76017802917412386150831100ca25440018949117622f4460887710f6220c45088b511a6238404982d1173a2e6a5d2c3cd07252e76150813901f200bc014810304de25e44c48b9d174225c25cec8e50a7e2e745d1c06512a20cca259c8e500ca2544259833286bb00b4015835c974315642e0855c973f14fc3d0877a973b07ec259898116b219544cc86f90c692e6e00180011292043413d852f17331d2c3b64b9780ca018c001800102fa0b3c460894111c12e561a4842906bd2e4e1a3839d06c52e2e2ec8b8a97230ca45c7c7e3014d2e36425883a97170ca40534b898316064c0c88b89004a0b6416f80810b0e029a5c4c18b0322162c2c8808105aa029a5c3c59705ca00925c2c7450f812e0e137876e9703126424b80a696ff04240838b4e96fb060c20b4b7b81b20d8a5bcc1b3082d2dde0c9869c96eb040c1c14b7384de0e025b8c7090e0e029a5b7c5d50f892db63f987f1014d2dae4508b6980da21ec44a4b6790ea00425b2c5970f892d8e008806d10ea25144494b619222251448b4b5f8b2a2d76383869896b7110420b4b5988e220ea5abc53f0c5d2d5629a8b538b2213d25a8c4110d392d3e1398275169b00440498879128e22825a5c87b169322840494b478506029c05980b513ce2d161ea816e96870a1c3bd4b4187662a0a59fcb3f15e2191c5654b3f8c7a19045674b3d96762a0c1d98a6496770e841d38a6896732bcc31e8b0c966f2ba456e863d15c1) (q (ReplayFast.packedGroup 6 0xe421fbc495082d0dde36b883c827b191460d40e980ca03e40748377027a0fdc43dcb9f07720efc4b0896d17e2122c4cc8c1d10750ff62ab897087ef11645d08ba6827b0ddc0008063039625240748373021a22d443d88bd02fa25e407c802d027a303c4cc8bed08b20ff41fb8b4b072225b41e3888297db18e431886cb181e2fb25d0c399072121fe132839686ef2644074897900ca03e41bb8b9f073221fc328897490ff254c4a586310c660e4c1c881e90bae0dee19280a686ef018c0e58001129203a41b9810d116a21ec45e817d027a3002074c97900ca072c07c802b0052259443f896d17420ddc1bd88d1132203a40a44bad90a2104e36d883881d311640b9806312a200044a486490c96303c4ba898112e2266423b847112d205f445e887b1142024c2df863912a6252c016802b175e18c429b86fb014e2eb44a580270882104c16f802501d2035a610c6cb1071307e3778630981317d43d9880c9743019460480f9027a2e844c88c1f181e266260fc639174226445f7cbef183b212c4ca4c11875a0522604cb9f073e0eb4608896090ff25e407c8c0910fe2d2c4cc8c0f183723444c8487f92ca25e41d2887f1332303c60d487f8c7221fc5f74c1b9742264260cc53f0c69305e4108960982b0d3c1c048bb928a22ea609c6cb10792fbe5f7883c9823206c4c84c0f8c9230364ba8beb130130264b283a5174f01945cfc02b00520522263c7030d3912be38580a686fb1be44234137928e22f2032c1cb01f204dc032837d020612bc4b6896503da2e9c4c084c708b2122c4cc86d7132a213441e44c792da2594016802b0052131c5f8896106ce107c26a84d7079e0cac5e044c792ca25b40b98b9f12d20e442638416974f25b44b2806312a2000438b8201118621dc45d817d02fe2e9c24589990dc23024600cc0113213026245899908b22654425883c97ff1b8441e4ba792da25945cfc02d00562fc45ff44af86fa040c4b28065026e03e45d384af09562e7a5e0c2a312b92e7e22c802d005600a41b382a3173e25825d3c137005a00ac5d38991132a206c6048960974f2e9c1be810312ca254c4a58bc11332126c24e87e7014d301e3a5876e974f0df407c8137020625940fd8981174e2664016802b17822644603896118172654604c43306cd301e1e6839097830df40b98bc112e92f762118832974f21944a9894b108e1bf437f80a7064e0e5a5cfcb9f12b92db638085950d4111b65f5897486fb0df422c80f908da2db44b68ba712ca0f4c1c84ba7826e00b4015837b174d2db64bc80f903f626045a58bdd13312d2e0e5806300022524230846702fa043445e8947116911b61be897908da26244c8845903da05cc07c895312961f943f187e1014e26640f586cb0df620e4428898088db264422c8065026e072c07c8b4b12da2f8c4ae846d12ca0f3c1c8446d826e01944c88be312ba03e40e58b4b06f600b40158bad12da11640b983db08da2db44cc8471180d2db622c81ed02e62db44be8c0307ee301e5ad896896db254c4a587030d3a1a8431b81eb09e616d42e88b6d0b35300e1ed81ed180630161a184d898072124258899488db25b422c81ed02e6254c4a5806312a200044a489810402230c43b889f117605f4238846d1332024c37c88690b7e07ac26c8337014d2d2e22c81ed005a00ac01484af03f612ac4c08367054625844ae8b4b12ca2e7e1e48390969705cc031895100022524233845b08c626644b4817d173e22f42df8b4a86fb0df44c881370396018c00089491742043445a887b117a05f4600c02d0056206c5ffc96106920d8a5fec98917f70a1c1c94bf98df618c25d0cba117ef00b40158be9868e0d8a5f2c48516b52f7632b8be886fb25e40328137039603e4031800112922f744b2810d116622d443b887b118622f40be8be506fa26225fac8510da220f25f9c1fb10a6260441e864d17df1b2c318437d86fa2fbc4ae4bf1878e0e425f7cbe10f2225c429f86370fc21b2c5f6c84113310df61438b9b12c20d241be4beb8c9a2fa637c863086fb00b4015828706f92f964bc8be517cf2f8c4ae4be580c625445eb896d04020f3c5f2899909160e425f2c85110752f8e3c38be1805a00a41534bdf8e0a18da5eec381068e2f6e4b08bd9904225d25ebc1fb06ba260246acba50efe23525e9c77f17490d764ba864d17a618c212bc34309b504e64a9894b02721c2c38680a682731de431b4065826e072c07c80650272040c1ae825691070d7c4b0425781f2019409c810312ca257412b826517360e5c1c98961079e0d244b68969092a220a12bc13700ca04e4081896512ba099407c825697a30f5c1c9438d8b2e1a821aec96512ba099403180030002252422c831504ee234c43d88bd02fa0ff41fb835d12c20f241c64bc183f6214c4c0883d0d961b844be8bbf8d6e1a721becb9b1759095e5e68b9b12c104e6032895d04ca04dc0e580f900c600044a48bc1027225e4032813706fa0dfc12b8bbe97930f9c5cbc3430585095e3be895d04ca2f244c48bd112da095c4c2878b172d095e3be802d0056095a5e8c9890fc22f425e4c77d04ca00b4015877f0f0a26144b88bc912da095e1a1825717592f562fa887110192f260f681fb130219542fa8bc90e7e2f4e37c8bd18dbe26625e4c84910ca20ec4cc413980ca257413281370396) (ReplayFast.packedGroup 6 0x44ac80f900aa305c4b08b9d02de306c1038bdb131230e461ec953129614f40538285063a0b0a151cc1b0766129c4a9821717ee028c1518964973b00045ce8958987317d42bc4bdb8bea2eea36fcc1712c200044ac8055183603e44a9894b0cba30e40b786330c6214ec0ee80a70dbe25b45ed88b387422fda36fc95301f200044ac865d00aa30e40b7816d036a18c40ee8c1b094e085c37c899911661b7a61dc327058530e60008959182e25845cec02d00560e645ce4c37863a203260bc00112b2305c613c66912e9305e000895907c2015407c8c16984b1b2c4a9894b040a08444c086d713322e2c4234c1782da03bc4ba4c0d8f5a1e945db4c0384922fce13e82c08e5f1cbc4ba4be78a7618ca5e5c27f07252e4660d80f912a6252c3c28989050e0e542448b90974b18cc4b8851f17e625c43c58ba491ab1e145f9472f800a306c5e5872f000a0e6460d800112b203e446a897917ce19a44b8882112c20e8449a8bf997fa25925f9c02f005215625f3cc1b11aa25e43978005073203e44108961074225945f3897117df24d45fe4be7800a306c4108be712c1235660b80f90002256432986330a3e1cbc60d802f00522fbc4b885590f1623525f7c00518362f9e1d08965076625b41cc800112b203e402a816f09820e42397c72f12e92f8e37b853b0c691cbe31c8005183600044ac872f12f218f4320898112e22f8402a8bca97c30e6460d800112b203e40b7816d042203bc4b683b312c11cbe0028c1b0e5e2f2e4ae83b7182d1cbe07c86390c6618c42eb80050732306c000895912a6252c5e5872f0df605ac05380ef12c20ecc1d0896d17b725945ebc487168e0e525e5c0f90c7218cc31885d7000a0e6460d800112b2254c4a580271302191c4b8853700aa05bc0b681b503ba03bc0738217014e258401284c104fa0e841ca8964800b2f2c5ec896117ee259407c802d00560d9c5e78969110600144b64bd38c6618c42eb82a381f20a8a5e5cbd912c22fdc4b2800112b200b401583d11783302c4b64bbb8efa1dfc2bd851113092ea607c802d005600a41b18bcf054e0d1c4b4826512ca0e5c22c8495107a26625cec3d51859019e60d80f9005a00ac014835d06c62f3c153834712d209940338964929311c41bb48bd917a263249ac02f00521e145dd48d188ce20ea459c459184d0ffe36b806285472f3c4b483ff0721019621984b080c7119c41e400181f223444c880010206259403283c1077225744b08063173504f6049847b114a250447d40658002040c4b288d1132204f407c806512da22cc4cc848b17e22584016802b00520d9c0a4841f03da0e441cb83cf04ca2574151832b10ce135a459cc1d12da25d44598961179e25a4441847f079e0e5c4ae826517c21e3446ac81d130922ce4b68bf110f7116441d43fd8a521db2032c02d0056302c5ed400588662652000c0f9027a23444c88979000200144b2806512da0ee45e78969110611fc1e7839712ea2574132835d17c101961dc802d005600a41b3814909562f5a002c8d113220ee45fb400191a22644002896500ca25b407c8961078e0e4c00083c112ba018e143898917a62ea2000c8d1132200144b2806512da03e44b08bf10916266460e800512ca01944b680f912c225e45f8848b1332116409e806312a200ac0148001129220f40a481d307fa043410088b3128a230a1aec7870f222f2a032c8d113220efc4bc813d01f200ac014835d11a226441df8961000a25944bc813d01f200ac014885300c90d764cc814903f63032032c14900ca26241ae897488db170c41c435d83f626045f9864d08b218c41cb86f717f1019641d8459072e0e4413283c917cd001607c813d11a226444b080ff08da019449a899912f20014606413987b63012002c02900560eb44bc835d12da05240f6812d12ea00145f188d512ba11641ed84d5083e300c43d400592f207b44a9894b004e26245e28971000a01644ae83db06861e7c26c82c3091a04e2002c791173a2f84135800491ab07b41d68be311aa257412b841f088210144b4493591a226444b0846d183a24d212bc3db04ad24d6014802b11a226441d6813d12f203e41ae896d029207b449a883d07fa26044ba864d17dd24d6016802908b20dfc23889690882135c26a832b07b62f021aec3ad12f200ac014835d133205240fd89810df2211c22c8bd686bb00a401583ad029207ec4c0897908ce0d72236c97908da24d25e5cbcb131124d64b6893510ce266246ac81111a92f8e1378be2926b25b46128029005623444c883ad027a21240a480f907fa20e238ec3db068613421fec02f00521b2c38e89750c6218dc327851f07f911b6468813d01f211b2454c9351113024c44488a888db00a40158991075a05240fd898112f211b44cc846717e625d261ac429080930ce41e861d0ab130c622c8390985f064c3504c2d97d22592615cbf712c930a62778548984f119c1c88964981f1b2c31b413d827a303a611c1930839303e4bc863901f223444c88c0f133230746114c2590e22602611c97901f230843184bf992a6252c1478bf9014d300621984b690f7211c381897c81d314fc319406580ca03e4074810312ca04f4468899110f611645cf83b9077e25845f8896c97db122c5f84ba78e8620525d0c7430ed92d2e3a18770917b1f1c4c2488388fe))) (q (ReplayFast.packedGroup 6 0x2f1c40e8605142618bc3a18ca78a3e1db25d8c0b9016e20343ec87951761329640e8c851425328e3a58b82994321c44fd4c9f868e0e841c14c9d8fb22f4a64dc0f90c6d326663e8c978d6e280a64ac02101aa30f2649c7e1142d2f1e3bf8785142627fc3278bc6992309945b84bd797ae284a647c3e509a132360918c8b81aa105a63ec06f00e631f43634c8990a220e2643cc6d0c6132163e38c838fb2286a63ecc5b017231f405a806f00e61b1439f8a230d4620844f7884910e22f844fd4c81903a1b1a633c04d054d2f1e3be8785178d313e6338c4f13e52f1e4ff80b901662f1a63fc461107531f63028a0298f70dfc3b94c799146024a63bc5290c4931d63d4880c98df00840c98c3c98db03e41c14c638bf2311262dcc6314061a8c62d885f10ce287c51189fb10422eec4f74c5b98c6316c5038a23017202dc3f087db18da285c50d880d0efa1db42948c6e98e71f6c50d4c71845e0ba2637c7c713fe1ea45094c6d8fc21f6c50b874b1435309e3a18c2698d7206450f4c6988b2107c2684c67816a02cc1cc83a1075a27bc4f3865301de05c2632c4591079316e62d8c639446317c50f8a2718c3212c6104c5f9032280a62ec34706bd316e03780730df21c0c3624c5982322e42625c6491895315e300881498ab08fc3ae4c53847e0d7a628c11907a205ba627c0b501660e641dc89e7189b04640b74c4b83f61c82624c23f06c5311e11f8366988b040c3114c438d461cf2620c6f30e790ffe42a83fe987f0a343bd4c3d8b361a82619c6d7107130b62948770985717ec5b34c2784de1dc2612c1f501ba050a43cc94710f12dae5b58092983b0be417a84ba982f040c1c24c0d8f82168c2c04c0b8f8e288a5fec0dd06c12fe621084b697ef09943b74bef87660d24210835e97db0a1c1cb4877802221d43e488771127224c0364bd394362f4c5114be1886620ca5edc41f10652f66214883297632ec450d4bd7903a280a5e9ca03103a2ec25b3c87716cd2f06294861e977710cc42c883297631f1c5094911928a2442229c4f10b66146a228c45300f611425d4c7430e8a2c943ec8b2a974b17cc4064b9d879e2e3e14382c296e30f3c1c74971908e123c5c5493584122d1a46ac54311aa18dc3f287e30242029a46ac0230a861dec3f282908f1f16ec28d472f876a1b7e02681488bd317a4569878f14b517a63c08783149d0d760ec81e509ad0a8e245884680cf0f94108816e800b306c07c82a312ba2e3c4b6800507560edc4b2896117da266460e80f9171e25b460d82a312ba00141db8961075625945f6899917e211641ae806712f200bc01485e912e21e4461945e981f22e3c4b68c1b0546257400283b712c20eac4b28bed1332254c4a58bf1090e1224053845900ce25e4397800112b220f436f86cb130208442f488278cde1cfa1aecb8f12da00044ac83dd00ce25e460d80f90c7a25d44c0821116e1019e1ae897118360a8c4ae8791173a2e3c4b682a3183600044ac80f912a6252c016802b004e18e446a882700ce25c402d864712ea2604410821112c205bc1e88c2c80cf25d460d88d5104e019a46ac639171e25b4151895d183600044ac80f912a6252c013835d12e2016c3c8864712ea26041088be10c6205bc36583dd175225821aecb8f12da0a8c4ae8c1b01f2254c4a5835d07560edc4b2896117e2122424380a70a762ec21aec97500cf0d74151895d0002256407c8bc5175e262429d88d500ce25944b083cb12692e76000895901f200bc01485590a3e25d45c8c6530c652e3e151895d18362f644b083bd005a00ac6054b478fca2e3a49ac2a312ba306c3c382a312ba03e4016802911aa25941c98265054d2356151895d005a00a413782a686bb0a8c4ae8c1b01f20d744ba42a3983603e4151897111aa25e45a3839917b225841d0896517fa306c320893496e303bc332816a968f2f644b08bf712ca00044ac83d518360a8c4b888d512f2190407c8bee91ab00044ac88d50ca625d246acc1b000203e44a9894b11aa2f644b08b4716e20ecc1d0896d12ca18cc31885d70df62f5c0534b71968e2f644b080f917ee2f4c4b248d598362dc44b08981054625c43238b4701f200bc01486330a3e23541d983a112da25945c8855891ab306c15189710c8e2d1c28f8c1b054625c407c8bf711aa2fe25b8c981054625c460d864701f22e925a3c00112b20e641f083d518562582151c00112b2309c15146df88b2122c1bb8998854725d4000895900aa03e460b8961173a05bc016802b05462f841088bc085472d1c60680f9182e25845ce800112b201540b680e7183605bc0da82a312da2f6c1d0896516e2141436f857696e3252c0138bba8dbf305c4b08c1b0dbe25e43978b9d168e260431e800112b2015407c816f02da06d4151896d17b60e844b2820503da254c4a58c3d184a262461f88511332122c4238b71072930fe5d18725130a17745e34bdb81f230fa5a3c00112b203e402a8c1712c22e740b680e71836252c013877d18820e844b28b470aee14145ddcbcb00492d1e60b8961183631041d089650002256402a80f9173a05bc0b681b517b60a8c4b682050efa252c61e89891776172c1a18b4705853106000895900aa03e460b8961173a05bc0b681b517b60a8c4b68c3f97ee25944418bcf979e25a25b8c5d9064e2dc43874bdb8efa) (q (ReplayFast.packedGroup 6 0x2b74433887115da2b8441d883908ee11e436586db0126228c4a1890d1a062b9429f863701f23462681c7430eda2054274853099df01b427f8897120b250c4824c3b861e0c341c044cb86862e1c5438c3b103e29b46778a33073e132c3d68d0309a6136420f81ed1a3a346c40b8ae89a37191468d4cff883e1052677cd0300aa2e1c5438c3b103e29b41a387ad102e2ba41d083431917134c64582c49207251c4814c3b86862e1c54384cb187628cc0818d0309a6136420f844103da29b41a3839f0f6a2ba4322835f070a346c1198cfe8f6b2e1c5438a3309a61104536839f09b207b420f81030f6a33bc68e804b028d30ee1a18c3a9a4f1ed4339882a987701546818b87150e25dc269841f088229b41a38c3b15d20e841af82330f660b1261dc7b51875349611682609a4701540b34d21845e105268fc2e9082934761a38b7b05892e064338b8115d9346e02580551466040c1d681469a07219c57684cb10922e0261dc055058a0b0c40d8c3a99df25dc677881b1466015416282c3187708ac130830705fe10525c0c87118662b82265cb87150e27045018add09962b9429f87a51876207c40b877b14da2ba413283470742210c5c08aed070a03e46814843870a03e44214d038c6618dc32a8d0315c1210e31986370caa2b844218d0315d934663bd8265070930ee57184cb15ca2bac267c7d9099b1f1c57344cb95ba2e1c54384cb099a1eb440f881714da2ba41a383a1099e30ec68bc34309a53456139874f0edd33ee3d6865d00aa082c67d857a9877280c4bb8d149703211c686870b00aa2e0419b8c3a899f0d0c3d6881f14da2e1c5438347102e2ba41d084cf140625dc4388c8d1a2b107c222844306be0204119850f0ec9133e32e805502da05bc06c84cf06c608cc16244cd940625dc26683430f66134c689c44508860204688c5f11019343e67e84169a1b211c2ed870d0df22e0419b84d309b2111410a4d0b8f6a196c41544cd899a2b8c4368ae910ce2bb41a1887115c22bac4248a0312ee323420f8445088620cc3e380810d461a9c5738adf1a06163c34c4c898da23222683c2e50829340e3658c8899e3176c0534c8d882e33f426844cd89962b744bb80551a1e197402a816f170e1d9c4e084cf099a1ecc16182c504560a5c18f841489972e1c5438add01f232343d6881f14da0d1c40b8ae909960e841c282650686134c15e8c8b883e2dee119835e89971eb45c38a87103e29b41a380f916f628cc1cf838504ca132c4e08c8a96f7207c53687ad0cba015440b8ae907420d1c1c2826505860b04267823316f605c2645cc8b0246077c20b44cb883e132c6854c8d970e2a1c5018ae30e8633c45748d0315da32346838a33075a0d0c3d98d0d09a607642228ce30429343e1a187b309a60b141618441088608ac1304c8d970e2a1c5718cf115d2340c57687431382341c51983ad191a34363d9834317aa2e1c54384d1083e11043b7883b14da09941bc8d0b86be08cc15e4c8d83b213346464d098d9618ba683cae30e862b744e089770cba015408983430f660b1416182330456009429b85771a0b13dc3ae4d0395ba270450188671a03211c38587e9170133fe13282ba99e333c456e4cfd83ae06b410a4cfb8a1e020267cc209032207aa67bcae915ba18e459b8645146601540334ce599ca1db267ac5dd0ae52e1e67b83cf11062e1c5748a0313820e3c13f897710da33d440b87b1068620ac2698157103606dc221821504c219b402c82c499ef0f3c44181d919eb0f3c5c38ae910da3012679c81715c533a63d88ce899e31ed432d8ce899df18e431f864315c22b244378ced8f6a20aa674c86d10552e1e5c38add1382280c1e7838f0506220c09080a7050e2b941328ce915921e143b7874b19d71f745734ce9970e2b744e08a03079e0e3c14188830242029c4bb827f023e00942a0828715ca33a43bf8ae30a0e175427a4ce9879e0e3c1438ae512ee270413f8b8715ba280c14188830242029c08f80250a822fdc3a1874b15c62b9c283859309e92e1e5c38aed079e0e3c14188831382280c433834309b21f9c0ec80a699cf17e456f4ce5901e18925c3cb8717ab212c5754b87879e0e3c1438ae504fe0a0c4418b870efa1e141a18ac910721b5c5ea8ae099c717d44064b87871e09944e08a0312ee20e436586e115be1dbc3b987430e9614a45718ae71592338c0538191023610745c386a099c716543508193004a141c5aa4ce1812632cc4724cdf850e0e3a66ec34f08e2101266dcb59107633662308a8299af0a341cb4cd58a52189a669c6b11066068c3904cd188f21bac41e4ccf8206190c3124ccd8daa1c942e0861e999707a42504cc98efe1dc2663c489198b04541c84cc39556108c5604cc190b62f821bdc04706f532fe24e8846997b0d241a38a809703029c5c08cbb8e1a211a65cc9db014d32de0f28636996b1d0c3a28b229967251444f4cb189e2166a657c6cd0c3d32b61a4835e995712541cb4bc785ca1f12039cbc7143e316c05c80b500de01cc6578cad10921cfc6554caf978e287c503806f00e6194432b86c8995b2f1c50f881918b62f1c50f8a23017202d403780730d461b2439f886f13f6206c5f089ee995720643644ca98e861e0c62a4bc7978e281a652c64f16ad325e64b8a0e978f288c62d806f00e632643648ca5142e) (ReplayFast.packedGroup 6 0x2bac67d8aed109a24d4570437f95ca1cd41bf881715d21e4c3dacbd515d91e4e39a8849102e2ba44e08a030fd21f9c42380a70dfe3404570437f90862b2439a884906fe2b8c3bf8ae907ce342c3da473586861cd4564884315ca0dfc3be8b87150e270450189770f262254574878b15c61f843f187e5168e33ac57688a107b629b41a388391146107c222844306be0204119880d0b6e1d92451c9c1140625dc26b820915c2203436885f715be16e45c448a18e6a2b244218ae5112a1f845768a0313822d1c3c984d9041207740ec82051a62356244ac7930e6a2b244218ae506fe1df44e08a0312ee0f9c26984d9102e206c2218b4703ae081469247938e6a2b244218ae5170e2a1c4e08a0112ea26fc50187e10fb22d1c4388aed15ce070c5758ae1107620e423b86db0da2024c56f88a10322251c5ad889514da35143c9484386fe1e143c08d468e6b0d0c421873506fe1df468948438686280c451873509ae0dfc3be8cf7170e2a1c687839907ca28cc1ed884314d933ee3fb8cfa9087270450187e1168e2bb41ae81dd108614fc31b4d0f8e6a345a67dc7f5014e07744234cf787ce13544158d270cda343a39ac8a30ece15341bf8b87150e219c43887d915da2bac5708ae7107620e423b86db0e6933c61918414908715342538299140225d44df8add19ee040c41c86eb1086323623b883a9713105c20a8b89032233c434c493780aa05c2451c37f0efa280c4bb893711461114221808106863442451c93706fe1df4501834319c6228a49bcb87150e2b941bf877d140625dc4368ae90efe2b8c6758c8d083e1104222844314da24dc0404c8d86fe21b4574887110ce2bb4572877f15c635644008343170e2b841bf877d1382280c4bb8417082a0c8c64683e510721b2c3688adf0326064409180a70bb218da646c4d1191a015467d8d5d84aa0b126accae118662b723dacd270f6a2b726a3ccf315d133ae1d08d2c9917064420b4b7b8dc22b7a49bc3470a1e2dea44fc1ad09a91e4e3e787cd00d91cd614c8a01137e3504049889f128a24dc3e387928997141c27a44af83c6105a1bfc73515d212bc5ea837e898b17e456e437f95d61cd457484cb1592322c1f28a3307b629b45c38a87073212bc6758a0312ee20e43658d4715c20dfc20f8445098a110c41980810d4617cc39e437f970e2a1c2658ac90e6a2ba42578c8b07320f9451983db14da0d0c6a38ae10c9620ec23c8ceb09ae07b41048347138228044ba89bf140635645738b4715ca1d2c5de876f0eda13a41bf8527169e356e06d81429ab31f7c3ee80a69a770b7420a4c8b99d62e1c543873515d2132c4e08a0312ee34ec570834309a6136420f8441042229b402c834707420d7c64582330f561e7c15d8ae315ca09943ac876e9aaf06a44194d3b8e6a2ba42578ceb170e2a1c5008975137e280c4bb834309a6107c2208445088629b45758081068e0e841af859f05f635046a2883b175a34ea659ccb30125354e5748d0190ae2baa451c4d307ca228a257caed19d62e1c543873515d2132c56484af07ca28cc3258d0115c20df456e8d530bf22b7c6aac6f3108d354e62286cb108d340639a8ae909962b2457684af07ca28cc32583db14da2e1c543839919d60d1c4e08a0312ee016438b83431a022b74081838504ca228c20f835f04660afc3cf8ae51aa314a46724d4f8dfe211a257cceb09962b244e08a03095e2b743ed87e11a9b2b9c5728d0d8a522e62257c34309b2343410288470fd212ba675cb87150e1cd457484cb15922124433887115da2bac5708ceb07320f941ed8a3314da351e3238d45068e350414c8a0112ea26fc41d883908ee1b6c04988a1128e22544658d471a9a20cc21c806d0b5216b4393855d026a04fc1c28363043e0912675cb87150e1cd4574884910ce2bb44388ae115d6132c56486471a820d0c5008975137e20ec41c84770db6024c4508947112a33ac5368347074235146a68833087201b420f85a909a207b43934d4d8d5e20c40368d4b85f60d7a675c9c11406110438e881f16b61054571832303ae1f1c67580a69a93156c2ae84df0a01351e3e887d300d935163588d43887620ca6a0c4791a7f1b7441e4d3d81ba10ec1b04d3b88ee2daa69cc347074234de21d8d3510652dee5bd87649a6b06a41b0489b80da24cc44d4d338dc217e430f4d318cf618c2694c6a715bd1cd626583e71a5221b457587b1068613641a183e71382280c40b882b15c61f1c573880d0fbe1f7439a80a7040a19d2697c735101934b640f8a6c9a57077426c4d2987ce132c4e08a0312ee21b440b87b1068620ac26984d90cae197c40d844319fa349602c841d1a4a0b1268dc0f90709210e36b86e90126229444f8941128a231c4458053028a051c06e82008997132c1f2884306861ecc68d4d1d89d21db268dcd1319c6280c4514d13940625dc6894d198e862b8a5c0c6ef0c5d21e643c80109147343c26b484390922e0426583e715d20f945198b87150e0f6c53683991092228c5718add068e153414c8a0112ea26fc4218ae510ce2bb44388ae10c9220e441d86dd0db611dc0498c0f113e0dfc4a2888b00a6051406d8b4f0e9a1db42748814981f0e143b980f9121b147c607883890871eb429f877b04ca210a451c84917021ecc2658399170e2a1c1ed8a6d10920d1c2a68a01137e)))) (q (q (ReplayFast.packedGroup 6 0x11cc54b8cb3111223944878db70666290c6b28ad91a0632945934dd1809a15726e7c23f1959373640c8aea9b97174c6584dc98e9a1d3c5a64dc7876e36961a48da49b8b04640b54dc38c0221f26e0c7d700da24fa6dfc2cd045136f636888389b7728544e88b6a9b731e445684db78ca636d608c86309b671d446d8c5ff102936be0fe87269b5b09b41348b4c8bc3178438f4dab994a2f142ed81e70e2136a61e88da782320e426d2c4251b4708ec1af4da185560aa410f827a8f771eec3434d9f8c762b226cec4710705151e2ec85469b3717dc4064d9990722cd26cbc47508e62daa6cac46106ed220606f88811161364e07c83909b2305ec5b14d8f915e225a6c6c3b51959362e05880ad0e49282e505801d0032006c4934d89907a2bb26c3c349102904de09b817c9b0b07f46c1c887118d360653886cd14dd04de09b8b489aff17e43114d7d9afa0ef41d98a469afb29341db8a689af735ec1d583b714c935ee52383a1149126de21089b69af335e46bd8aff0dc22bc26bdc6d10dae2bba6bccb1715fa1b345854d7796261a9c5834d758e161c3400e4d738b9a175c2bc4d7195562b0422d84049adf24ec3e3894a9adb040c3134d6b9ad629241e08a2c9ad70eb41d58a289ad313c434f4d6795261f1c5474d65878201341554d6396421e345314d6186460c9c1184d5f963a351e3e38b2a9a63012402286329a27175c2a54cd999b2344a693c46108e22a0a66cc83d1a223362692c1e30329345e59787c71641344e54d806315013446238883c984f2c845318b29184e2a62687c0a10e25342e0f3812493af14342b949cb93ae272a680c0b300b5278e58686491475277e58686a71601275e4eb8af10c8a28e24edc11f0721275e31e86491469274e4bf863d0049273e49386a712fd272e5898af90c7e29024e3c033006e183a4e2ca7314de18f453d49c180fa06524dec8150ee2186e30d8384935f08b44d749bb847e2e524dbc349075e314a4d9c1fb077612ea4d7c2ff04b526ae4268c32804b25ec01249a792ee26da4d1c96f136526864b389ae932f265c4d5497f9306269a4abc9931345253e4cd89a09297263c4a5494792e6251a4a2c9631289250e4ad89429283262c4a0493b930e24ea499c95f126524c64b58930924f25fc49340a792ae029a491c957124524864aa8920808700c40214039929a00e247fc02711fd016e018805a80af00c402b405980620162028c0ab00a1013e055804e80a702ac029405180760142027c03b009d014e01d8052814f253c053401d803a029a00dc01b014d006600c80a6804b271401249b7938200924d9c9bb004926be4d980249357277c01249a7939600924d1c9db004926864f180249297275c0124947937a00924a2c9af0049250e4d380249283274c012493b939e0092499c9ab004924c64db8024924f271c012492393460092490c9a10049027604e80248137026c012404980920092023c0470049010e0218024807300e401248ff9296009204fc09f00490116022802480db23fc036401191fe0042448c8ff1121024e4998092910b24cc442491b9266246a48fc933126122664a08898910f2504443488192822202483c941120d223e4a0888e914b250c452487d928621f2466c943119922be4a188ae86b3251c1ac4913928e24ea47cc947124d23be4a3891291bb251c46e48cb928e232a456c947115923b64a288f891b7251446d46039242180a453c9230c05229648f860286b323b41ac489d91de0d62049c8a701252266452809280db22740364897912e01b2443c89900d900464438010910b221400848819102004243ec87d002133f6288876499ab190466a48d5803a23525bfc03d16fd2d3e01f8b4e989721746254971809225c243ac02d10e933263a18cc8984b0ec46124cfb90a623423bac74b0ee9331e1e88cc6866702bc1994331815e0cc20fec0ad03f90806056820083ff02b40ff40df8056037a070c02b01c1090e0168242848b00b4122410d807a0432085c03d021509e601f827884ef00fc13b427b807e09ea298c0410a6113fe01784fe8a0300bc280405180520142027c029009d179605885e48bc702c42f140538052014a614c04918511e3e01b878e8a9701242a545478092151a2a4c0490a91146601b851880b7010c02d45f7817217da078c03301e103ce01980f281eb00cc07a4345816e0d12109c0b50425086605a821880af010c02b421b816a086a02cc04300b1085605a8214971701245c54123808a048a092c045024904a60228128824f01140934295808e0a52148c047052104ae022812a8a2b00dc28a40f7806603da131c03504c5085e05a8216852f011c14b4293808e0a4a28dc0370a35145e01b85168a3b00dc28e4261806a098212ec03504b9097e01a825e84b700d412d4cf7816a33f2658c5b31961114e01b845299d7195c31748758e861d343a78011048a21d44a288c8988b19146224b8983f60ec425b4b87837e1b2403f8456914701540b748958b2a1a62421c73d0e6e084433b437f908622541bf848515da270450184810906029c4518b4797aa2ba249ac5291a65228e1a188a29087210c1bf48a38f6222862e7880c912b0dfc4248843890a21ec576479380aa15e239ac39f16e90dfe1a1837f0e6a1e4c57487e10f691e4e1bf87351092270450183e709b2) (q (ReplayFast.packedGroup 6 0x39862908e369cb707e40d487209c770c3c1544c878b5e3852086c10d0eee321c41d846110da2ad271bc5fb0c3d38be015802d06c938366db8a049c172f646a286af1bfb1f4c4494df78bf220526fac65b16ad367e1da8bfd1bf9321e40c810c8e33396c34c410d821a1c64574496d915e037a439c23f1bfd1c660868a5f190e1c641ce8b13076a382a38ccae91626297c38c8e3a821b321c0868a57076e3832086c10d076e29440868777190e21cc25383b71b3e0ee41d08d7b073220f4239847508b228a46d38a530c7a37d2086cc8712da38dc33e810d107525b66438e2f12da388c6fb8ade9c5f321c73086d11c5e1c664b687189cc325b441e4e5f8a3e316272ecb2b0e8a2c72643cb15190e20e272dc1e30d3d231e0fe8899118d39660d780d301e1321e6438b309a07193c3184c8795d6321c41d8a611b8e31fc51089dd0db61b74239809311d60ccc68187911aca207411f8b1e9a07288436e86db13ba11cc63c84010dae2bec53086cb06922b646528b270f0e340c72bc81d163d39561378c14990f321c5754e5381be0d8a69ac3491a69321e36b86cb069229845218afb076e36dc3298c87152d34d62138d349ca310842024e4f85a21022726c23506c52ff61a4842717f9392e05880ad0e4d10ae21582f30805392640c8a6c9c8f11d42398b489c7f177c292855a9b071c8438f81fd0b52360a6cec34f1b391dde3bb8d999b3229fc5368a731c7e20e453f4e45907a11cc23a88330e3e374c2158e438b522daa71fc6dd0db638fc35786b1107627b44d6896108e6390c5a44e3f906610ac216883b0db61b744f689ad12c211cc5a48b690fa238fa721cb690fa638fa643c471190d390607c86309c7f207453a4e3d96b2299271cc9ef0032007400d89449b5f374c65988b9118616a46d74e31903a2bb2714c63d15f91dde3bb8d991c7238c41db8e291c6b38d45894e298eee366471488191c620edc6cc87771c7735dc5ec4e318eee36647188e3994ae38de7118a549c6336647188e0c8d031014340883c9c6b20645704e33961a20745704e318eee36647148e231c5f10a46e78e2d903a2c02715c583122a01b44ce80109c532b7c711c6a717b11dde3bb8a6315da38a41db8e228397072c062817e9c531ddc7128d989c4f20645764e259c36298a711c819166538860e881c7028d155e2ef85250aad387e0ea86d5169138763a187830eb9386e57684291b9e386640e8b208eef36643bb8a5715c238341db88191625385635988871255383657084291b9e20745864e038b5e1acc4968da500d91dde3bb883a9bf7006c4994d9f9af60ee46cf8a289bcf02fc06f4b9f8036255a38cc7190cfa380c6f38991116722cc4b247198cfa380c41e8bd90d961b5c38c871b1bce2e7c4bc8db712b1363e6c780de9bef28044ba867d15d20edc6f3c34908522f646a28405107a1abc36e8dfa8eef36643bb8a511bce206452f45e18d5e17826f3c4711492116433e810d07320ee45148de708e2118423984751beb29445ec86af1a8a29245148d9f135225744f48df516d21f4c40e8a589b3f1b2c36b8db714a504362388a49135227a4230847308ea11642148d9f0c922f646a286af021a20e26cfca4d135225744f48a2907a2367c6f3c63d1bcd367e2148bd91a8a32b435782fb11711dde6cc8e0d103237dc1da839908c211c45018a87156a28cc3bb8add1c2a18e46f68d9e9c2f02f42fe862291732da445c8b489c2b1b5c2308a0112ea3824239847517b235143578e1516d237d270ac7d319e5384e00580de9c230d044064e0d9b3237dc1db83b51c1a2ba2707c5df0e4938362388e0b952a290441c86cb0dae36dc57c4df792da37dc6c2c8191401356e40c8cf291731b6c6e9846d0d5e36143924001805600a40008144821b11cc238847506921b6c36b871b11322d245cf88c111722da4179840702fe04346ad4df786922f346fb8e09903226fa703c11902d925b6701896c9c0b37fc5744e03885228046e78e01903a28424b6c349179a25b45ec8df7007a00ec4ec8649028e1c6c41c4dff903a2c726fbcbd90d5e351423984751b4a2da44d8c413169125b621489b112da28cc6e7881d147526c61a486d71bee2f344d84df7808200f44ec863d0c4d26c63088bd90d5e35144d88b370c7a20744dd8b1c93631b5c230847308ea37fa4b6c42912da2b746e7881d15e525b6230847108b225b46fb89b91b5226c24b6c96d1b5225926fbcbd91bee1c6441c4dfb869236941b08887017e23040bf4df788e210a46fd847508e611846a28bd90d5e37dc6ffcdf51bfb36945b44dfb950e373c40e8a8e9bf3002c00786029beb23146fa8b489bef11cc23a86cb0db636dc5a48ae91b8e2da26fac46d03fa1c926f9c8bb112537c632f8db49bdf19cc3d0882a9bdb1ebc4154deb8dd220e26f4c7d116c5379e6d38a529ba71b6c6e94d999b3229f26f2c7490e8e21e26cccd9916290436062810c8eef0fa432f882b198e0464318863307220e4c3808777090e006c1494de388422e226f0cac708b62a626efc11901d319740744ddd815602bc1554ddb82e61a72272c4e5102937660b984049ba711b438f4d99869237345758a61166a2cc41db8c7f103a2c7c11f8dcf084a366436586dd0db61b5c6e94dd7803a00640234dd58b461f026e9c78d15f628844ee883b16b2) (ReplayFast.packedGroup 6 0x9941a182bf0f3e25047a8c74307f93d0e35180370066005c00a80131e853d3e23c80ff0705169e27e85a70aa93d361f28ec89e971a8c1d08347006e00cc0188017002a004c01a83430f663c1c15f83e504ca250c1c28103004a269c327860e9e9300dc01885f50caa15ea7a3cf371b06266c4b38f491e8e261a7a4c84b002e005400988330fa610ec3e88f118f8e3c444a54f47806e00d43d587649e8b1b4441e868908b205cc20b4f41887e221c47b4f3b8cd225da77cc017002a004c77c89969e6f005c00a8013132d3be64b58f3712ce360c4b187171336005c00a80131e763be47a089569e87183c4d34f41909610a4238834f12aa009c5ec842b0d023cfe69a8c869df33cec4cd8471069e005c00a80131df2195c338897b16ea250a77cc86f1e760d3c77c8017002a004c1f389331e76205c4dd89869df310a477c882a9e7b20644d34ec9806600c47644f3b806600c41cc839f0742256c4c98f398ce23b2279bcd83133625ac4b384711306213441d4f2d8026005400b899712ee20747964f3585c6029a25ec4bd0e753cce084862292c7258c791c82112ed10f644388f70879360e00b801500263c8c2478d83004a1c347944f2183223cc43504d8392ce3c8c7908d829e631f0c20e4d838c22005c00a80131e5e255c24781c3094e3cc443388470d961bfc38489d3132e004c00b8015130625540138857139e334c41982fd1b053cc600b801500263cbc4ab848f1e521b2c6224f2f903225da796c7c7130d3c867918f211e57123c794c867108d3c9e79289869e43005c00a80130e121c347904f25903a25da791c7e90fce029a790c9270bf225ea78fc44108293c7600b801500261a8c34c89ce9e3711d469f4f198cba18c278bc7f7014d3c56141848707293c4e120842f06bd3c464aa8017002a009c00987d9107620e44a084771da21dfc5d04f0f8bc607dc3934f0d84221362783c031006a3c1a785c5f50af53c260f684b69e0f0d0c1624f058ef61f941484f038e8e1d245b34f01928232a44994eff84de0a92703c0330062381a77ec7d30e8e1d245b14ef98f4e3be44c34efb82e205b40ec821690c7121443188469df3005c00a80130f62314c4994ef783be1a7277ac5d30d3d3bce0198031040a04540b34ef18436084c39681db108d3bbe0ee82169ddb09bc3a68385020e21f2775c7890ee13ba63d7857a9dcf14b42978b4c9dcb13bc2a54ee38bea1d02770c63f0daa35b2180c41706021072188c311044a0b3a76fc43703ea12ea76ec81106bd3b6e0ee82129db3125420a45a18b4213fa76bca0f003600644bf4ed58d3a1a840df85b501013b4e3a4834b10293b460208b691d853b3e40a838307021d3407d80ff169d3b36434837c9d97077c0914ec38b8e07545a44ec187060c541c245218bf614843124ebf850e0f5c1604e9181b60d341b04e2f80aa15da02dcebf08523664761805a9c07006c00e804480b736641fa8ebf1c5e1144438842908e2116462d8ec11c06373c02d8a949c073b046cc83f51d7e38bc228887118b610a42388459151e016e701805b1d21380e7608ebf1c063662764c21102e13b160df84549d833a8c6cc8ebf0e2e20747604ec39d86380c748866515d20edc7624e91948228ec6e7c3b71b9d38be75f842908c238bc7418ab51b9e207455e4e2f9d7e10a4230847108b236644388ec31d22380e21483490e2e0ed44dd8e2f1b4a2c744e68a111c053b1e43885f517b21a8c61087369d871c5c40e8ae91d8325d46e38ec09d233a447618dce9d8b373c5714ec387320edc26a821114813b065748a01137e380e70188389d7f37342124e8d89862e92212cd99084a2cc45758dc7076e19945218bfd1d193af605880ab0aba27f275dc6e510713a364ca8a2113ba18e4230847308e211d4330864d15b22bec3c8804d1d1a14a42928c79012612cc47583331b413a362ad855908da3a3275bc6e115e5016e10883d109b20c1422a81bf03761d040b885f500b53ad62f987409d5f08441e881709d232af45478e91147537961a084d6884b109459845dd81a203c2212cd9910722bac1db8eb70d960edc230847108b20d2420f8427084a27744ca8e57047e1e341b18ddd01b22b1475a887101b6177475786e51c8e365c6f285ad0eb9177639b860f0bba17d427b8ad91d73192c6e84eb79b9e395a75aca97158a290c4388e909d672bec7498a429d6309ec19982a49d5f1adc5844ead84420bc41684eab84460912754c81d14a13a9e1da8a329c072f642d783b71a6a365c3728e029d4b19945744ea3903a2ba26e2c2111b893a865088e9f903a280274ec8bb039537161e88dc49d37084439d48a991521bb274cc6fb0dee375a74bc23f054d3a566ee823f14213a4610883d109a9316e74880b50172316c3a04e93842219646284e91816a02e439f4e8f91160142746c5a51b2d3a2e0288e8985560a9c18683329d0f01b448e4e858cb236d2727c8e3018a393a741c3b7075e2b0a740cb1f1cff20745754e7d8caa2d5a6ccc7771b3139ee5348e7988c220f273bc63b0a5239d63b6880f0c3d39ce3588e71885a20ca737c905112d39b666985e1112539ae53a8e69903a29b2733c65d1b69398e3a782690edd389627885b30a2d1dde3bb810d14c6398c70d8b331c4a0ebc4368ac69c370edc70d4e6583f6037a731c10d1669))) (q (ReplayFast.packedGroup 6 0x165441986a319c3176c34c41c7838e072441e4c6d8ff6211a61dc3d117f3046444149678232196460f4907864a0a4a447c327052519ae1e8821109a116ae07c88828b4f0a4c1cb4557871e0e5c08c83f28a4b082439c430d862a0c32113c227043e0d7a186c30d096912ae2e085e4889f1c9c2e185e2854320844d340cf92c60a844b380cf12de113c4cd84671c86260c42a852485430a8425580cf12de259c227899b08ce390c4c188550b4e256c1a3839b00ea00cc018838301f2059c0f6888f042d12ae2ab81db0b4e256c018803303ca12aa2abc0cf1c8631b42d3895b00ea00cc0188013042e04ac255c16902ce0a86255882912e6033c4b78967089e266c23382a08957169c79d895a889f033c1ad8e430026005c00a844f126212ac2d585a712b600cc018855702d220a40b345ab80ee01d410b81db187512ae0098017002a113c4988e431306169c4ad80cf12de0d6c03b8075006600c44ab885d0956149422c85571e1205a22abc0cf18da25ec1ad807700ea115c7aa452592ce390c2d3895b068e033c4b7839b00ea00cc018838301f22fe40b444ab895625da280c42f1b450bd6217835f05ea12d2255c967019e25bc636897b1c86260c00b80150026255c31e839b1eba169c4ad834712aa253433489730542118c33584ab001617f408383850c46189436a85291ebe31e2255c63d10ba25544a68ce1111a387c5a4804f0bbe14947078e3f0aae1c7c30f84ab0f1616ac2fd88b1120e1402670c955129a22b42558e0f19c23cf2255c1f90956037c1b04f3d915a005c00a80131e7a037c7a583609e7b01a42188331097519ae1ad80cf05320fb40098017002a113c49882a108b2390c2d3895b00ee01d401980310cd603e40b38f09842e30ee0eb8f628cd7259c067896f07360d1c1c2826f0fc2262a150c9671c86260c00b80150026255c067896f10ba0e6c2d3895b068e0d6c03a803300620e0c07c866b05420a641f6816717f307b410b81db111f075c5fc466b90ba10c40fc84b68543033c4b78017002a004c7a58c6d12f6259c1a380cf12de0e6c72189830c7a21741c1810707023d742d38955129a0d8415084b4889f259c636897b1c86260c2d3895b068e033c4b7839b12aa253400b80150026116c21089a7089e18e4335866912ae25cc42e84b703f207cc6568361182a0e0c25a80bd05360a861508c3b01be22ac4588cb3111e013c71f444f8026005c00a89a71032255c067835b00ee01d41fa844f12de10844b3845b18da25ec72189830b4e256c1cd8033006221747844c6d8b4e256c0678e4318da045c777897697f3033c4b789670736005c00a8013096e2fe420f8f3c9ddf01d401980310ca605a4777863098db390c4c185a712b6033c4b780370066005c00a801318da266c42a89a70ca6183c7b3c9971ecb1a8c5f04f6388ae105a7b0c2e308393d662e3876c98db033c7218075042e169c4ad835b00ee115c7ac8c6d0ca625da636c0cf12de169c4ad8967068e0e6c019803118da05a278bc7f51e2d3d66067896f12ce01dc00b80150026116422d89311eb210527afc4b304f13c267aa8f0902d1390e72189769ebb0d1c1cd846502120e0a150c32b04ca00c401a877d05420afc4af4f5b8dd2149430f4bf98736116c5fc4f598646029c3f882e89eab259c3088347019e25bc1cd8017002a004c07c812b03be0e0c0f2845b1e7b105c4984f0b806e00c43d98f0a9c87169c4ad80cf12de005c00a80130cca265c4e386a310322eec4ab45a7802e00540098f2f12ae390c4c18f3d0d46269c7a9897b0c8a259c72189831e7a1a8c0098017002a033c4b7839b068e3cbc4ab8997134e3d4c4bd810308663a441af8d3d07063b041c28465043e1a8c7a9897b12aa253401b8033004e183c40e8661130e25cc120878b0a4221e443e8b49112e14942d34f53806e00cc326860e9e9710cc4cb4f3d802e00540098f2f12ae033c4b78f279776265a721c013002a005c7218996988b1b346224e43802e00540098f2f12ae259c067896f10ba07ec38b834707360d6c4aa894d00ee01d401384331a7a115c1af8b89134e307422c845b08c611944988415082e390c35789cf16d2064440e8b491eb235ba721c1fb10ba19244aa894d004e312c39385c31c85383e36a8e0e819f00540098017019e3cf44c94d8387d219cc098c86d1bd9033e4b189671b06266c00b80150026033c49981311e4d3d1e20b869d1e87107c788c6a3106504c60988f369df311e41c181d3107904c611f8130830302fc0be413190960e843e9834706be10ec3e88017002a004c78840cf92ce0e844128ef907ea360c4cd84a712aa253401b8033002e005401380131e6e212c7a386a31e9625cc7a189830d5e1ac43538647134e207430789870f161f4c6a0889311760604067895b1172194c23b837712f5033e4aa89830d62009c35780150026005c4d3881d130e1f4c036889711262da435180370066183c3538973025a19e430880cf0262002c00788a682630d1c4aa894d004e3d4c061887d09c613a42aa85590bbe04c47aa4f53868e20c41b040cf868e253401388151da61d1c5b380fb01b6033a7a1cf4712ce3d0c7a98f269eb316fc79a4f5783221a727a9cf5312ed3d567608b489ea73d2c4b9878b07420d1c0188017002a004c01a864d0cca25ec4a18103070a) (q (ReplayFast.packedGroup 6 0x3b9c1cb830b052501d67928987002e00540098033019e0f4c4ab84a7078e25141e88943079e24cc11f8cf51bd60ac470e85ad12aa009c03a82a70202071c66a8627028614b427f80dd1cdd0ac601980cf07a60f1c1e784a70dd21bac03acf25130e005c00a801312ae1d0c499877f019e0dcc4aa894d00ea1dbc41d826d02790a9e7928987002e005400987d3132d029e21d80dd06cd01d641a8017002a004c499894500b620ea019cc31019e00cc4cd848b07220e3c03a8867108e079c78440759862029c03a403380ea30c401980a78f663c1a019c017002a004c4998f3700ea30c467a8f25130e033c019879d1e4625144dd893108fe223c1c740339e6e01d461884a719ea033c00b801500260a9c6c18957014e24c423f8033071e251413282b11c1e260a153cf3700ea30c42538cf51e4a261c0678017002a004c053893108fe220c1c78265054e255c3c68033128a08fc15882a513060cac7a48871024a00d610484d8806700cc01a844106e10ac679289870f1a2554013823f0fa21f4c6a282a5113623ac199830f17190a9e098866712ed029e79b8f25130e33d44dd896280eb01d44bb4077832a1a7203ac2a7002e00540098c31019e01d403b80a70c9a260c158845908fe12242458195133620f436586d1124e181434e42b1814e193400b8013002a257c067807507220e3c090862b042a265c00b80150026264c20f88330562273a4c9c4d510121342053c0150026005c4108945019e271c351899717b224c423f8883071e04840098015002e265c4e386a300ea20cc20f8417082a065c349831f0c5e1764053495f9c0e033a03bcc31019e01dc07c8e43072101de61880771a16260c0678ef3002e00540098f2f12f620844a2897312be266c245838f1e9a264c4934d0b8cca3b224c9c017002a004c4ab89731326033c365870719aa029c147898a9327033c4b5c48b1e51257e290812d19ea3c944c38955129a005c00a802700263c7449389970fa6257c4e3866513061b5c6a286231cda178444388130bfa2d9c45882391ca5257e35b8c3313050ac60098015002e265c7928987083e1f1c419894b0d461a642ca8327014d01de00b8015002625ec1538c31019e250c4c98f3d01f20494685838b03be076403b89971e52266c78e8f47124d01de00a8013002e20844a28c3119ea3c944c3807700ea25ac4cb845513761344158895e9e3b17e478e4f3d802e00540098821128a33d479289871862033c4aa802711060e444b5845909162ff44cd8bff06ee265c3e984291e7a20ca4c9c0cf00260e3c1c9848902490a9e153898f9e5e264a153cc31054e3c1c4af42a792c625cc67a8f25130e1e2c6188f631e4a261c11f8017002a004c153898f0f8e265a153c013002e0054792898712e61e2c06787d912823da41c782651992153c1534f69819e121c2448f678fba029a703c6531c0d3d8e7928987047e005c00a80130eba38743a2898b1ebf1f644a54f5d89f21d1c3ae4f55819e124c24880a69e97147c6644f1d8dc2188a6d1c88b009d364e3378572986325dc40c80150026005c410894512de30c46c98f671ea5364e6188717002e004c00a89571b46250c7928987104225144b78cf512aa009c4bd899708661f1c4a58d9308b212dc0fa8f1d13362f845ff87d31e7b1f4470a4f1d819e127424d87f1014d364e00b8015002625ec4a180cf1b26266c1c88d0b10ca211a6c9c717002a004c00b8821128a3c944c380cf12aa009c5f087d30d461f444e3866112e63c7470a8d9318493c764aa894d004e17e45ff86ad1eb611a42358b6a9863005c009801512ae368c4a18821128a25bc4c181fb1e3a265c67a80cf086630c425b4f1d9306005c00980151b46250c410894512de3c7422c899708662e2278ec0cf0026005c00a88211b46260c78b80250242250c4cb84c7802a004c00b894512de01dc03a8457098e273c5dd44c78866260c7928987002e005400987c71712252c2638931082a0b8c05385950e023c745f044c780ea004c1fa846117ba06544cd86a3098d3c5e07c80150026005c4a2807700ea18440928d0b03ca077c7a68927132e115c34e84170d462f644b54da39e4a261c00a8013002e20844a2896f019e00cc0188f1713163cf43328653130625ec7a5816701f204547a68927132e10cc3e3894b1eaa0e3c1478da3014d3d56792898719ea033c0188017002a004c01a8459071612d419582bb126626dc4988377092a266a7a6c5f90d9a188a7a5c0cf00ea055c10b81db07213cf600a8013002e20844a28f3d12dd3c5e00a8013002e20844a2896f1e2e3cf64e38f3b8d463c9a78bcf25130e1d0c3bf86690ca625cc1fe897a99eb005c00a8013134e20644ab8821128a33d41d9896e99eb005c00a8013134e20644ab8399104225141dc895b076e257c7928987006200d479d89410efe1d0c1a182bb04ca1dc467a86690ca625cc294897a99eb3c944c38017002a004c4d3881912ae3cec4a0877f073220844a283b712be1d0c01880350772256c1a182bb04ca1dc428f8f171306033c01b803302e2381c4e381ed12f61a8c294872719ea251a79dc399002e005400989a71032255c4108945076e257c0678e4319bd3c5e3328f4c9e13005478b888e9d7f1e8c75f4e43819e1164245883b133538fe08c86590c65383e3378ec89b47) (ReplayFast.packedGroup 6 0x21944cd4435940631ac3318c99140602e405a8435140e193479d472b88660d1c1b044359336316c51186631932280c38b899f0152025c04a80991e6a1904332872b13ce0efc41c8b8d12c61ba4370845908d23df46598a0b11f2239434c8b77086a20cc2d786b300d23b7c0d481a50dbe0cc221ac0a912a6107c21b8435082a2da43e68f731435316e650899a9763007c0ca499b817202d464c873d13361bcc51386cb0cc620e24cdca0318b619345038095012e026450585f9144602e405a8c990e7a19844ff86cb0c722ec2331cc991406288c05c80b5012e025404c884918b618e4331864d0cc2287c50389ff1096289c4cd873d14161b2c2fc8bc119253e2641e81d10c453e1e22c8b8c97632f045d88a169f0b0e941a38f789f0711dc5c64f8182021bac3114f7f879e337a7bec99f015211a42358b489ef711847774f738b2e3dca7bcc46716e93dde2cb869896871e645a14f75817202d439c86ef1e6a281a7b9c2e512453dc60f887209edf0bdc25a4f6d872e0acc1c84c978326106a63ecc7d00e618f464b4f6b92a602a444b899f1ed609a443e4d578876355c1b34f6b933e02a44a98897112621f446d834b1ed30b4c1144e879d0e178a7b3c9190bc53d963208bc09ec7064c34f4c738f8e31ca642cc85144539361a58e4c9ebf20845014f5582e205bc068812a9e7b30cc5074c49876e312279acf3d141e1b5c79a88389ea7178c3924f499356288a7a3c75d10220d8a79ecc991e6a02e405a8f3a9dcb15e4772857a9e77308439c4f378126236413b4f359092214462d8a0e8c37204c30d4f2f9502328c5554f2d8726241c1c84f27888e11240404f258c862f02791c705031e1a726e1c5ff1b853c5e1aa8814826f1a3c34381cd033e04da476c5f50cc21cda2f0c429087211ec47688928bbf178438f87210bbe068c5b54f0b891e211a784c9f30036006400e89a09e0f0d0c4064ef590663bce38d84b69ddf213c41d4ed59d8e2b144298b349d8f212c42c8ac69d3317d443887409cdf01b449f87d49c6f1d6476e4e039dea1a724a1c9e70036007400c89429baf0d1c5d34d31868e0e6c1c04d0b95ea39545504cf589be38da009c0131da932be0098e989883004c7014c318026375a04ec0130139026e009809a808b004c022409f8026027a023c013008d271e0098d308093004c0244081802602024cdc0b9016a31024c7c6e11071262e3348168930f16cc2cc4983836206524bdc2ed061125de0da84d692df0e8462e49638dd6257e235883e92b71dfc3ec89408b0b1614276487f8bea1e742ba42a784da1dba11ec23d046e2d8a067c3cf08fe337a03cc013008e01141a38349134232ac498402784720d2c1b14017891600561e783948027004c00a8017132e009c153899b1096263a01bc84b132d00c61eb87b11055009e4b18013002a005c01389a7006225ec01b895f12dd00de43f80cf002e0054009881912ae19144ad83d11a1500c60098017002a269c0138639138e3cb44a589970fb6266c43f86b7019e00dc01880791032255c4af89a31d26250c32589471e923c2c2fa879d0ae63b1c29d89311eaa16646188f350f89257e0098017002a269c01386391cdd21fe0678017002a004c4c1881912ae274c324895b12be04641e88eee898f077c0924027802e00540098f25130e009c4c58f370f8e3d7a013c02712ed01d6217824106cd00ce29485f9195d009e0098017002a131c4938033019e009c03a896f19ea260c1eb8957079225147938017002a004c3538996898f33d44c18017002a004c0678033004e0f5c4ab83c9128a0f544a1807512de265c2198b8908b221fc263897b1e2e005c00980150066033c0138f25130e0f5c4ab8ec98efe1d0c729cbf7072d131e4b780150026005c4a28983132e10cc5c48459019e131c32781210e0a18c243fc07512de00540098017019e00cc01383c9128a33d44c183d512860f5c4ab899708662e2422c876710fe131c05181210e0a25ce2a4863690ff25cc03a896f002a004c00b80cf0066009c1e4894519ea260c1ea89431e4a261c1eb8957132e10cc5c4845912f63c5c294887f199133d67928987002e005400980cf0066009c1eb89570efe0f244a2807512de1d0c67a8f53138e25ec33083fd12e533d600b801500263cea4aac0f9072d009e00b80150026269c40c8013002e00544d38ec9130624cc03a896f006633d47928987019e255401389971ca604b41e58945047e10cc3e887d306ce0d7c6a2834d1b1d394e72980329d9301d44b78033002e005400989a7103220844a283f30cca39be4cb8f65138d394e41083f29c8704646da86370cba1522707c4371c0f1ab44194c31819e005405081210b4d199e373883c80eb3cdc0098017002a3c944c387c712961f7c0678013002e005401983c7128a0f3c4998f25130e33d44dd893108fe01d401287670526199c4a6c121072d199e0098017002a3c944c387c71ece252a158c6dd10710a9e7928987002e005400989970f8e1f6c4a54075802e00540098033019e0f1c4a283cf07a2250c308807513360ac415389268563033c24582b10e123ca2158c0cf0916004c0928f09072d0a9e067848b1e4a261c3a185f91da620541a682b10c46040415342b1819e122c36586cd108e21a44c142a78ece033c4aa894d002a009c311861f01f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3daa257c1e9095d3f26010801f0a3601fc13046c380de1b0436180809f8f18ec5e042e78f8a0c8c1734fc580de006c00c801d12613b5676a8b309f872a6c4298aac9dd709bc7754ce987ce33a27e0c5d109e616622c9c0230b260ba27dfc06f0b1e020435d8fbd830a1a72470c7a511c13eee08f83969f73092c6b04f6b83be3daa7dbce4914f63a7453f8459171a29f27d7c1e91f5d3ed63bf8a7697cf04645f34fb38dee3b7a6b2c7b31ac93ec61d68a649f5f078434e4fad94f229f43e38e6a9f57084439f4e9d94fa11647ca8e4914f627b44b083290fb61f843f38a7914ee38e42478499093a29a45338a6508460d3c59d8bbd17ba10ac20283830b5e067c44986831d3906063468687039e06027cace4914f63eac53f8a7d10b2215c5348a731f2a123c24687e71c713e567d58a7f10923e544234fab9c9229ec7d4c84b14f9392640d8e48823b047404d4fa783ca035a5bec0a100f60d1424184c316f93e96239883a9f47043c04d4fa187a63e7e0f381e907213e761418b708197032c0be4f9b8cb6266a7ccc28105813e5e18384148c531bac41e81d10c513e562ed86ff0fd238e2765c7431d953e4e03787af0bea19b4098873707d20f9c02b8ee90af213bc3c74f918f5e19b42b84f8f8f8e29e27c6ca67069e29927c5c5b50b353df6553823f14953de63508699036606527bac57109e6152a7b9c07b0d913dae06a81949ebf01bc6d788469e9301bc00c8c409a5334a45704f3d88a61a8434c81b30b761b2279dc283071d086610b8219036a01540b64f358376115a78ac26519413b9e1ce8c529dc31c2c76fc53b0c5d3b2e29487810ed93b0e4db8a609d8301bc00d801d0032265a710c54b1c1715dc2bc85b70a3536ee430837d00de195c37c86310c5e36be0f28b8a9b5b01541624d6580aa0b0a64ec327142d32160908630942f01bc50b48b9909a22e2212c35b0849178621985e080b70d6c02d410d86b60432641c3a51ef131f603781af0101109641a84248bc310ec2f0405b8532016a11ec02d047931ce3c38b8298d30104773410d906a043262fc03f1b59231e05688c698bb26246dd4501875e140262dc7911ac9313e0208ec29863213c5f04c0b879e3c522d0c4e10b41266e2e8899a97af03547654bd38aee172c2bd4a2780de006c00c801d1281288e037801b003200744d144c781aa131a50fca5f050e2c921bdc06f06f5285e00d8c30941f21ec1c74a03873631724fdc35f06ce0d3406f49f781b60d8a4f9ccb10d3127be24a838e93d704641e5839280df01bc5eb49e7845a09724cfc88b00a20aa24a9c27f071d1dde00f80f48aa70f8433480ef126d02e634b8416816714bc770406f944601bc6398a26815307ec2198099896e12ec1878330812f008c28d4095868e0e12038c48b16e101be038806f190a285a037ca230166026404b80951ebe38e403789eb047e317c50f8e1d0b5a1d0c05c8a0f10a2267c05489531a8a1f4c769881511260d3405bcb67016b137c3b640b38132025c04a8f5f1c7201bc4f5823f18be287c70e85ad13de279c1dc8743054e02e45078851106a1ddc40984e306be0d8c17e80dd01b6302c7b5406f8132025c04a8f5f1c72317c50f80b9141e21444cf80a912a602d478d89f700de288c7058a1b196501be05c8a0f18be287c42880b5142e01bc5ac89f280df01bc4fd80b70166154a4fbc0b90826283a2a9c79f173902d662f8a1f0172283c42889f70826317c50f8099012e02547af8e390172283c4f789e70c920ee44288a230fa6351414c806f13f6267c05489530fa201b444d8b69123a236450189f3079e11fc05a8cdf083e285c71b8a1b169207c436e8725107a178c71085530aa21d743b8823904ed286e5c683151941280e1dc899f01520d1c7a78f83169102d605b80b5079e11fc26849ef93de280a503c0f917f527be05c8a0f18be287c42889ef0ca6281c05c8f3c93df286c0968099012e02547af8e3918be287c05c8a0f10a201bc4fd899f016a02cc05489531e6a281c6288c4f13e60d1c4f783e513d608fc4b7836301b2069c0b480f914463b041c187d3106211e46d74a1b8132025c04a8f5f1c72317c50f806f13f602e450780b5016618e431e8c7d1406281c6288c4f13e60d1c4f783e513d608fc1b180d90c1e13dc5118e1d0f8e320c50b49ef816e02d4059816f02e203e44f78c6907051cd61a3873494270084078492385ee0bf425d46638b5e16a4393407385f6224a037c06f00e3317c50f877f193a285a037c0b9141e3d2405c8a0f10aa20e405c8a0f18b6198c23089f708b201cc2538097012a026436586d114161a7434c81930afa248c1c7806f082a0b1c5c28a1b0b2e284a037c07100de0da422b492384ca328450b828d1246165c5e94ca18e861dba64cc263046131ae3a187831705316e4f984670cc5284e04a806f1426007c17281949427025c038892303260b9a4ffc8550da2018a4cdc4f30a91198e05c8a0f10aa20ea21ac6530c6102e64cd80b910d6287a05cca03086a27fc3308c99016a02e439c8c6b013202545138f750e2a207450986cb1336198c43889fb18b6147c316853f142e33241328063107a14cc4f94c5b9336280c21a89ff0cc202e405987fb0af110d65118c5b086a27dc6358f7b144d324e0d284b693df03641b080ef13dd10d621a8a2718d7) (q (ReplayFast.packedGroup 6 0x3df67be8a6693e73ebc86f89f321db0ca425250e787420d82868ca7d15f61cd4521509395320e8453f49f3a12627cc7d78c55090e439c37890d0a1cf434c4f9909310e223b47128698a127437c869845921ce1b2c40c9092a1d71c0400e90e98032271a873c819215242344108fb70d3242fc3d98e24a1cb3d2408f90c78a8201224f9d0d310323ebc86f84a1218e27ca871d01d164527ce05289f2a1c303540924d5f9096357a86fc84521bb1a6486dc5d51961435612f8308a1a7315419490d521a6114c847845909ee1ebc3d8879b0a32007434c86f10d96206c842908d107a43664268ae0a1ab434c229908f08b2435436590a5205600647608b9f109642ba86bc84b12ad43562298698a1a7114c8478b5d21a12d0641d8b3296772cec54a839b15852cee59d8b409383270434f50d1803a0064867cd6f1d81270600e80191382146a85bc0d3216d43368468d99217e299a761ca7d1d862b12865c5690b6e1472864cabd086629d2863c459204f3b543659027107a2cd2813ced50d9620f468b4c5598aa3ebc81350c585be08c2861c4970932006a860ca63166629fc1db8a6316522dcc54c50af907a4232853c75d10762c82847c1e903c21a6a62ad08f214e3154857856b0ac615a428890c10b2a40a434c50c18146029425284a1003e380c0ca90b7035a208440c8fb721861c0437890c0a187007c31787392183423484490bf04fe0f3c49b8125072542fe08690bd955e42ee55390b98f8e2aaa85bc1af032942be3af90aea16b2cfc56b8af90c762c4a854d089166642a459a50b39b322aba857c0a3211e008c00f851700fa06547014c2d95fa2ca46168adaa14729cc4268a7e98ab429c84784f70e0e2d7c34c8e030b0e05cc857851110423a743ce8cb508b21df43d990a3163e315453050a3a1462a9c858c349186942be011875f0a2d429e3af90a6a15b2b9c3a58ae49fa33f4452b50ab95ce301c57250a990ae2c5a853d08f0146114c00f80230a3601f40ca869ea14b1b2c3789093a11a422441e508f8ebe423c40c9092a14732d484c50a196362bcc58c909f9a1a2b4284cc75d0f8e29e411f8a5ca127423c84c85d3178e424c378909da11a422484dc6cb18c9422684d90891661426e425885116294266847909300461a642c385950a2e1e743d9845909ee42344109085171a425a76ad0611da9425e5958b1d0f8e2cc2849ce03014a008c3be849516ba2d7c2c385170f3a1ecc65a8295212542564328736a1271254208845909ee208474e82310466422c3ae8b1d14b22a3c6bd9076a1231ebc3d38518a11f1d7c2298ce0a11b345c59a508b94b6315458c5089909a2c4a843c7c71639421658f8b2714c232a453e5083966a2bec36b8b14a0fb41f45795081961e1b5c57a4cb5996a2c6c3a58b18a0ff2be436b8b1296732ce458e4e29962e38a4599507d8dae2c3283dc7450eb941e61d99077868e2dca767c75f0a353726767881508ee372283ac1e503be1072839c1df01aa04aa838c07d00fe11527d5c8711f5541be3bf8ca0a057006c8154eb590e23ad2836c5b70b761d02835c48709b141a61a1879f0585419e7018cb10d3d41963ee87df1e91418e20f844b106641867638ac3109e2cca82fc5030aea41762d884f4a0b709247cc505985b61f12413c5f5104d415e2fc86cd0c7a187a82ac25306e136460bb8d90a0a72084543504f8e1a413a828cd67152d413e3858a16a09b3fe457b417d917605f2825c11920930f441ca50478c9e3b7a822c283072d410e5759041899a2b8a81fc337057540f614388e0a077127481cc115072940de2a18048929b12744a6503583f62c5a819cc9d0ef540c63cc877aa05f11fc20b502d850e0f3c3cf8daf1efd40ae00c801d129d40a62ed81e9204f0ca400d502589120dec1e3848720473d241c950218fc61f947a4501f919a225a80ec7c71631406e2cb82e6a0330f2466f50178a86151400c8048a02b007400c801b0049404e55b885d15e131063f38c9c8abb1fa43f38c4089571564255855ca0232b4456c900f8f8e2b520a2c3c1009a0512806c7c714c1319e1e08c66a01734040b74fbf8dea3efa804c3e5042205aa803c3d111054016428810ca0071fa43f38f48889b2024184444b889a112c04050018d3a1a640c58fff8b1e02027fec84f11a13b6e3a08edb0e6d151e2a3877a9ff710a41a4868117b13fe63e38af29fef1ab45b54ff580ae15ca7f9c2e100353fc6403873a9fdf111422180809fdb11fc1c74f6f85fa3dba7f5c7dd0fbe00627f4cfe914b21e1c58c4fe98efe1e3452d406f963e1e34530401380de004a657c06f195d31060378c40803701bc00d401980de006200ec06f0039235603788d492e301bc4b8405780de015a02cc06f00b12e2e0378b8a810301bc040443d85fa10f27f3c06f082a105c16e818b01013f961af83630eba069c2d688969fc7090417e835e989b0f546264fe180de1afc35e808098ef190463b4fdf860e09827eec3d51b4d3f6e1d88e909fb321941be4b9f80de00745cf4cb980de1c1c3848cb89aeb01bc6ba870d0e1600627ebc87916d20d2c2804d7580de1c34385801b1aea255a7eacc9d072d3f4e775881107093f46546826f161d3f3e03786f906fa12645c5862e9e4f01bc7934fcd915a23126fdc06f003a37ea6d7c06f072636bc3bd4fcb8366) (ReplayFast.packedGroup 6 0xc1422a51879a6a38528c2c5950de21a628c1c1cd02fd460602c83ef057545fe5748add0c8a28ca8bec407080a0c4c168517b830a02028bcc4331535227e0d8889ea2ef14a4775517590ae3b024bbc1bb12ed45ce6c58a0ca2e3134c26b83e519ed45be8b78a8681a30344022516f88b62ad28b6c3230f8928b61d083b9145945ae5538b59151d45a65548d11152143ee12382baa1cf2a3c8738a74a11f091c1184dd9931605b41f282169383063c04d45639536119c54042eda15e158c84782ed09ee270438c858f08a63894896856b0f3a41144108dd8a08b082474c4dd9a2ce41124e0d08f05da10343ef87fb1fd61f7464e9065003640ac7608fc512ae0e5c4e08dd91096268441087b31b3211c487d9144a2cf42a46cc51658852101a8b0c47116e5158e85782ed0ac644b43d9807d00fe16cc8a1869f1a4a457e00f82e68ac7423c176840d22761e748b2871908a620843fd85630d961bd48b045638ac615ac76a862f228a457a8b2c7df1fd61f7464e9065003637ec513893b072e458e6358f08a2c33b546cc88391561457e6cc8aa1154a30cc5585159958e2adc6198abaa2771f643db50af8c161e3a847c7db05d941165538a4b1efa38745544f8d96ce39b26afccbd1f1915a61c8838f008a0a247a4452f88e22a1a176d13b0efa0bb48ac90450ad615a43ce87b30dde44d436584f7211a45544248ed50e8207b4108852f1abe2cc2297ccb510962abc58f899514422c9c5308afb14860f043228e750eba3284420852d0a5e0a7c23a8c5f1c2e0522822d13b05da456437791350d9610343be851700fa4114857879f196a42348478d5f22bb2b64593915b87fa2bea857c6f10dea1b2c3db908d215e1f9400d90d6a08b1bc465886f522b61edc34f8f6b208a44da8adc69f1ed644dc1478396a2b30bb489d9157a15245563659153907242328a8c7c7164d423e226908f1079453e54e8647154942be857908f229b2abc2388a96a11f359c23890ba85db44ec17691430f66423c43891352289452e30c8814a11f423c79e51458ad615a439b444d955e2d6454b42eda28a44d434c869d228632c42d985c908a615ac3d980a3014a23b439c8821035a11440408195003e097c176844ca293193460f5147954e118455e5145a2863cf43d9913b211f208484751439c4a145c2dd8698a2832abc2308ac4a27f2aac2308ac0a27b08fc53e513b881a31b489cc7e916bf1c1c3848b5ea26f00640ca51358d6e1e3a881caaf1662298454b8ac50756116c88151338fd2285c7a48396a2631f1c57151218fd20062880d0b1217541ee11f907a9987116c55e44bda20220cc3e38cc2881b1d7c25e860b081a12f42dd90a78f5e1472206c75f08194296190831b06111036206860b0979211654783a114e91ed616e87c4881b12f42dd851d0f3a211489084f12262116427b877d214a3cf435086bb082210340408b65196a44cc11990a70f6a1d7458e50a7996a429a899c7ff061142964229121226207a485283290fba0072852c1e908b24294194801ca263125c24c912f8fce0072890c4bd0c164482896c7ab0f66145a860ca9914fe0d1c860512b8f8a16545c6902aa1d7006c87551299716448a893d127162a2cc442e8ac4a24f4494561885b1625449642b88591575448e381862ea24312f488fc75f0f1d44760f28f48a2370fc426d48458ebe211288cc9ab1541445e6cc8fc4a22b2ab45ec8a7aa2272f7455a511187562dca887c6bb0101443641d8aeca217212c5764c5581463152884cd99153d211625e8845065207a4305878f0bb60072422c4bd0c162112883c1e503c2035c04d51058852108c5345103955e2a5c5938e5514c144065538bdd157943e687c8b1510aa2b1287cc84f109a2aea847d0a92199315605284a496bf3b0400e801b003235ba4f9cb150c7a2bea422c78f08a6008435081b303c2065225ec75f108a423c7d784bd21f20ca487b89f318aa11645af85050f5e43ea5afce2516bd211642290f99f5e12f44f98c551eee2ddc34c8e2521f2253c04e809f1d8211643d78b8d173d43e63ed89f2a11f12f44f9845316bf1f14208869e897b1d7c25e4609912a006225ec32913e6423c7d78b5f104220643048fb7097a43e42ed8018897b129425086990b2a0dec7e280191e923b048158b9f0726212c1e784bd021943e6365832918aa27cc8478faf16be11646ec8505129e206487c4dd99c4a1a7c0ca807b05cd2d7e1948c5513e6423c7d7845916be3f1400e80191d8220847db8079085221146ec869ca1ff208471c50fd951e0eb451d508f88a6423c1948ce11383114c4e049f38ebe27ca87dc94f0d9643e686b883ca1bf2ddc86f8698a1ef00642e98f62a1eb2cb454b8b2719462982879c6370c5e197c5eb4f2f95523cbc52550d7a1521bc4815801d0032435c76050f1803a00644d344bf8c822b2225ec4bf0979434e2d984f10a2942767b5869a9a172a246858a52a0cf2ab453d83490809000600089589ca30d2472850279b322ac24f9cc551f5e27cc833819321be1a648138481090a427487885db0e25427638090eea04f434c4f98c5520ce064c86f8699081a062c2088faf08b2427487984a30636027428480810612409c3d8882104bd43ce24b8b5d21dd42762488495213a43c637890ef803a433a84ec8192139437e65884f1013d))) (q (ReplayFast.packedGroup 6 0x11fc88d475f928a26844a08957126617861d5907688a72bac3be87ab0f521a8c229881f15ba47743af837315da1f34419883b10721bac4ba8a51140242b45728a6d054e17823afd1dd234a2d0441d91c72391114e40f87a90d721aec04086a308a6266c3af845910762ccc53f8bbb158d1d7e2b58cff106515ae350819305b20b54024854105d9114e35c86bb01021eac05c862f0c6e196422981e50652128c7a4811f07161d848e58b530089114e1f986a30602064c34a8bd7071e13d40228bdb1a4110365928b9916550bb600e81910d4102e605c85bb081a1d7c28d82ed1e7a1aec22986a1004214742b590cb0d4647ac0ca81d70e7e212443891e2a3d702e42dd840d0ebe114c1768f3d0d7602043da9042a3d30f2c1c74de5958610cc53d46918d220a4a693cd271bc11cc635d87330e62379404051e794a62bd457b8ca3151147964198aeaa3c72bac8f0d113153d477e528826f150d47765978a7918622b028ebc87106823fbc26b84d304220fc28e9cc070ee614a456a516da3222c32853c049008a18d212fcfef05ba341c12f907b86823fbc18442ed817216ec176907b0f4e429a83dc81905d93b3e7f784188d230c7c83d42ed881a0bb43af904285db0bb405c86910bb645b4845801d081a1c2436590a923a5103630580b885db02e420682ed0b763b3c3b1c69306023f8205cc0b909e21d8c34c51a1a0fa46463e38b10a1f31c04382801ca1171bc437a801ca01f403c56850858676135a64cd0f9166a2c5c42d8ac68ec71d8c3d380b909e2146438c908b211a1d8c3d887a72342206c64c91910f3613dc86c9084a34320643b15191817213c437a86f1003a45b43b1879b0f621e9c27b877d1032206c8428cb521322b8a8a1c84f15691d8e05c84f10ec61a6286bc7c720f93fc61a183cf09a134963e3914093073fc439c476399321d8c05c84f10042103434f87191a4a260c84581ad2152435c76a512d9592191c570511f955a20ec8d08a5e982f2a1c60b8a329987330c55350d790e21bc426b833b00393d8e536823f14a11d8e05c84f10a321a7c0c587190046326484590d70fca1d8c8458f63211a2f5484b4f638ec6008c84590d71daa0cec424840d0a0a14243db80811fde3d8c15c84d28ec7422c01187630a1602047b1ced521ae3fbc7b14c99817213c464c871921171c1c3f4801ca0f70c641844f6385aa4642798ca9508ce2b0a780c23f14bd372e3f2801c99331d7c36580b909e2454c28cc71919c245b400e40b981721e9c3d7851896bf3e3c53a428b8ee2203c7e340b985162d7c176840d0172326480084430fb63b5264cc40d05da2d7c14580b9193216cc7f78ed50de6449a05ccd0701722ddc4ab899710961f6c4a740b99a0e02e47b1871912ae265c04e885721ae1bcc4bf428b9b9610341768b5f1e020a2a34bcbc70d2e4712780cc990d2e3cc26e5cb5f05da1034683828b16be0bb420687db0d96372c2d98fe69b973d8c83d4c998d3e103c3e2428b8d3216cc896875f223e2d7c176900105ba1a740c886990b2a0a2c20684f7082a2ddc1838d61128a3c0449d4b5f85da422c6e5871922860a2c8eb8b5f0ebe447c206877d21523b5437886ef00360b7c20a8443193a32643d9908d212e212c8df5143a3ae1d7c8aa908b85160bb45af875f223e103427b877d228647443d982d9082a0c1c84582652395422e65a876f211629da8edc27f071e0ae411851d98fd2006a8ebc75f2272437286fc10301292d7e17690df0d96372c7b18719013a2d7c4a791d5a1ae20e25afc2ed0ebe437c6e58f63013a2d7a8e9c83915d9474634c869d0b66062c040513b9526119c560428b85161d7c3ce879f227541ee41c894e85171d7c176879d1c4a1c643be911f0f3e3d8c83d851700fe098c3f1828aa39f2cac58d8a7914ba2a4c11f896ea39b0e7460b507b89ee41ea145d0c50516006a8e5c2d9046141ee4a2893b126641ec4a5513da27a2982421c8711085471e68691c6a3932afc2338a90a38f2acc67d8a84a38b0b9420e511f9042447a8e1ca8f11a22af28e0cd6708ce46ce55e87c71581447e88f91b2a37f2c9c57d8b2d1a1a2b626b0cd61003546f600d8289218946ce3af82ed23663d8c4d38bc7208546ee57387c715d546e613290aaa36f286c5b551b595ca29446358a86a18b431400d4b41952a2b0c2338b40a12b1bcc84a51b38ebe114a687c0a51a1d42765238b8314c93b0e84e86308a33206428c42ed85da206476150919632296c55f89b714ed3b0e84882ec9aab3b0c58f486190c23552176c75f05d946c65898b3306ee2be28d7c833220a2ac45338c31153546b65678af1161e343458851ab906644145528a6719822a6a8bcd10522f2299a8d4c6ef0d31469e62f8770a34b2cbc5948a6315b62a6457e874b22ed24be40584d891f71d2c5cc8c071072010418a85c703aa226449788fb0dda11ec1fe8a4f00b629aa0a7c38f029e0e5a8d1c1a50975468602d8a7aa33f285c7a48394a30f00048c3519d9556301c554519b81aa01126f0cde1156146665978b290e9630b28cbcaa908c22afa8acc467153541fe83f8b32a233456463f8aaf22322a928cac6f50d3a075c3fd87fd0e7933862ca8ce0a3270b5c8c8c335061145861a783ab22c1463e7f98230802b01140238014a31b2a9436b8aa0a31729fc1d98ac6a313) (q (ReplayFast.packedGroup 6 0x109441d4c0f8cfa303c7548a1514b62b4c53b8aa9076e459c38b8967147a192c5ec8da50b5e461a754cc0f0c2219f483b91670e2e259c754883b00b63cfc53550f7876e0f045154f3f88e611d402d89ed135a28ac325804d1e7e20e283bc81d153d3cfe454846d0a4e156a71dc26d1c75303e5248c0f1551292641d8b591492016c5324c0f9abe35ec5258a8104de303a0e4c1c9028d3cc60268f2f8ab2156c2d285e4828b207c0a24d6183ea2daa5cfca4b07562a020a2c77d05b21eac3d48145215238c45cf8b31165a2c9c56c8b991a1a147c57d86ef0c5e19345ea4b9f903a35820a2c67d028a28944cc8b331562409c59a8a6314fe1c5c47dc3b717b2371c79f4145a23e19f47978373028a27b45338a7914ee459c38b88fa828b3cbc1b9867d028a459c38b9077173e27a452e88fb98fe23ea0a2c96913ea2a745548a4b1556467441d8b991072343428f85c70a461b2c0ea8aa10c5e317c31c834d0c6e2ef407c8119018605145174f2f9e5e3cc453c8a7714ca328c5235077973e296a798c83b16b2016c5244d6190962ba25cfc05b10752d767f7902e96a33cc459947619fc21a72349c499092a125c00c8b9e8bc31ea43d582d90d2620743b0881f20ee116424b849509320a546b085e116ba1c1c5a88230a0ef31b438387091b53476438387090fd243dc00e89a69ac343dc5bb4b5d96ba00747848a271bf63d244a5894700921d2c45b917700492e7e22c8497093217825aecda916b917867848a27173e37ec2f08e388d271eac16c881d0ec2207c6b086928ebf2eec55f8a4d20ee2a0a349cf970fd21f9c3af8b87090a31b43498709083a006c174475f8fce469422c84950932430c3f482e9192e44bc3af51a5882e1a4c6364d6180fe2d043798c6d0fd2116424a84990fce3584637801d0ebd466656c852915f5446e24984910035443e29b84f4a21b1a7434c818b0b160202870c19316ee0c0420b86a11fc23e5c0df90c58b6a1b225aac191168f0c0400984168adb1cf42b6873a881b2d5404f42d99c620b6420686cb168e1bd48548838968f1f74499c7df0d96006c8ea42d9881a1ea43d58b47103e1f743ef90ab03222cc453d8933218a1a74350858f21c242a476a8f9709060b62870c7dd0fbe42ac0c886a10b1e1a7435190e100263efc7f384592361438616e907b17c22b0a862c191135e1f14862858f21c24002499c7dd0fbe42ac0c886a1133632dc49950e1935e431404090cb837e106a862c307083542ae00c8b9e968f207c20687df0fba2d1c854884b1d8206445df8aea968f10343ef87dd168e42aa860c01b003a006480a8641128d42ae40e908503221a74350858f15d61a8c0c88833083e3f9c20d84591f6e120c16e883d18622b747cb86d71575421600d90f0a0f33e5c8005049872e26827cbc6b9221d3dce32c8faa968f1ea45a34f3d9f2e096a5a3c7dd10f624ca4b9c99b0c6d24ce3ef8f210ddb00747a48972881b1034718466b88fe41222abc4812109103620686cb103a2d1c41c440d903a1032229ccb311ca0cca206c7a90efa114c376881f081a2bb2208c235069609a4114440d8aae114c3d487ab0efa10445928a5f1656328c54a847f16562c942068c070a3e0994317904b0cf510462ab845321521ea43d580b90efa19ac34c899b082218bc31b81190cf510463be845321521ea43d580b90aae19ac34e869913362ddc31786370cf6055c3b0815b0822264c7f7840f0b1601148dc8230882306442408411052a24ca6d4c591013d33fe2c8801c8cd719ac23f8da90cf618bc28f8ae717322b925a0c07f1ee519ae351912d21ea20cc41d8459083e105c0d986c900fe167c22c86a31066107c20a89af082e064434a819305fa2d0469090c50b7e19ac53b8a91161e10ec6a0847718b919ae3358ae6968320cc17e82e90616027427a851f168229dc5488b0f087635046e98c5c96832e6457345578efa1ea422985570ddb2bb48df8add135646b22abc4530f521eac3be85570d32266c85486370c5e19ec08c8aed10764724335913a8aaf114c3d5877d103e2bb485486ed10f62e1c20b841503661b2403f832305d234842ab46eda1521a8c87a883b23ba4724335d1df180d15f620b841b06420ba2229c453168e2bb2229c4530f521eac5a0857d108617cc34e818b0cd602022becb4108a61ea43d5877d16a6207c8d4899b0afa1a7430884a70e2e0fd433e863717ae1bb457648fb91f620ea376c37315ce2b9441d88fb1072020c3768a2096a7196448fc21113051bb63a58c0717321f043e785c706221bb448f88e29683114c3d487ab1682207c886845919fe2d4c5744cff8efa46948cc826519fd2d4e3be8b53237233fe1c7839707e6056c0aa898296a720ec87a91c923ce471c5498ffd15812d0640f84530d3a06443d491a913362ddc3d5877d0c6e18bc32c83f302461d848558265071e1044248893384623d242c880448e672c9c5308b31158a2a5c83c8a7c8e630c1c22b44538f521eac35c86bb0102114c76a8731103e3b5416c847f168e4692348cd0d15f5114e35c86bb01021eac22987310cd7207c16c845908fe20ec86042d9868221c47f791d709ae19ac1048301082a438416c82ff0d220e5a398c81f0d721aec04087a90f561cc4317899b0ad61d8483d47318d721aec040834110e23fbc39887330cb2) (ReplayFast.packedGroup 6 0x1bd44994401828a1edc1ac829b08f6100436591ed164e25745c28aa892bb1b2c3ee87df171a289c22c8f2088f7163c2f8850d0d7a16f2200c1450f6e0a6c36591ed0efa2e8c5308a5712ba1b7436d89e91352286c0498c7911fa100423d8a4b170b20848b3447b894e1d0c2a683f5194220ec3b6847b06f32e141bc881492bb27a44d4895d149a34963e887d3143645425d1c743028a1edc14d86cb23da15343be867d1746364c74a8d25094e20ec731876d1706147c8f787d30fa23e5450686d71e6228127cac5c703aa024c63c88fd080211ec5c291d9102a22a41ab8c689a4b1df474a87431b262e8c0a287b705361b2c8f68d25158a2aec4fc87d30fa21b6c36e8b4916d235144108a689a4b1d0c0a287b705361b2c8f6877d1a4a3e5488c50d7815a02bc25c4d25877a0d640a2877d21ae02b40578d2509723c9c8f8c4591fcd435e3be8e950e86364c5d181450f6e0d6414d86cb23da153441d84590eda147c7f38f2723de1f4c3e890d722a2387411f8a72a3df1b2c7989082a3db1adc3fd88ec9bf700646fd51eb8b821db28ecce731b2d475e48b85e285370a6c41c51d583f6192433151cb92261f5a14dc29b15c947265c6830f062a0a927a1cf430e79471e05c8dd485370a6c5284f0f922e3c3a8dfc12120c90a6e14d89e7028a1edc8df83ab07821b2c5708a8714661b5c7338adca387178c39351bfa37e2bac50087d30fa21df474a87431b262e8c365854d15c21b5c36d86dd15ba2d246598b691116239448b86b10666178c41981a30e4e18e4324805114660aa46da91dea37f2bac50087d30fa21df474a87431b262e8c57091518db61b745a48b69201b1ac421b8832853705143db89e705362baa74ac26d19410a6e3be829a9bab163c35c85bc85371f4450d87170a9a19f414d883a853b10dc6498832853728043a18d93174607546508b831cc61db42e38c4f1152024c481852d18d2185c47e84ff102a38741ab829d08f628043e98ba31da213fc21b8e1d23ca0a6c8d14d93808200fc3b84d2593da0edc74a49e7828a2b8a485cd070fba1f7c20d81e10035160617f89e686b30d646c9882115cd0d660a283590a63454458c43599b2605143db877d237e403465a854d06b10fee6ea84e70a621604477890a86b320ec5cc8ba320de09a4137826d10720d6c1ac84a7238607542e3826f04da00fc0498c7911fa100423d8b8507f620521acc67d238607542e3803f189e31e42008b85102a34943e48358970b171c30b84e90a610fee1ab83fb18be139c5c251c38f8e2882692c3f51a490d6647788dd06b146fe0a28d932373208457151b190e246b61088826a34b075c0d68212a33b17d432a8736a30f1b2c6da513b868e20521acc359001a16043e08f3f8f960c4279bc3110f81364e0a2877d1b26129c79b89dd14422c9c58f8b2d14c229f441c906f04da09bc79f8b989e6f364c2538145196a1edc2a6877d1e6e286458d8b2314ba1f4484c82a721ad44be0368cf5223f242427f50f58d6e23b286bc8390eda2e3462784df120613fa7cac83921ae1db279bd01d1e6e0dcc65a87c71f29435e28f86cb1e613e5650889cd14b229d441c8b99054e3cfe41d85c703aa016c09e4f37a03a32d43e38f2f94b22e0c5474d93828a32d43be867d1076364c5108b27163e2cb48a08ac51072301c5cc913d07ea11a43e585c7189e1d743e488dd11de137c18885811709364e3be8145107635f465a87b71b263cbc50c89d5131a2c6c5918ac114f229748ee9099143611ac3e987d1086608fc35184f706ce03640d4860f16d2193c5a48deb15ed3cbe6c9877d028a1edc80e8b991072147c3658f310d963cbc86b4f318c9e18ba797cbbf0bea198435b898303ae06b405c82130ae605743074d938efa0514573901d180e099441c8f2f107611646c9838f072e0fcc08c90d69b2705143be8ae7203a3cbc41d84590f6e17d405c8c071732099428f838f072e0fcc0ac8d929e5f20ec8e1913b0f8e43d2754c5370091393e519864b1591376e81283909b3f17cc0404d51877a0efc5144c7b8dea1a725b9cddb21612d4e0888044950b1d343b645658c6e159431848fb8c8214a463d8d508b8729ac1d08a848ab329b41d08a86828b38c440f8144884b026c4d1809d078e467a16cc1890d3905160a28ea28393222448e8f2e828b0b640a287dd0f721ea43d5877d084a42a476a8f9510a2214c425899513ba28845938aaf14c22b641a483b711f6369452481c915f614a473a8e6307fa35443b988370dd61ba43a6826d0126393c62f41c995b22c9c4b38a43009a18441db8a2113ba265433e855910822d4c0e488a90a4e170c2ad41c983a607225a9c30b04da3b043b981210a3e2f7a2acc3b71cc62ff40268da508e611d45a985270ab2156c3b685a50e9a367c44b887d118a036c100814896a701341db8889012632cc48e88eb11863cc419982010a460aa439780db18bd292654b914d16e523ee325864114862bec57586ef0d6e2d4a212c67d084a41dc8b3871714923aa450a8989164e296c47d8a769d530dcc75489a913d2293c5298deb0a5220ec1fe877308e611d43a78f369ddb10a41a484029d5320ec22c847508c2016c4f6896114d629a453785290c820ff46f58d510ee61d3407c826518be0e5407e83d11455303e3a78eec884b303c5578a6114fa)))) (q (q (ReplayFast.packedGroup 6 0x28644ea898d16462b5453c87d1143603c438ed1910db61b744ae40f194f226344ea8a19067e01ec17786cb0cfa1c5c35b8dd516ee2b0422188710b4e03c4307864d08033d4457b42db828a2b8c15991ba85b346a44cd862e85af027c2cd42b9835a1a72159c2b90d96051416b87ff05660b6c7f082d90ec10b6e0a282b315c50b6634c858f010206140c4897912750ace16b82b90d96097c3d9877d004a0acc57540258ffe3f843b086990b1e16540408185031225e44a08947013a1d0c37683fd00490ace15c82d70ffe1b2c3be82b305b20b6c3518a9f1f7a269c4bc81c315c21b6c73986af15ca26fc5008975143632cc6fe42db90660bf44d142d98ffe02e436584011f2e020416c86cb13ce269a159c2d705721b2c12f82db05661c747dec69d0d3206247ff471d8efa1ffc3658ae1134e2b944df8a0112ea25e4692869d0d322ad40f081d70b1e112c38e49e79f7a25e63ee86968567097c3d982b905ae0b6c3ff86cb0efa1a8c159883305fa1f4454f842d15c21b5c36d86dd22be163c4cd8695010206f406b89e7210228144bc89c3236d279e089867b0c5d1ffe011901a85670ae435188330efa097c3d982d705b62a7c21687d105fa107c3658ae10db61b744f382490fba15243ff81b3037a0dc435082b30f8608c23ffc7dd0102163c3e287fb0ffe3fcc5c686a108b23dac8b88bdf2231279e4a08039124223fc8db42db953e1b2c7cb80b9080202043d982db0ff61ff439b873d12ff083433b42db9f2e46a48c2869d1f7e06c40d682db18fe1f7c51142db90e2095a16bc2b90f721b2c0a282ef05ae26145088b1f154e0b6c5868e7313ce208453a8bd90d5e39ba16dc60915c50b5e05c82b90d96097c3d9877d05ae18244bf8b2721061d0c4d682db132e113408f86370fba152216dc2db107611648ed914c935b165c65384f492ff1b2c15c82d704be26b434e882112fe41ee34e8f77067e01ec0ca907b03c2075c12382db1e2a1fec22884d9056608c24d6c6cb05720b5c30482ef0efa1a8c41089a390661f4484786db0dba268c5ec842d14ee27b44b089ad236d268e4b489a2a11f2a945ec8a729347299c4da89f513462aa2304c07b0d6e2efc8ca8feb03290b5e15c86cb05ae097c5a08f7700f61824831907a8c130b6c54f8b59150e09fc84742d795d60b5c15c814504be1824411507b813601da78ac24705b60c22304c6cb20f6094c19f807b00fe0f6c438844b1e2a169c8c983710c1203ca83dc6cb1eee1df483189a705b6423c1328b8d1942465a831c69d12ff063c7f542d7828a1a8c16b88228b4f0f9410884da85af097c15c8aeb04a60cfc03f90630b4e0c2416b87dd20f600722d3c253067e01ec03f86cb20c60c2416d82d70b4e25fc3508595003241ee8f08f1590e2082412b497f831e1f7489b45a79262026c04f8043008e2f7415d83db14450ae6365814504be3cc415c8b1f12fe443c1ac8a750b4e1a8c5bb869d0d323c5449d497f828a0ae457149458b1e2f1a2d3c07f05ba2f844198abd083e41ec64b824712750ae63658f3104be1ecc3be85a70572443c16e8359128a2c9c53b897f0d462ddc34e869912823c560c885950d2d25fe03f8be110662afc20f907b192e091c4a049458d96443c16e89451266423a4a2c6cb221e0d6419f82dd05de3cc44a2819321c2325c3508443060e16541948feb1f4e124c0738297230125164bf8945007223fc49089970db61b743e889a39a8a46da15cc6cb1e621ecc3be867d0e2e1adc5df918516ee40040c882ef06b21a5c4a0803911fe25144a38921132e0ae46ea89a285731adc8c28697013a0cfc16e80b9080221c4221907b0572134c22c912a9bab1d0c1d98be10fa2385414e81d508d21db41fe85c71151169e3be825f0d96169c6ea8f1520013f9e22c841c9e2b1b2c7988f1505ca0b8c7f386c90b1e1a840c989a69fcf06f40c586a10b2a269c7d3d0e11f4e006278acfe71e2a1b227f3c18b21953cc62cb87dd0fbe0bb278ac58f0f8937565a08f7716ee2b9416e89a71e2a423a2d3c6cb028a097c2d388229267099483746978fbe006a2d3c35920f110062f98dd486b3111c19f82dd04a60c2212fc25f028a2c745988d4704be051452f8b1d0f6e24cc53d823f08020d642d38697155a47bc8b346978b4e05143db825f1266297c58e8a7b047e10041ac8f308b4f05143db825f1266297c58e8a7b047e10045988ac31bca26dc7f38aad23ea47cc8fb8d0f0fba1c4c0f481e70d2e169a8fbd1f70fba1f7c855819106021d828fbc49309221f7485551f3a3e61c143808f94a3eb1adc8f691850dea3e563ef90aa86b311ec59880b90d9647b46cc907f155a1f748f991f51fde0d646838f94a3eb29ec6f28fe6a3e746fc2b24f959f2a255c8f8c19321c22db420e870505c600628f7c83d23de016c55651ef8bea471c7f791f110793f9e5618a03152924ce41084008e370f1c1c7440184be2ba21acc481090642aa14dc493092242aa12fc839028a10047f38359053624cc6cc8aa7163e1edc23d86cb0e362e3422c825f221f3f84800471b828a100452c8fe714ea0edc1ac829b12662c3458f89cd1422261455e883b186211a438d86af124645427f3c82105353e562cb910e9e6320f422c8f308803100441c4f3188f62e8e7f78fe692bb35145b54933828a1edc35b91ed230a) (q (ReplayFast.packedGroup 6 0x2bac7f08309058e100c786c45918d93b5e107873c9cf70f9426c4e138852373a6fec2390bfa2d9a28cc5970a31375624c90c321e1351e089804499eb1f6c0124cef8c922b82617ca730c9228aa616ca67077228ba5eacabf076629da48fcb150c92290a23dc82115d5051613e903e81e30ecc51540b9945e28c45ee8a42804b0094365814501e22c845948743166627844cc8a250efa19f459a80b90f662b6c6a390a9162e191c23d8aed123e2ac4669882114fe0d243e987c7102a39b445d88db17aa2bf46168cd51cc217f40e58b67044a45925eaca7f0cfa1c04382902b06162f541cc90930772121c6d38a4497ab0d242148b9506c208e475680c322fa460c776491f96662c845948743166a2b6c8548b170c8e1b2c4f08999144a247c57e8c2d1f8e335473085fd04ca03e43e98e6d16ce09cc54c83cf08fe0e5248fcb350e021c1448f49ad902a0d84485c0c301bd11ee3be80f1028a2c8401286cb01721ecc56d8d47166642a458b8647166a2ca43a18ac713c2266451282d914fe462c21987d308f62bf46168fc71cc2089c2fe8f8c88f71f1c59787010e0a1f7c81540b981e22cd4012814501722ac45ea916705b3208457640b9828a1edc2a680f114c62cd401286cb16422ca43a18b33133228943be890b1a8e42a4617882114fe423411f83b708f61f443e98fef01721d744d682d915fa38a467a8d5719dd0b66380870505b1351e0788145166a00945eac6f10dea247e81587df1a2d242e0a287b70a9a03c45318b35004a1b2c5908b290e862ccc4cc8a250efa2b1c76a83bd01721f4c4858b1715da247c52288210cd229fc219823f06ce03645c2cbbb0d46183a48fc649189607ec35786b10e4a2da448c91eb0bc5242e37886f5056740ac3ef908c804b05140788b210efa2cd44858ab1185e0acc854891f0f662e1453f8bd91a2e1a8c012906320f52e164108c2e923f03c41598c2f12162e1455842b3985e03c44858ab1166a0acc0a28b2116661adc4108a7f17aa247c5224bd5869210a435b8b290e8627844cc8a250772205405c87d11fc63a445fe8b9506c2224c11c80d916ce183c2fd864d15f9253e28f8b4a921703c459a82b3028a2f5468b8b7712163ddc7f78945129d2f560788b35056605145768fe11a2e110c16e8f3117aa106a304c89316d232cc48c81f323850ace078814516420acc3048c2f10421142304cb35083e1f1c5978f310c123b547888b3497ab1a540c99059129d18265bb894f1eae25e2159c0f1166a3b54563814516422ccc4cc8a2505662f5455884230f8e345c3e887d3185e1a740b98609162e39cc449889716d2236c45788e7104229fc8c58dcf06920d840548e1322f918263be91ed0c120092617c0f115d9117e201840708be05fa5eac14501e20acc59a8d1712172ddc7bb894f05ca242a159cb351daa2b1c351908d17ba2ac41598f3117aa25e416c894f0b2a30ba5eac19117aa1d8464bc2dd08352f560c8841708360794172894f01ae1a840de90c485b325e4815894f05c6325a159cf9705ba1f743ef902b0322106a0c4c321082d03c60a282d901e242a40c48dd5212d062616c8b31028a2c746a382d901e242a476a818917aa2ba20c4c0f12152051416c8b1d056606226eac6f50de23e52159c6f50de242ac59887df1a8d062607890a91baa0b645988ed5028a2c7442490f50f6e351c1a186b703120acc34e8dfd041e18240404dfd8686136c26b83cf03c243b26eac2d915d10ace6ea8f77056640026eacf971e620aca48fc665123d2f560c48bbf1fde112c0d8860908a90b66078884b1daa2124854814505b22f52396c82114f90b6658f872d15b22c9c3a1877d05b2456a396cb270d6e1df43d990f50bea198436586ef0e822bec1088a430c8a39d405c851f0e5a08447fa4d25803a3b5a5eacbd501e1279e1ed825305750c4646e88ef062230324d1c1731ca125761e7895313b600524abc75d0b5a1f5a4a0c1a50131201e73d8a6685b31adc377864d05b11ffe05880ab140a14a42ad42db8fa6476212fc34307b621c422584d2831317cc8e340f1907205140788b1d1662351c0788b310d96097c3ff880712820b6c7f087611eee1a642c78081030a06244bc895685b71b2c177860916262ab450e89d91322445435782da92832cc4365910f067e47dc79882b308862b0c5a88eee886b10d48c0480790421ffe0788ae88e3b32842d8c31510750b6e36d91d910750ace16e8c971e2a255a078c14504be1ecc14c877d0cfa0acc65a80f11422273458c8ad116362c7c6038b9910760c542e38c4f0a46075463c88dd11de12cc606822504ee11c43e7831081e30acc0a28cb504be1ecc14c877d0cfa03c44ee8a21164e2cb456c8c07173220ec18a85c7189e148c0ea8c7911ba23bc2598c0d044a09dc2388f3e81e30b6c159814504be32d405c87b30efa19f407888210f8e1ecc3be8a1913aa26345918ad514f21f4c2d88343158234946ea45b18efa28644ea898d16462b545558a790fa2286c38e8bd90d460d2421487d1131a275450c877d0e2e1ffc6ea8e15100e2b0469a819f07320ee42028a3f08b23c32078c6cb0cfa1f1c50c89d5131a2c8c56a87d1143603c47f087610d32062c04085b1104229e43e9871d0fff26344ea8a190d961c5c6ea8ac110e21cdc32683fd15ed03c63e3882105de) (ReplayFast.packedGroup 6 0x289a736c877016a00942f0849f08421df47368af71526297413791d29cdb009405a88770bc2127c210874b1cda2a845258a9d22ee2a02736c025016a21dc2f0849f08421df48f38a8718db1d2c348c69114a117864248e6d10b2178224fceeb0f5632d401280b51092108443b849f1cb631b4596885716213c3655788571549396e5878857164d31b63d9877d18da396c57d4c6d90921eac24f885718d9127e35b87e90ffa1f9c24f4eeb95ce3bac5754c6d8f8e2c322f0c2a30bc231b43f3849d14453bae3d591309d3b17cc225487790ee2caa730c39d14f521de7308a5f164a1d2c5989087004a108457c8b250f522b5c29487e710ee3bac54a4e6196621eac8434e178d323f2c3504df3891a123c8554d4d8baa166a64ace3914462fbc7e241cb9be6072a60bca750e8629da5b9ca2308b63c222d2c8691e15083610687388adb035464a86a10b6a1a720ebc6b7177e45142b681d70b492dc60ed81e502dd2d3e5b88a9696730cf426845a58d6e2efc33090b70c1d02d62d280b515d121de2f08c6d093a42aa2f0c49b18d910063ef869721e102d601280b50bc210023ffc49921c2026a2f0c7db0bc110060128401016a1ea4381877d103a1f6c5648d4d15b91006012840118d9127e34e873d03ae06b489b4401816a1eac012877d08421f6c2008b27155e2cb45308afb1cda1d2c3488a968803009405a8401093e1ffa3afc74b0d21127e40f87db08421ea43be849f091e123443b449f8efa1eac21087a908b235f474e87db16721d7c35187fd0fd21cf40ed849e9673127424d88768fff009405a881f0ffd26f62da86a090ef1f9c80a8019144e006c00e894b1a1a251a3ffc7e70fd21f6c786869d0d421a8c2da859b2356123c67f469395ca477c60b461b9c7210a47e244018b4a2bac01280b50b4a116440f8e9d08021a8c5b98a9e8b4b207405a4401804a219c43291aa8573123c24682b8846b17f436c8b4e816b02d45988b1d0f8e08d215cc7e7215508d605a80250fb62caa05ac0b515c602d467a91ba82131fa47a440b5804a0ae4433842119ea32d43be80b50b4a2c645798b1f02121bcc87a909e82132bcc508898510ce1df45868b39046a2a9c6868ad10f66296430d86cb0e0e1c240848401151d042615383ab04de042211ac77d139a28444c288671ce6343456887b314b2186c36587070e1208d453a8691151e0f1c24587e9233d1a461d5826f069e26f211ac3b708520d246e38b950f9a08d230dc2a31e5d169615c80250b4a02d44338cf5196a1df43e38b2714c2186c383870910ed186e1518b83152d1696012877d08421ecc05a85a5164e1a4456c45a58f8e02d667a8b2d163632d43be85a50f6e15344108b2314ba1f4c4c68a1914f242641db823f1aae1f440368909016a13fa2d2c02519ea2c6c3be842115ee2c8c3d98f5115a9159650a87ff13f90ae615c8ae319ea0ae48dd41098ee2186c5de862306a20d4c0844401892a44ca084c10918d10ae641080250ff6108415c8cf508021594349854d0f6616945714da98036007449d45a58de639843658ae70e121c1c2d286a31b51169656e8ae512ea280455a8ae11ec62944390871f0f9638740fc85a5225d1a4e3be80250aca1c2438384211011159615c85650f661a4c0124565804a108415c877d18da12643f3880888431c0c2b2842090ef1fa4760440199ea009489c84010f66009415c86938fce1a4c63644018efa009443b8cf50802385c012887719ea32d43be901d0f8e2b441fe8af288032c6c591840115a93bc65608433239d39de1398380987b08fc5f7497f936e2ad22b2c5650fce31b43f4911c90131fa4513801b0032007480a89471ea224ea396d137003a30f2210c7030fce31b43f488090dd90ae62108cf5004a1cb4379897f0f660ae435184bd220639b63f38e6c857317d4379856d212a19bc15c8ef092ff0094210872d1cee1df44bf8e17964e2c7c56c8f5115f525fe012872d0de633d425e86a30d3a009467a84210e5a385c73b84bd0d461bcc3f38c6d0ffa1fa40f090950e7a00644bf81949e1b05cc3f38c6d0fd211640f08e3921623f1273bc6f306fa202489487e70fd219543764e17804a1cb43798cf50d6e385a396ccf50e5a410a730c639166e448c3818dfd9ebe18c2396cdfd163e2b145578e610f6629844db872c9cdb31b43f4849d1d81398667a8cb51bfa1df4012887722b9396e1fe8ad89bfb396c365802510ee33d46fe4e5b804a33d441084bd0d463e3270bc8211e1921de38187e718da1fa440491290c9e1bb2404c70303ca07847ab86a0884333d4821802510121c0c3658cf510ca32d470b8b2d10422c5457d863d155e2b1458f8a2113ba265453e8349076610845f787cb102a0d8411c85fb0bfa396c43b4e17804a202438186cb19ea21946fec821097a32d43be8dfd0f6635f473089851422273452c8abd154e2c345798b3914ea371c2108bef1a8a1abc1a4823586c208d444988151c2e30aa730d099217244143e3875b195a29e26fed0b522e640446fe8b19161a39dc5794dfd8f8e1f4c5918a7913aa26345608aab16222bdc5e08bef1cda39846fe480999ea410c4108025101233d479f8f0d8d3a05cc7c68ac5155e29f47868e509f1b1a740b98c6d08b2440474e4f578aca25ca79fc4510d4612f45628aaf14fa10845f783490466))) (q (ReplayFast.packedGroup 6 0x1c244234dd5892e3752266c7d3112d06be7aa81af0fba423464c909f1932133484c41af9eaa209480281af0e26343c25781e303ce07a45c3841d06021a7c22b807d0376035c84341af9eaa32644129005211e41ec84881af0fbe410484fd0831071426683e8838835f285c7a48d25202a06bc1cb5091a11e0aca83dcf5520f5423e05081910d3a1a842da8b8716821b2420d81bd1f4e421e843859b00460ba2843c59705ca026a83dcadd15c22ad454383ff15d93d5641290050fd237343f38f550e1242127aac85f0fd2211c3ed90c30932127a65cc6711ea90ae615c87e919710ae643382b9108d418e16282c106320a5a802c94915d133b61f38cec9dc719b47714949a00a2524679c6f10dea33ca81fc9770f5e19b42fa8ce9203b015c772497790de0f3410883e90ce2360c3d88d011eaa05c40b781111e9203d419d848712ed33ce8428aeb19e61d5480e4cf587ce33d4674501d8fbe410261bc86b0f5e17d461b4d2b90da0f9c1a185db0e2607a46954fa195561fcc7e24949a00a407454f903f15ba2bac4a485db1f421c4a81fc7070e121fa484249478032007400d8946a04b0e6c50183610472220280ed0051b9a2a7c80e8c990d962ad473c8aeca03b1f6c40b9040a0372ad442d8ae0a0230cf412a8dac8f2719bc2fa8792a00b03cc5744e45909a3912054c85b015123ee3c288fa9fff21748ea4dd980aa3762633c79118cd3fe638b90049c8b362c72245df9b16177a16dc84d05b53fd642a915081530ec40544cf590e233d27d3c1931f4d37663348dd89deb215c77a405b906a016a2b4c3c70ad124be49783cc88a702bc2294f9390da3e4a7e9c26f1fa5286e3bf8a1a9f371e0c74a4425813e10927c8c74b054d169637f85a493cf0cf44f344118e9e10426e2c34922c92e063268b808c7719646e240338c7600ca5f3c65d17cd39362fa8f909a4f0edc7264b3b87ea349a4c3c35b1675164e052859289e313c44c34dad87ca36b27bdc0ad015e12ea41fc469107d3de613a8c069b7702fc8be4d8d8c623e6c31b4d4d8ba215e2635cc6b161d34be40688a10bed03ce40b80f2986b2b844268aec92e7211c3f387e912e530ae64e82c2972717f4615494995da2b84543884d1291268e33889a287c719c41f1882a93470fac41540f381e62baa4bfca9714c244f45c943df90d617d41ef882a879b21bc33883e9105503ce07983cd18690f7e1ef873f0e6e06e40ec82128d231fa47e243df90d617d4413873702ca3ba42bc84ef22690f364358ae5079a0f4c7c983df07ce0fa46af8f570d222b721e6ca9f156a0f346dd8d4c879b2a7c57183cd153e268c5718a9f07c60fac4bf43cd879a0f5c4bf4c35953e03cc0eb886b105630d4338866d00b2206c67a8ae31036363267ac34305860b141158fdf1a5e136a61ac0f3186a33d455a8d4d9ef62bb267ac8610fb61f9c24d849d00ed30d607981d710d620ac338865713450e9622d83a493472ad4519916f150e2b741d2c34f074a2dd24b9c65b0dda07840f289730d4103ce07987db10ef41046e64077803200747bc8d4d00fa16d403b40f3903603cc7fa8877155e2cd4562914114fa268c34e487795da206c0798ff5153e2ad4536834908c21a740b98c3481e7206c079839907ce21dc58a8b0d154a29cc4dd8a5681e73fd407981d710da20ac32d869d0d323e344cd863702423dac44f84870baa3d220d7c45906ed03ce67a8aea81a7034c0d780f29feb3fd443688490d46478a7facff90d462a7c64c8ff49ff3206c0eb8ff907ce21dc5704ff99fe60d0c570881b10ed378e5628de314f93fd68898aea98d72c3452b8c6b15193fce7f981bf0372136a7f9c6c91f9716e44064fbf9b3221347de90a31642314c5314d6f955235bc5934fbd8852428a43bcaeb153e21dc5764f958f1229626aacd55155d3e3634e8699133643ca7a8c325052d3cfe5578b35162a290c5628a7d2282378a6d4d16b16411e9e00c8da883af075c40c87a715c93bae8488aa89adf2ca45878877909a36623d3c1d7103221dc3ed8aed03ae206457581d71032075c3d38d6f15c5395679f892e9adf075c7758d6f1caa2a7c3d8897f94a225fc5364d6f953e075c3d7869110361ec47a88d5f125e3e345298a891ade28d27c6c7b11eaf294454391df14da4734519492f90d61ebc3d88d0107d20844338816f0e7e3d540f2892e9ea33cfc3d88d8d94a229b47b18a330852363279fc3d30f5e1ec468082110ce205bc0b8898302221aec07a4f2f8456011a775d0d91dd515a681285688bc317843184eeb83ae21dc3ed87b11036442272ac81b03ad35be23883a91ca933d65708add13562bb243bc1d71032075c3d390428ebf213c55e452f8a5e2a7a348c657183e1786317899b1c2d14c62988b22893f006400e8d6e83af33d40eb442190ba2afa0ebc0b5109200943be88770842178424f86911dd6075c72d8f0d18da1d7c7364eeb8d22127c40e87b69cdb2bec42b8af098db2a5c42b8a8c8ebf1d7c42b8eeb16591d7e52b875f16211a4601280b510ee178424f84210efa31b43d48ae51e5e32d47368aab15ee1a445494e6d9ff22a7c65a86911acd31b643b80b50efa009421085e1093e3cbc42b8e6d16222a945878af118da2a32797caaf15f62c9c5968a971dd71d7c5304e6d804a02d443b88591cda2afc3f487e70b4a) (q (ReplayFast.packedGroup 6 0x401437682110b961cfa109c013035e1bbc32b8631102e084c3d783de863306440f28b46842706bc00986ef19d6195c318881710363924687899b0d461a840c88213200a268c83285e915d60c64219897286331d7c68b4213802606bc3778ceb13361a840c886571a1e1aec351851f0c62205c7248df1042621ac832873f196a17b41a285e906322ad46188aec86331db459341af9036004c0d7831907361bc437a903f102e206c5b6897717950e6e0d78013102e3e4c0d783191036004c1cd8d01125e2f2a1cdc1af102e206c5b680128633004c437847f07a6220c1c7831907361bc437a919e86330c7c18c841d09b20844263439b87a611fc009881b073639541e641af802633cc0d7434599720d120d7c1af0bed0e6e5a384c707210d167a48344835f205c40d80130fba06bc3ef862b13462bac1cd885f1e42116443149a390d61ec44d1462b8fba18ac7908459197b29244318bd0835f004c3ef81af210932e61eb83a298d717442b84c5390de19b467683cd20392f4657e8a9914fe1cd45224a49966a2a5c562846721a117a62f48a4915a12f2e5438a6d068e2b747ab8ae4925f24bc37a83ea96db21ac3d88cf513460162524cf95163125ce55f8a4d1582328c541475fa3ba20cc3e3875e87372b1c5908a9914fe298c219839b068e314a431d1431075217e6fd87a722c6289a349cf97221918ae511901520563c244a18f851c710fae1f4821119710d161eb8bd106f60e4210ac1c7096d06be0c8849306023e5c63d4013835e004c38180f310c6206c10a885f12e644a442342b3890a211a10ac0a3211d004e0d78345002603cc38087051c92206c40b83eb0cb608546748693056635bc315884d18d51a4e6b791171b32292c5538a810f06328c3ef8aaa87d7205c40d8e49035e004c07987050e020d1410a83eb1ade442465e869315622c5c5318b3515320e747df4693997a18ac4268aa5151a295c5868fbd1dcd18ae65e8a9714c20e7452443eb87ce33a41a187b10cbe0164615421590da0f4c3498215142e408a10ac33b090e08520c5c7c7026326344ea8a1916d5048e4c289cd14222daa009c0130bed005602480450c6d004e00a8345035e004c32d8d8302461c0438283eb03161a5c4e341238c623b7c84c8bd702622d1c00f8483024504c685380d123e212047d34013826200541a281af102e004c380870507d6062c34b89a683171c1438091f109020062009c1af1f1a2d04315818b00460b9484387dd04c6152411890f3052a004c0c4418b835e062c2c790f11e6201220c5c1af03163e32098c81b035e0d141f3881716da1c04382813107ce33a41a187b10cbe016416182c506f6285c18f827d1fbe10525b6c1af068a0f9c00a8b6d035e0d141f381318cb604c25b6cf8d10da0d0c3d88ff28b6b028c050819101360bb417485b51d9d18ae8f88193090612045b686ec83171b240c586a11b1a165c0224015802a0d1423f881707a62bac1c790411746163c5e3888e802b06bc1a283d31106048423f89db071e18ac1d18953142e00542c886a10d32062c36485b910da0d0c3d8880c868b06bc1a280f30d96206c5e58c99102e1c1479d904121de2cd279dcc991e7632648d786a312f214647f589a69e77336459a4bcb9932206c1a28bcb22111a4e08c83d90d26369a5e5c1af068a03cc382870107ae2f2c1418f3b071d3cfe8208f3e9e770ca45e5c4a1233d21de19c840185060b0a1a2c81710360d140d7865b0802410a0c4c18908350fae3ef90f8868b0fac1a291b51ab50d161a285f7902e21da1a2c81b035e43ac38087050fbe3cec87c801b003220a42fb431d901a0c741a243eb95da06bc8769105218e3264610865b10362f2c76f862f0c620fac847853702263d244e3833904fa3592882c1af21da196c40d840188021f7c76f8631211e3d22863c65b07ae18ac86383a31dbe440e0908f48a1db206c87650f1a1e61a82876c81721da410a877cac511a22a5a876c1af21d610063808705080143ae3ef90eaa18f18ac1eb8bd10c6e36341c8827f0d42124c1bd8193218d18ae1eb83a30c563cea875c7dd211e1bb2315c3d7074618aa86cca3f0f8e28ea851c62f0c62426429d90a2a00b18bc318899b2009432e1c18d9d22b1428e5eb8f8b8d423e2c34e4bcb8c623b7c2b68bca8c571c04382862b142e2f4279dc7010e0a43aa1d1c4911e750e6e1cd83a3148d4266317863109e640165eb86a0a0030c1c1314d0f8c5e266c34c4bcb8c623b7c8478122928b04645e5469386f60e4a2fbc045008e0e4a10ac4d909a606dc10a41af95ba20948028f55102e17dc29885f7035e205c41290050d260dfc5718ae714a2477c3c18c068d2717dc0d78817104a401423f83d3071e0994349837f15c62b9c2f48c068d2711fc1e98391071e360c2638b47083a0c046878c708bef205c0d78825200a25145728e490d2621b41a187b107ce34ac7f987dd20021a7403f807b088606443ef880d09b6285c2fb8d6504291a4e5718a51150e0e741a390991b061a4a84cca870e8645dc5644945835e2094802847f07a60e3c1c88ba3128a223c8328d2b1e41424600d90eea10f0b943ef87dd0036064420d89451e4d06be40d81ae8afb3c9c040818b0af932ae50b8f4919563c2283dc30105d12a162968a84835f205c0d74f558fd2217c3f38dd5210a) (ReplayFast.packedGroup 6 0x206405a87e90cd2217c7f0875f0d7e19a410b90910bd615ec02a892f208e0fb406c812b02d524be84b892f12e625fc53e485f8d321a745bb819119fe31ac00d859b0092217c2f889d698d717ac6354bd181aa193c85143a5817212f41d248618cd238ba05ac79d016919e638387092242218220ccd5f0cf212f420c87c71ace20c46b848618e121c1c3f488611d82006c4a587c70a612f2e1ea805510ed24be1a2892e976701547724b3d963e38745304a03a2f61d8220cc41914e90e961d28aae937b2c7c5d08b269147261c59e8a7a8b1728b47d88a2a881b17442798f8a85af0f944514195881a065404082d7030a00720cac07d0b16026c0ca412981aa193c334801f025122965968745163d1cce29c84f488332a3c66184188e072a745538ecb154117865788ecb161914c640e87a68953460c20340d58fb6035221ac3cb0721035638180d5109210d43f482b30e6510d638184350d6e1a645df80d5109214c221ac70301aa157425480d5103210d489344a990321c0c06a8849224e15743f081d70951157642488190566449a06ac0d50aba1c0c3f485e10e671f9c79580768ddb199474d45e190d20aca2aec70301aa1adc34c8bbf10ca14c629885f30bda166c3f48cff03c2211a298c865177e1adc84a873d0cca4692254cfe10d7a2eca21ac7e91379035606a881917950356410855d0e061f8406a87e910ce211c3f3848f0dd9056e19e8d5c81ab03542ae87030fc2056c30285e082b70354351815b103a14c20adc70301aa3f843f0855d0ebe20645938ad9165a2b1453e878507662a5c0ad843504662c7c50182550e6629842548efe8ebf12543af4435958a29f41d98ad90fc22c9c3c2874b1442265430882ef0cfa2a5c1a3815b04660d8c7ae8fe5102a030c452415b952e1f845938ad90f0a29f45628819016a056c22c87331a62327c19f826501f210d20adca970fc22c9c3a58819108e200c3b68c071706147c1328a610c6e18bc8c0815b0579094e19f825305892ece1a08d2e95ab1e14686455d90321f8406a8fe10d7a157405a886706821f9c6cd455d81aa1a8c3f088210ab91d7e1b983010fd21f9c0c88caa8abb20742ae45318a6246ca2aecbd121c6157441987c72191157657b8ad51d962c6a298c83317763e3c86440d58e061f8434c869d133614c431b80d503be1572298c7e90ebe14c44dec70312ef1a7479481e10fce01da298c7030d322ecc2984679958a2a5c53e8aaf08b625da298c75f0e061a740b98821103a14c422c89bc8a631f8440c875f103a32d43f487030d3a1f9c03b853103be323c7298531191e32d44108d5f102a32f433c876d0c2e413265ecafb15b23b2c72b4cb990ce0aca3afc81d0e061a643f4869d032233fc5bb875e991f1dfc3c28ad08ebf1f9c3af4bb3903a389233cc821196a42d46af8b3d102a46ac5d991730b5e20c464780d90352030c3078679025a037c45888870fa61f3c58d4c8f967a24bc1b08f8e98df2c9c57d880915b1308e8ba8d248e0720643818bcb903a425a404c52917951c0e40e87030fc21c1c38487e910121e9c3bf8a2697a332d45938afb15b21e141fe4bcb8f0a39d25c3c4d5231213625b9cb151bc62aba524c18f1f150c2619e84d1055e0c221d2cafb158a0e9454b49bd9f6e44044bb49a3897a35524bbcaaf1ca22b124b9cf8f0f8e3bc24a4c205191d24be58f90c921cd218e3c5878d149d1ffe29c85708c0f385c2cd8f8b00fa3daa094c02103261ffc0948b770c0e035a093c4990322049a430c7070e12007242fc019003a010a3cdcb731f891d7e00d90ce8e6b0a1c1eb86939b5e337a315cf55042515ae0c884990bd1084e2b582130dea1b2c5768aeb186a20e22f4c0a10b6915ae07982130bb615ac2e5c7e5003515ae079879b0426176c819856b0e26150c10d85cb0bd2269a2b5c5db0fca006c2b5451d8b7614722fbcac508ce2a5a2f4c3231845172e3899017206516d683d841c8ad71bd48458019092d084e07987e3042510665798a8f0e6a28ea1aec54519d50bb61e6886f0cda15e46768056842703cc3ec821300461f9400d829183223e2a109c0f304261f64435879b07be125c20c86930d720a447f783410b6a0074241835d19f10a4610980f30f361f641ef84970d2615ac2da82ed09e60a422dac79b01420b5410d8414852315ac079879b04261f641ef849f103640cc3bd87e50322105c22c84930522268c65e456b81e61e6c10987d907be10643518497093e206c20f87e5003a0bb440b819109e62d1c3bd845909260a444d18a490ebe2f4224fd03719d50f7e0c9849f16ed084e07987e3042603cc3cd83de893f26f463743df8436120c40d908e84372e2c819421381e61f8c07983df04364384079879b0426125c20c8b410b6a372a1efc0f307be086e3f28b550035049e093821b03d50f7e87080f30f36084c24b841907be13cc3f282ec892f011c024877a88331a6434e8191206613cc02443df968203cc3cd877b0fca3274174819110362e1c20c439b803a006c00a434594ea0d1c5474213a1c23c843f7801d0036012481941af8bb21dea079c013035e1bcc43080f3092e126440b8dcd0fce1f6c861849e835f004c41281af12921bbc07941af902e004c0d786ef0cae33ac109886f1f261bbc31883191a1e266c35c8f971fde15ac20a847f0902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51612481450035173e31985538e1e01dc38942ad87ca03ac0a8c20b126d043e4f3808081a31ecc068402580ee0092068c10f02a2015406880a3022e081440f8553055a008c71042ad82a20f940688205126e043c08a805502230dbc83140d1821e05441f2805501a225fc1568f490a7614d442f801f02220a5c5cb42ad82a225fc08783e500aa0cdc6d682c304920a0c37981130a6e18b400a40d1821e05441f2805501de0394075814b0b9e034415685770a6a14dc7a4812b08030cdc20045cf8046092440f8bf30036217c29d8e0a855b0344281844b01020cf44eb410f82a20f9402a87a516e6043c7a481578a7a173c2bc410f8f4a0f9402a905b02a2043c0f28205013624dc29c80eb0af215dc2db844b167202020a8c3e500aa25dc3d2905b02a2028c0ab898b0895054602a83e512ee1e945b981510cba19a47a4853d13ee112c5a082ad06e12d063d28b731e9214f440f8b9d0256008428d85eb0ae927de4bb87a500aa27dc5a04b73850a0cdc161498b821e026c29c905e82af05444bb87a507ca015482d815706e2262c7a4810f03ca026c2688539055b0ab43bd4b418a7a179c2ba49f782a225dc3d283e500aa416c28180450cf240824bbc15707ca01541a187b31aca36b411589d7089609244fb80450a0601543d985f112ee15d24fbc3e500aa04443d9824906860b0c193829693af262c16184d107160a5a4c5c0a501420cdc161837b09a125fe1f28055126e15e42bb820b0b6e25ee2259055010125de1f2805512ee044c29d8537022e01146018f4892ef0f9402a8343058636b411586f3198e04441418f490a6a217a379c297014a0284379485f808a04ac396c24904fe0b02379c54b004204aa33cc10f040a348a2b5c3b9069a27da22fc5cf0bb61cfa1efc631022e0e6a1d2c5f918890d5622c82111cf5072e5418a31069e0e9203bc45f0fb601da0c7cf49142e19e205cc17f22f901de1aa87e7031e1fa403b80b9210a169455a40778e5a217c1ef87e9031e1bcc0e5856b00ed072e05c84a710b2072a4b9c7cd0f9e225a4b5c495108d252e00e80190036252a4a6ca4d078228c245bc48d09a50df6194837c8e5b02e457543df90ca063e05c83df031e02e46a98ae08e13081473d456b8e1232fa0c7c18f08bf02e41efc7e101e50e965ba8ab6831f0d543f3818e855f33bc519418f8fb6063a0ebc1171e31063e22f87e9055e0e6c05c83df0ad61f840eb872d024222dc31883a5129a2d044b585370ac23e2c3b2818f1e5e0e5a4b5c0b91852152433d881f0eca008c7ee825a929b048445b8f2321ba1c643b284f31e5e2532396c2af08be1fa41cd856b108e219c1ef80b9039719f40e5456b83ca07840ca88b6873700641cd43df855e1fa422f83df0ad60e6a36ac17f0442101a157c7db055d0ae613782a8855f1b5415c82ae8dab0abc36a845f12d51b563f086d50e5924be6d6822b052d1cb622f81d701722bac5738a9f0f8e2b8c40f80b914da15642148833172a1a8c119869921b61d9236ac0b9055e1f8457290ad150e0dfc6398a50855f0abc1aa42cd95821d2c36a42af8e5a02e459b867d12ea28044df8ae115ba2bac5738ab5153e1f8457290ad17ba1abc3589043055e0ecc69642af88460b343e782af1de91cb649783730fd2117c24a87e70e5924be05c867d10be072e54f916f039515ae2b5819100463e2a42fc7e701721fa422f8dd516aa42123afc2ff05d110d608a84348e5b2d546554707850206ba0e5c97514022bac54f8ae7156a2a1c211834f074e0a743e687cf080a072c1c146d98db23cca22fc7090e0e1fa422f46799c722e6c6fd445f817242121aac0b915d10b362118cd30f9e1f3444982cd102a187c1ab83550cf10b3645d88130bfa2e4c166845e8dab2a6c6c38a688cf314b45b3460b961e1e145674609991e2b4c2aec78b163111765738aeb0f8e03521d2c0b92085035640f8ae28173035405c86f310ca43d205cc7db01710abe5b4845d1c3d04a631e87248173206405c912710920e9435f86bd055e1fa42ae87e7025110663bf8bf7057d10365868857163d0fb60a389e4874b206405c9127074a0abc3f48976874b02e42ae82af903202e489387070e120ae43f48c228173208433c80b921b6182c34c412780aa262a05cc6790fd2049c05c88670fce25dc35f86bd02533c2c39640b9903a0abc0948fe105de1af435f86a3024e1fa433c80d50a9a20641d287e70e5a02e43278c848173272c84b83ed017212f44ca8a2113ba2c545578afb14fa2b1462583b908ba3ffc36a8bfd0c110fb605c84bd16e50e9633c8bd107490abe40e80d50cd204a435e86bf0d46049c3f48679103202d43f389a30e5a218402a857b1002211c7af81db0c1a262a0cac40d0d4104a609384510fd219e440c80d5016a1a6434e81291cb2183c32784c707da1f9c03b818f03c2211c1cb839110060fcc13f82af12f606521f6c0d50cf21a7440c80b5024e1a640948e590c1e193c40e8173083104a6334860f18d603b485b8f6b03c218c442388010fc23dd2093c679103a32e43f486791032035405a83ed125e1afc7f0875f17a204a43f38127212104a606a812910bd24be3f486790d321a745bb81910baa42421f6c6791032035405a866910be0fb40c884990d42211c20688010ae1217e1ef819318d61a821f6c67901aa) (q (ReplayFast.packedGroup 6 0xe43f58a27177232cc03942a18b461a32039c019003600745fb90ab002e288c1b5902b00ee282c03982a11c7101ce49088ff177601e421986ad0d5601cc1af436b802e288c00e801b00323d2450b82f906d50e962fc86e1026e187c273858286d70b5c760415f802e057c5fb90ab1446214c00e801b00323d2450b8063107a14cc4d042f988b2119c82442d797ee2e34855401786d634945fb90ab002e40ac4288839002e40ac1b58d2502bf1b2c36b80438736405200bc36b1a4a2fdc855801b003a006402480431e92285c03b801714163c240af877d06861f841618a2707ca1e143bf8943128e1e9c4d385110aee193c1d2901482bf32a40af8b97128e3d2450b80171e1201dc505836b1a4a2fdc855801b003a00640248c231e92007400d801905ae19a44d3415f972e251c7a48a17002e3c2403b8a0b06d6349414c8bf72156306400e801b0032248447f8039173a250c0238e3900f20e845f980d902be0d8c1b089c705f2405482b8f4d177214b40838b7f10ea1dba5f9cb9717e6251a5cecf0900ee282c6928bf72156006c00e801900923d245ce4c2392862e761d28b9d20292fce7a4836b003a006c00c820b1bb2269a5cbc07714160dac692801b003a00640248f49006640545f9807714160dac6928033202a0e6c3658f49142e005c7848bf72156306400e801b003223fc01c87db12963de47608c230d4e20cc39082fd03e307c42ef436b86d6405400e801b00322e5c32689a6972f0dac5cb9014997317d43d9857898d7006c00e80190092285c3f5877b12961e643a2893a86d731ac8158077141617e47a48a17002e3c24434801d00360064021834319721ecc3cf8947144e14a465e8e3907b60aec1b58ccf12850dae1ed82110b4e0dac0b34cbd99721e7c513801d003600643d5893b0e8631ac8158077141617e403c881499730d0c635902b00ee282c2fc8f49142e005c784886917ee42ac00d801d0032010c16183e51286040c671894718ee32a63f08a2698d72fdc8558c19003a006c00c8043142e30244a38c6b144e1e14294834319520b0c1e783e51e12250c0818ce4995330244a38bf718d6289c60c8025126a282a635c01b003a00640248a17188b1e7c3bd4c09868621c46044c2b8d9634425e4c07f06391ec63d88bc897a319b45e84c1993a62fde40c908497a31ebc61c4b97803a006c87449d38036007400c89a7215618e400d801d003201247a489d30c662e5a4e9cbd1215618e400e801b00322fdc4e389d297ef18e400d801d003201240218bf71806271c8604c038bea15ca5fbc6390036007400c8bf7128619144e3901497ef289c27b801d003600644108e3917ee43043d487b3127632a46fd4bf78036007400c80491e922e425e8d0ab0036007400c80491e922f444a390c10c962fce4d38bdd9722250a5e8d0ab0c72006c00e80190092010c7a485790bea274c5cecbaf134d2e5e00d801d0032012402190c113a617d43ce85789717063c4d0495b803a006c00c895a931732644c54b758caa30625a1c1bf0d8d16de2db85bb0e79044e08b81130b96011224bc62d03ce40ca074c0e9022e40820d7cb430a860a1c3cc81af1f76125c66b8fb9220521be437866d19d92dce03b8b4d8fb62c125a0ca0900ee289259dc81920812ce68468077125d1b1603d86c493ef1f8c7a4498b958a262c54b49e795e22bec3538aee93af0784250498b966a420c031497f89de3c124bdcaed00ee25de6738adc8ac7378459d8562925f2c0458487c71609217e54584671571200659d8c148e6b1be439b4071850601c2389c3011e6a105a387cac714fe2a643958b348de7336c2b1883a8cf3148c2938b4c8ce736d41c983910df61bdc1bd45cf96ce10c444945759b8631e229ac7a30e69130625a84b7065a3582184c1e70aa50ab616182c1067a0982129cb43045712245c540e38a72141c2ba40d180aa0f945b98047068641a46d68a17040a034403d82ff060e095418484db16e20794334816701ea3f243bc88010ae9034602a804706860f948348dad05020344102808104c2038c79785390a0e15d4400870909b607940dd816681c70f94071867881a301fc2f882610a1e1de42ba404787ca0154068825300ce1e945b9905b068641a46d687e3142e08140b380e5008e14e4797414595c603be3bf8ae480cf019c334867307ca03bc28f881f068635941328ae915c6332457240ef81de039412983e500aa1ecc1a182c31b5a08ac02340ef84a6051407780a501a20f944bd8d230f660d0c2f3811117e21304406425381a20f94075820b1a450516068805507ca08140b380a10f660d0c6d6811106d612244a4411187ca015449782c281df0f9402a80ef00320cdc3d98c2a81df1ecc02a83e5028a011e1f2805504a602041f28055068617c46b285750a06011a033c0d107ca01540b682ad05ae039410280670a6a05142e781110de6044429a80d105ae081402a83e502da03bc3d2881f16e6007470546f38f663b942bb85b704a60202088c7b301a20b5c02a83e502da039429a8205028a012429c801d181604422e7c6350a6e429a29ac0d100aa0f940b680e50f660f9402a83430bd60b0c6d68579045614d4023406780aa019c3d98d72849334a4575406781a20b5c102805507ca05b407280670aa60514754805501a20b5c10280670b9d) (ReplayFast.packedGroup 6 0x292440d80f303961e8c161835d00461c1c2e5870500ee084c41486070c610d76079894b0cae1bbc60f849f06ba15b24a5c0770426252a524c0f31036072c29a87a305020a1424bc0f300ee084c52487e3206e2e3c24b480380ee084c079881b03961e8c401882b171f195c4a5cc991e7d072e40d80f30f4601dc10981cb00b2252c1eb82871d7e2e3c2a3830304c1252e6af8ab515da2b745198c83150d072e07980770426330c66d8c990cda14d44a5856315d60e6442781ca99b7330c0798077042614d43794cc380ee2bb2524c01f1492006480b85db198529263828a48998717548784a498042028c52441cb83962a6a24cc49900310a561928294997f34a45f047f18fe21fcc00c4cbd8502238265cc1e7200532de1348dbe8fd71fac56f4cab95fa17e4585452f8a5e2bb2654ccb5102926de53f8b2115622b1c4db8a62992b028c05087f881af035c04d411b891e135a022c11b0089321e75b8b0098d727d44da809298c7084443884da989b1fa41514c398676123426c4c23891e303e3f3801897ef2fdc5f98bf7148e303c52a8c231496295c7118a6098472fdc52b8d7b1afa11fc1cc8a47077228a46d38a530c7a303c52a900701f23d32607cbf714ae01dc5318d7b1afa291c6cc8a4b08fe0e641dc8a291b4e294c36b80771072298a52eca5d0f8e29625fbca471afa0e646bd83b910e228a410886fd17ee294433286c3068213642448c0588be00625fbc2110dfa2fdc00c8489022a135426c8305180a19bc68081670376401c22a4c0584223a648054bf7842217b43a0866514a11bf619d906a85470a8c2d286fc97e7295c42b8a6097bb084433787408b9f009c03a85cf06cd2e8e0bb84048dfb1bf400c4b9d94de360436b8b9b80ee29fa37fc6fd0dfd2e5e2ed85528dff1bfc00c4b918bae079c00c4693850e1e7c3494b8b87aa40e22a3c0230a8d2dfe6598b7791ca0262070c147029202f40704a278fba288e3ef8018942f076c0ec839689f721e427d8b6894170f3c44149cf89223d824e3c0a3014a12824d3c45919bd128e20d841503c2128a4d0c70d0031265e7f7841692b73ddc5bb809a929721246f649478fa220cc50d87d31fed250e172841a927721c476b49318e9a36c200ac48f091a0052493c539124314142b845258df6149224bc633092e18ba47fc1d90e710abe1578ae891f7176c81948d79c9e2ba23f5c6d115c11e9e24184148f37120c00c461b96662be478e8b068c2f29141d68a98813f07a465b409d8f3e235a04dc09b013e027400c4185830a1a7a2b4cfef0906135a298c7e50fc60062232c73d0e7617d433b446394ca291c212c26f19910e6e85f902685af20e459942198c8a318a05bc3cb1b4d01ce33780551971012611c800b004e0d7c0d38d8e80872b1c03b8ab8806f01546da8119189a077410c401d87ca301200dc63d0e41006600b80b72055005e5fb90ab0036007400c80370032285c00d801d1e920124760801712961f1c03987a6802f20e436580431d82006c00c801d05ae288c00b88390d9611644c78927174601fc88789a6802f2fdc00b8dfb003a006c00c89311076116402d84711c7210944d042f986c60d7c0d382fd1e81012617c883a807301340e440158032007400d8997003a006c00c89a7073600541a390fe802b2fdc85580171bf61e1c05b902b10960e6c13784650756005400e801b0032248447f8039102a444477c874f0e9a11dc2318c79009221f2232c8390b8e1dca024d015002e37ec5fb90ab003a006400d826f07560e140248f4901f62f72231cef9181e37ac63c444990220d3462f876e8737007400c801b134200545fb90ab002e37ec05b902b1096248447f8f49142e15a471c83b7089220441cd89310c363fe402d8ffb216236945ec83610336321a224cd8712620e6e23f839686d7203c6394015901e2fdc85580171bf61e1c05b902b1096007400d8019124223fc00a90151bd617f42fd836b0dd6185c8d3436b816e2fdc855902b061b212c41c41078cc230e200acbf7215602dc815884b0036007400c8c21002902de00e801b003201cc49d8ec10f8e1f6c4a5407984de0eac3c3876f10220e141c081d10e9a1dcc73188fb0206041c6348b671d1e38ea039c81d2109005e00d801d0032269c298807306d640ac03b8a0b002e288c14c8bf72156007400d80191d8201e405b83a7171502de00b8a2300e62fdc8558ec110b20dac815807714160a7400c801b003a01e414c892111fe00e43e88f6f0f8e225c4498b691296239c3f5895b144e1d0c1868423126232ac05b83511ced02de3a188cd0486370c3ae881506a602da186c4b50662063e186876e80f3216449088ff00720ecc03c82f517c210cc14e86ab06be38dc44b82391b862052039c01d003600644d38bf721563b041b5902b00e6405403b80171446006c00e801900923d245f58b911a4a273c1cd89430d96312a039cec106d640ac03b8a0b0bf2116400b8a2305322fdc855801d0036006401c8f49142e01cc498879b08460e545cd818f07320f5464a807912860bec40a8e9118d621d45134073802e288c1b5902b00ee282c2fc8459003a006c00c8cab08c61194039894b089201e45de8ca88893006c00c8e390b6a065c03d84491a3d01ce00b8a2317ee42ac1b5902b19560e9c60c80771416006c00e80191242))) (q (ReplayFast.packedGroup 6 0x336c55480a907362ac442587c7155625a421d88330d461ab4551851919c215245c08702936b08e43ae4969953e20745538cdb15521d0c1318aad155e0e6c55885c7153a1e2c4da89f512d21f4c0488a490f8e1a44555492d87420d1c77c439b81520e6c03b8aa301522a7c40e8aa719b62aa43a18263155a171c54e878b1042299c1a388150bf22a8432686f9194e18ba054ca9f103a2a9c66d8aa904c62ab44108a67155e25a44fa89b5154a02a478683a1068e1f447f18d45112624b455887c70fb62aaa496c92d1df2104c659495f8dce257a348c1c3144d171e1318aad0b8e2d8c5588aaf1e1a216454d85a50fce1a425b1c5c704c6339c55645c796e6171c557492d8b6241ba2e3c26306b641dc66d8aa9155a2a9c2e38bb50e2e2d8c5588aa112d227d44da8deb143632ec54d91790766258c419894718d622245c788eb125a1f4435987d3128132ee5da826306b641dc4118661154e2d8c2fa8ab110e21f1c5558a27107208246614b6399be171c5508077154617e45da8cdb15521d0c5b18a6722760e6e432839a976b171c5508cdb155202a41b98bb5156201dc55185f919be1d0c67988148b8f336c5548cbb1562171c5dad077154e098c5568aa510a202a44b489f5136a2abc3e88a1b1a82104c5a48bb516d235145b94bb58fa62aba2e3ccdb155232ec55882630caa171c1b98ce5176a3f0c66c86cb0c6203e48658cf396c6357a5dad077176933ae108887100392ed65578aa70caa21c42fa87c71556289c1048bb48b8f2abc66d8aa904c62ab45409077154e1dfc3a18ceb094e32ec55889f5136a212c50d87c71556289c41c883b0eda070c2e3813c99df21c47834ceb99b62aa465d8ab104c63f0c610865519b62aa41318aad1dbe18bc318851f0a6e048408f8ceb0efe337a675cb990d2e2aaa65dcceb19761be4317863110ca3d7a65dcceb1dc201dc5518aa519da2abc3538a9f10422074553883322f2219c00a87c719763e82672c263155a0e9c6728a9a99db098c7868aac99d7193c54f4ce790962aba672c37304c62ab41d083ad173e299c0238a2e99c738443614cdfa0ee2a9a66dca9f155e207455387c70fb22aaa661c6cb0e7d32be0e8883c990711640d7412583ca0492633c20f1ed51dae408876b0709310610883d109b1307e4f58e85050632ba60cc48b079e134a5f3c64d0e752e3e3c3829914ce27d44da8aa71efa1d0c7cd875d196616b4492896913ea26d455784331862251c1b381a90d652dde0d28b7696e7299c5b1c821153d2d1680c82870f3e36ba524c7d114362daa4d8c46910750e6e0548a810fd21bfc423849d0fce3f12054c0a905132ab4131c819153d02a65578aa515023c3454f8a490d461a9c35786b1154601dc5588b4504c602a46198aa084c701dc7c38ab08153208440e8aa70152098c3f790b884c7098c38087051f89098e34c869d04c617547e24263824218dc66b8543138102a64fa89691e1a2a9c03b8aa50fa62da44738ab1136a2aa450d8b630152098c7e281c31361098e03b8ab113ea26d42df82b1169102a65538f0d14ce2a943e980a501420a241c7839704c60a641e780a91535098e34e8f6b00f601dc1cd82631eee463c08f428985120a0c4474b6380ee30845584b4595022a9454f8aaf14921a9c5518077156228bc5c78f0d1071292654f881d154e20845338aaf1e1a2a94540896913ea29245178b4515622d8c5f08833087210ec3e88b69118a2dcc3908b8f8d961b5c6db8aa096e7071c0fe4b63903a20847868aa50c7a2a8462c851f16c6331c5b6d17910652d8e8a78aa50c7a2a846ef8aa9154e2f9c7868c19199220cc13291790652412a5a2c82114ce3c345f08a9b198e0f442458c41071d292654f881d154e2abc7868aa50f8e2aac5248dbd0fb62ac2524caaf154a3c3454f882114ce192440e8aa70f8e27d43e987d112d235145b48aab136a2dcc5588dd314922d2450d87d91551292636e8f7084a7094c7bf49db87aa25fe32e803692a71bfc423494b839e075483344c184121cf219cc02b06710eee1dd84c088331d0c20c4801904a016a2f4c37310010c66011897e832706342f4418783ce0c6204dc187013506360c6809a823f047c04d40e781ce026a072c0e5013503d60c9809a817702ec04d4021804203d20cbc021032d007e00f8196824b007c092412b803e04aa414ca6118ce2b62401c49d06f51eb629d865d0c690aee12582bb057a1eb402c42a390d21fcc15147ff80aa2d123d8cb09162a1b3457d41b7836e06b44a145f78bee2cd23d1cb15158a07ec52147078306471232dc7ef0cb519d64ed8953013519ce31886370caa1522283c5070ffd196e3f680188c0f068c0d5801a8adb0e841a385478872352a24fc1190ce5125e2fc8dd687cf09bc1ce87831d2d0d760bc8b6a86731a24343819b09c22d8a175c48509a90ade5f08e48843707a410d42ad9c4a32c42e480551a99084e2a382ac83c304545fd41cb81e61e8c03b881b03960f9c43683430fca084c15b886f1a563fcc34e869919ee175426c81e100310ade6748b6d0ce9084e07987e50a6a0d0c43683e719d21e8c32b865b0fc63fcc02c80190f621c143bc90f30d39072e07981cb042637d43828530842703cc40d81cb0a6a1e8c1ae8339092e0d7440182b7067201dc109833f05d62924118435d80b2) (q (ReplayFast.packedGroup 6 0x14828884b0386042c147892f16b220e45c690bb0db6116423b838919ce35145af41058fc242342988105000a4144104887110962d6441c90bb0d9612f439e880d068213ae3619040897b082443888050be615a225ac48319150a3e36888571071099e3f28018820b14c414786cb000a41441338077211a212c082883b08e22d5485d43d796b242ea1c4c19116b50a3e1338077061a4232133cb39061a1f943f18019038624bc082879f14ba31ac3ce900f000a414408586cb0fc2423442586d10dca45b443882091f06339c69c86ad16be20cc20f81a3034e135c26a880b07ba1cfc86c86390dbd041608284830a61041622c879f14ba31ac3f2800520a242ec1a78267020a3054135828f16361f4c22c810b00ee123c49780190b7e04c42168ba2820b2c6c3e9898d21761164828810b0386129403b892f02f2023c1a78405081230541c18831085a089408281d30d161a242758e2a84cf414485d834f08b2042c7c3908d00ee123c49780190b7e099c0bc8383080a10240e988310f7e1a2a133c7c7142226144e687cf069e36cc60a826b04ce33946c8842d08090a3e5c6908c843710ec06e8833034a1cba109ccdf16bd042e3e887cd1635041e2eb85d10d3100f637b86fb003100162988005209a048401e916d0df618dc3f0908d1676425c2988005209a04843bc853c807b1f848468b3b212e212c2988005209a0484644892f17be1de4299883a800b2cec3f0908d0c2214c40e187e3000a15343b390971096321c3e387d30f16275450c89ab1076263c41c916d08b224bc36586e91a562aac2398c79096600f489f879f050e2e2c80c83cf00b2084a01ec47308b2425c42581c306e62974635810b094e016c5af8453086a43640268da0800b1f8c8078693209a0f5c00285390fc24234083887f17a200f402b41078fc24234349904d212e041c86c823d043645b211ec84b1865086e3ce85f50cde249c82041078a721e743f0908d0d2641341eb812d00ae26ac696916c800b403c00283d7020e015c3ce8b3b212e34b43498cf320990776425898e821712f42d78831236642f473c84610dd20a7425a832d19cd041e3ce8c3f020e042c07283cb0722441c298410b820e042c3ce8c3f07ae2d7c0ee8391072e0f441ec828f2366425c00c8859043617d433782070af205844d186a30e72078c06b421ba36621648b68be10d4e410449780e71382035a0eec3d7176a086c8d9916d10b614c424e90cc82171e7461f810b072e0a3c0c980188217124c2984005a01e041c28f81dd000a042c1e583d104361de41cb421b807a425c33785f50a62124c8d98859040e07a424e87390d4646ba085c51f000a00f484b866f0bea041c3ce839107262ed4146837b10063b1c10d820709261ce40b586a301ca2db201ec86b07b237ba002c1070d2641341eb8a5d167645b40968373212e32ec31e9057125e01dc8468ce106ee334c313861f08b200f4064800503a2042c2fd8391116a0f2c456887916be037c69341dd8a3e403c349904d07ae31ac52e90d903ba45b431f8b3b212e32ec82b8001125e01dc8468ce119a6189c30f85c122e600f4064880f0bf61f4c3e8878d047a01b488f875c83bb0f5c02b85f50712188484b8c370cda21ac40c80191dd20774836851a87130f5c02b8389212e188608387e10ef2423429ecf87072d0e262fa866d10d6206431241078d2641341eb81070a3e14f429c877b21b2015c2638389212e188461b866d0bea21ac40c8b910c4b3ba43c787368c4303e4826916d061218fc7c5892f0d9a17e4310438981f2191431285f9125e189c03b86cb211a0e24670477b822a172c5a943898bea17e4820892f0cc21adc39c81d90b96466c5df41078d2641341eb879d187e14c408a81d903ca079c02280570ef61f841c4908d1a4a041c43fd16d19c221364268838820f1e745e885f5020e21fc438850309aa11944068b8f060a3fbc7624d25a09a1e746928d2d820e4102692d08d2366213c67088388d271a4c09085308d272f1482043d787ae40f482643d78fc2423429881c30d260f3c8d983d7212e21641e48b5f07aa43643228be10b5e20ec41c845908d21ba45f68ce701f23092643c54d1096413441d883908b21b2c643907d0dd234ac8a38d2510e2082452c801d079e0a1c02c90689a5706441808f970d39349658d87cd0f9e28444c289cd109620948a38aa71b2e10b402d883316be1a8c1e38ef71bb533e64978c8919f245b22aecc8f0ab9348e38287010031347e45087f89a2f31348284cf399e62ce63f0908c8b832c6c3e687cf14222614669806d123a345c2f185c108da415c59c4d178e3e1a9c49780771356423267fc3410d8533e632690408a8b18cc317811711f5044e2a18545022533d64108b5e99e733841864ce799ca2c6c3e9813099cb1f3c3e3812299c3184436b91a09977103442b919098d731ac65d8cdf9042410266dc66f1d3133663e387d3143229245914cc38dd63e2265dcc6b14ba2d7c1db8ca79676425a635ca6108f629f41db8dcd212d2ed6243848900312e3e438844b09aa134c1078b7386820202556c6f715592d8e5b181df003d2d8e8cd81df032d2ab632685450c5d046e104811a92d31fa437f47039eb220e22e3cdaf071d0e6e3d280248403071c10040a98b8e098c5568a9f104220745578a67154e) (ReplayFast.packedGroup 6 0x323c8078005196a024409c862100ce323c08d916d201e191c669908d02fa001465a8d93117a336404790d902721884033811b22da403c41e8d4108b207448288cd507a2369c826408f827200548468839027218840338c8f023645b48078647011e00548468a1b0f8e071450c8005196a364c25388bd0dba336435881f71ce620cc39381a71b261db441d8551182204f20e2c621000a32d4048408f800a32d43108067191e04e408d916d201e191c6c988bd16361f3c0be908d00ee24bc353883303e2071404786cf0bbd07c658d81390c42019c647811b22da403c0be908d00ee24bc3538833083e219c7c88f7914ba41441a18c18838b2c6c09c862100ce323c08d916d201e191c0be908d00ee24bc35388330f9e001465a8d93117a07140f88720838b04e408d916d00ce403c3108c8f02fa42340858077125e219c36586d30566339c73990ba82fb2c6c3e78a110c42001465a88bd021602446038b99107220ec64483150a463b446278e730621019e08d916d027218840028cb50a9a0054846817d038a1dfc58d89cd1422104c41c883b0da21b7403390d913c60bbc18a83130eea0fec3e042ef8216339c65986b11e1d019e08d916d002a423431081c50efe2c6c09c88390dba104c0028fe90efa05f4826810b00ce086c5af90511a8a3234672428f81ce05b2136c5370a0a218210dc65d00aa2f2c62882051b6a35cc00c41c5802a42342a6811b22da04e42538621000a32d445e810b1b26104c0e28b1b14221f3c41c8c0710762e6436e83151da22224739890f06f204f20e2c11b22da005484681390c42104c2a688bd02161f1c3e98a19043607140e38a490d62068c419421b823645b400a908d0272104c0be904d000a22f432490d9208220845af8d4519b23c6c6a090bb187641420e2ca1b0826071436e8a4919661ac448b91c2838b334c743872482fb046c00a908d19c204e441c401b8d9a1a9c00d401582fa1f9c4338621002a211a0bec6cb023645b403b892f0d4e04e40028cb5117a042c3f480c7209a006e41982fd0035031e38589a0803718f42fc86230c0e006c72588150d120714063889307f205f208dc11b12d204e48aa811b90e204e43108005196a086c3f4826d201e323c14787e70032082408d841f10660ff4351904117ce4132147c62104da323c14790d9201e086c438832b06862974635804d0ba20aa2136c21b10e204e42fa826d068213aa136c7e910e21f9c00c82091e86046a10dc871104a04e42538621000a32d484682ef14ba3fa46c987030436403c2fa83d706822034012883910761dbc5c1892f074609b410f805d0d5a39c409e43d785de086c807887109d50e8e0ea883a843f001465a86211b2622f40858ce719b23e4458d421b800a3fa409c8c6b196a423431087031b26297414790d90e2e209425388bd0216153402687b704360cac62d82a9043e09bc136883910760ff43b681d519ce017433c88a9027a0d5c62b421b851e43643258139000a32d484686210e0621c4085880d1a3e17cc1858329107220ec5c181d520a2339c10d8b5f078e2e3a177c53d07ae083c1048343211a0a3c4388717027218840028cb5117a042c2e085f30bea17b4040825f201e016400c82ef16be15741858d930e06189c50c8b1b0746107c21d84d319b20f3c4969050874704e40028cb5211a18843818d93104a22f431f8025125e251c1d186668c7f0d0c19382bf058608cc1e7896f20a10e8e84681390c4222f44a3847908ea414485d83cf0745189e3e3883910762e6450883fd03aa3b4445486258d5a350a310c00521c517061a1908d10e2209409c8005021620340128839125e1b940ee86e71076413467c87370d4620cc20f84d3079e0f6c8288b5f08ee10ec67343d7868621c409c853d09ae136420f83cf20a20f5c788873c87af04e484685f31fde0f5a29ec459211a04e441d428f90e204e41089041051e46b429e86ed06821a8c2e0862117b6169a310c005104a04e43db88331a3e107c19484d68b834104438828f0dda19947d585ed0d4614f41a081390fd200645ed811a851f25a436591530273212459d9097109632ec846828f06820cec37f813921b2410429ec6c30dd904e62e0900f1676425c425908d19760a3c19580050a7a3fa46358a5d02722d7c424804d18b60aa411f8b190ba309bc68b45c19676425c425908d19760a3c19d86ff06822124275c5f50b8213ac39b428f9676425c002853d1096423465d88490fce1fa437f801904120a3c39f880d0f6e17063309040851f2cec84b8cbb000a212c84687e90fce0064247813916be01dc4978cb5097a42ec1a4828e8a7b2cec84b884b211a1fa459d90971976212c84683430fce04e45af8077125e21240028cb50032082424784d9079e41441a3828f902a17e4766904c82732cec84b884b211a32ec424828f14ba04e4299c48d184504e609c820907131fa4607428f9676425c425908d1976212468b8b3b212e001414c8fe9196a0a3c5c18b18851f2cec84b8005053231ac425908d00ee24bc65d8cb50f8e2c8c137828f102a17e4820904d1a362faa147c0050f8e2c8c50c89d51676425c425908d197622f41a790bb090a3b3403c904c800b00146534213866212e2082d1b310b21a9c5f08212800b001408287e1211a47045c64105820a45b43f0908d0a62)))) (q (q (ReplayFast.packedGroup 6 0x26740438085010601844a8805d00be0fd438b8c0913fa1e843c58a25144e1f641048c5d0e8620543db8a090d66146437a855f124a2efc50289c1043a2e4a3dbc3fd0d06281466e864d03e227c23d6c68310290df604380850106018402e805f1092212c42c8857144a2d044fc8a0d0b4a1e840988745102a17e4502837d0fce3d245f547a18b4a289a3c7c85709611dee1db83a1077227a44f889e50686122c62047798eb23aaa3bac9bf0e5f20744e644e589c61392396c33b10e2084419484d88e4f01fc03d86c68e1727ac4838da68dc70dc4369c81f04b90f8e7cb87b505ba1a542ca83e30839056e02c815a8d9f2a641d58a628d271e54012465f8f3e0092328c65d0ae615ec29f80248c7f1c642a986988c4f38c459045d58e923c5a2b7c2870579158e4438897118221f42708180830b06fc0dd81850b2e035a28dc6b7032231ea287c1a3034e05220b2c02302c90c1e18381bb0101041e1e78c0b0722348c5da81070c6d13be2f7850f0af513365bd8adc87c7273c249801887b316242de431d8fa21332033c7a10cda019c2fa8d83102e0bb402b85310a7215ec8579044860b0f341f4821109b213548388305010206fc0dd87411e7215bc68041658f8a17542cc4159882a124c248801880cf1ebc43585f51792019c33687af10d620ac2fa81591dc61cdc0b282071ae60c6661b801882b30c7440c866d0f5e21ac415806707b20f8c2fa83d7102e42bc18c84ef01e62f445a1815902ca18cc39f845f0a350c7640c80670cda1ebc435882b0bea393477481650e821cfc2eb8bc90ac61f9400c86f50639158e3d7886b0bea19b441580671dd205943a08bc9103203cc18ec6c700f60c7228dc6cb0e2a12bc4db85631081019e2fa886b0f5e19b402b8bd10af613bc03388171032146a0f7c46b03de30022afc6ef0c9a1adc39c86270dde2efc35b864d170245246878bd71ed6157c076860e8c4f1bbc5df86b70c9a07c43178d0f216e157c30741cb8232369c796911b20521eb2009c6570ca2197c694881b002618ac1318c351b31004e6948013102e1f640e546218fb22ca2303c43905f63b722efcc591b6e175c5da8da68ba31bdc00c45c592be3aec65945c19cb21c4a021c6cd0dae010a2aec0df001636ea29ec5290c8635b2275c52915651266892883287f71bfc09c43d7902e0f5a1fcc6ad112d0f5e3ed810b1b99087e194911c83eb042c58f417d902e2cea09cc499108d042e6538015a0820f5c047908d002a18e4324864522da05f4826410582722faa00ac3d703ea023c8468077125e041480786210216087c8b685f510ca198400a86a30e6e1cd437f904d06162ee40808ce6802b00548d98bbb19e904062fc86e30202188a1ebc105201e43648208669002a46cc42c808f211a041480783d722da17d4432882116be2f8435189690e6d0f5e00a91b3011e423403b892f0d4e330467a43a3818e411c0eb8018843f023c8468077125e1a9c00a91b318961b4c047908d00ee24bc35381f5002a46cc42c8105117a042c1df81fb18961b3c67380850e4e248c74341f5811e423403b892f002a46cc42c8e0e811f00548d98859104a04148078621000a32d4047877d004a1ecc381892f14ba257c707821e811f00548d988590c42001465a808f14ba3fa40fa8703043e11ac5c641f5800a023c7f48105201e07d48b685f5002a46cc42c8621196a10dc41990410d461ab4330892f10721db4365851f0d32436c2b8408f83ea45b400a91b3011e0efc1d190d883eb00548d988591362042c209811b201a339a08dc46b1a7d023e3108015236621644d88005196a22f4085808f0efe2c6c50887cf107620e463f846b0236224c6738ed111b6171479b87748237041480780152366042c45e8621011e1dfc58d87cf139a284442c89b110723fd48b685f50d9610dc41990410d461ab43308739125e2efc08d91a4811f0a643108015236621644d88005196a042c6c9870307ae11ac0478ce721b201a402e843703ea2dfa1ebc015236621644d888bd0216435c14e8f6f16d2339c47381c70425023e047829907ae2d7c00a91b310b2001465a86210e0626c4082900f02164704235837919ce40348b643d7802a46cc42c8005196a18843818d931362042c2198be11ef63bbc2358ce7196601a45bb408f802a46cc1ea808e87470414807801523660e641d383b320a22d7c1bcc0550e5a17d433787930af613bc072832b96a605b2188c53712410bbe37b904683e31bec642411b802a46cc42c8105201e1e4c41a8015000a20ec8e08bcb0bb21fe2082c105211a00548d9811b038b11ac777411b8c4200548d98b3b212e2164082908d13621534002855d196a02446c981f10c22042c673805d086e20cc35686b1115220e2082c54d000a2cec84b855d0c4232d40e2810522da21942a680051676425c2ae8015236621643108cb50216046c1df8fd906fa1f9c22c8019053a1db43b781c3093a149c673827520a1046e082916d0df2219486c811b0cb237f210ac34f1951041603b892f1676425c00a810483ef11ac10a41f18a9a001459d90970aba188465a81c587fa41320becbeb0df2219409ccf5f0c5d023e67d905080cf01f42f985bb1db5005665380150d96023c0028cb50c42019c647900f07fa1db4826851f0237436482086530c5d005600a862100ce) (q (ReplayFast.packedGroup 6 0x5e01a801308520d24656836507320364099884920c242a40a08b3305e6005c520839f076a2a5452f83430f5621fa00bc2f3006a004c1a48429195a0d9406c813302822ccc854906110920e6410888b514be186c1ce8a950dfa045400b8ae90bda19947578fab1a02175c28887a90ae122d601a8013026642a4830821105e60d242148cad06ca03640a08b3310920d0c3d5801d11420c741948016863b084445a801c85e700d40098349085232b41b280d902660504599812905e62a5466e839f033602fc18e48b583ca3a94804431d963a00ac06f88af06390bce1a48013006a10a4656836501b204cc0a08b1d215241841cc82f314be0ed452082110c3604543e38881944e2caa30dc16702d619bc68042f3806a004c1a48429195a0d9406c813302822ccc854906110920e641a182f315d2186c43fc8a10c7520ae3418e148c770d0c5da84d90412302400b805910ed186e32f879f0f8e2c1c5928b2b0e8620542fc87f915f10bce00980350266418414c8373069210a4656836501b2050425390a9025a1e841e2845911e642c4456819b1bcd0506854906110920d6c1db83b910962fdc8498a45068618ec3d08bb51142197c3d5879f19562c845d38b2882670d242148365005632b409488330b5e06a4099875502820bcc4438e6f1162186c1dc88150f7a379c203480580260d2440a805b0f7a3bb23d6c35b076e2fdc1d0880485e70d24214836505e6101c05f842b039a11640998833035232b41ad861b076e2fbc1d083b917ee037c45588bb02fe19f425887ad100b2a345418ceb14591eb640e8a33156a09243d0c3430ea321c4620461b80262ba440e8132808b011400c414182660d242148365106606a465680130252030c30d82f30856101c0e6868302fe22fc45781408c37030c0d485af0056221c458814181be0ee47514133869210a41b28833035216bc0158cad006a004c094810b0ea2030c3d080df07720e7c0a083b102660ed44ec8b33163a2ba454a8ac314be1f4c0af84051b2e1eb433e8d770c361fe632687c583e2289a3d6c4131c29057e44388c10d4605cc3418e1502fe2c1c38b81c30a321a7470189790aa6057c08f8c0a8f4310a441985af006a04a41a488ab116222ec44387d305e610ac590840708ea1a0c0bf4751869210a41b28833035216bc0158cad002604a440a87510772036c4ec8efd16391d461a4881502161ee42148365106606a42d7802b02521d444e68e6f05e61f642038b19017e1d3c3a688808ea310a441981a90b5e00ac09483490fa61d423a9c7171c291d46443889b1162238c2ae44cf885220cc35685af02520d243d684ce8abf3ab477644cf86fa2052084c129085220cc356855f12e500d61ae8077025210a41a487a1106604242678751006a2f345ca8d3512e61d4c4df855f15bd1d4e0848223099d00d6432835b07320edc5fb83430fce1fa400c848f0069088e3dc82228abf16bc09484290692157c3d688148ea3042426787b90216004c751473598721bfa084c01302122ba43ed8223903a042a084c735021210a43d088330b5e04a41a483b317de20545e683611a6a181c71b8223112e39bc5de87510f7a101c05f887d0fc2274239ac10906921cd22afc7530f9e157a39ac7db0fc22b045de8abe821310a43d088330d460d7443280770f8a2ad455c85f9156e1be43268beb0e6a1cec2f681d902111f1621487a1106616bc1ae8717002604a41a487c515d20ecc5f78bcd1a6a0bec70a8897137e1eb23e2c7a106ba21943e281058df2193408247c586ba1c5c03b80130f8a10a441985af02520d241d98bef179a34d417d8e15112e17e44e187ac8f8b2c1c2fc8af88f430d7403b801306921e843f087f90f8a1f9c5748beb043e3f623fcc7e70fd200643f087a106ba01dc009834910b2201410f848f157e2ad45de8beb0ff120161ae88038fd221944a947f98f6e17e455b47c58f8a2c1a3dbcb0710b22ae23d0c013099e1f6c59588591581133e267810b0f420d72267c35d103a1e84573435d8f6e133c71942cb802626444ec81291dda42c4165817706b91ede00980770f6e1efc42b912710920d243ed8b2b0fce1fe23e2caf90f8a2c923fccdf3108e1f8459287e91aea2be43e2c5f917791efe583885715fd1ede2678077085220cc124881d13bd157e6d987bd0abd1eb63418dc3044237122afcd91080d133e3aa830486fb0bec80f87788027206440b801315da0c163ed810a8027206400980f3099e356a009c37d156a0c1441a8adf0692205c5718013102a1d143ec8ae6860b356c572837d106a0d243a18815156a2b7c009c97708520d241ad801317b230d432b8ce91ec629446568365073a0ed406c8a870c7628ca009c86d12ee10a41a4835b07ea09243418013080a33a422c8f6314a20c147538cac86fb0d242308c312162356c3aa810b0fb2206457280f30e861eb456f421d98621184858819f0b5e213c1a4810d102a1c5c34186b2825328040948819143904a6030805d010a021c02f80831d3e048c50080af015a10a41a4837d025227e41d984ba8253018402e8085010e017c0418e9f02460d24500837d085220cc35180151c2627a410e8a0d0d4e28245a08a27141a02b405884290e32163c2af8a050dae04a22afc0a107ea348c501869d00f605cc7b58cdd020e27c210ec6a31402) (ReplayFast.packedGroup 6 0xd40039061085220cc2d7801705f600b409483491586118477690b10442067c44d8887127a24ac00e88150d06002414c821c803b0bec3ac87bd0fa9001e00b802d046600d4009835b07ea022c003805b109242a4108808914be0d0c1f2801d18c611648388eed2162088417880b9163a09143d588c911420af46d6837b03d20424099817b160e2ba40a0c6b70dd904ce108801d06860f943d582bd11420dec0f481c311760b14631831d02fe06ec0b1867d19021cea084c9d902ea05dc5b38b070eca137428a86b71f5d02e6009821114be007422c90b102e60f941a1801704660d6c3aa8109017206640bb8b07212e050445082bd1d4a2ed41bd821f0fb240240f48f51177e1dda084c4592162004c1a480cd1752205205cc0170026084452f801d08b23bb41788221216200d44ec812906920fd405c810903860232084c21114be007419283e5068627641bd84a51142287c1c58141056a21d40b78e93102a19944bb40b98026297c1f2801704660d0c4ec812906920af40a08b0702f202363e885128113004c00b80070595016e009800713b2022c00b802d025210a441982fb0b5e022402d8eed0442023414c823f1cde005c0168429106616bc17d8129006a004c1ad81090ea6459a046c429106616bc00b82fb005a04a444b801313b20d241be84cf0012205202dc017005a10a441985af05f604a404580070112221c47a88b1002604b4253834908e2016c1be83c513590226009842906920d6c1fa81990d62067c69a8b13080a0e64438821108b22e1a003c08b094e005c119801308520d241ad884b10660bec2d780070d621ab40cf8d3506ca10146e2839917ee116411083430f5a1d444e48aff0cbe369c1628dad07f22bc40258acf167e182c0838b0d048a1d9446784f7123612aa003c84b085220cc2d7801705f600b40948349110e225c44d88c1119a238c099810d05320df440a800705e6002400582210806101c23a817e8013005c17d8429106616bc094802d1136238c44b88cd110e23041a482450f8e45f4066817f011a07342af4007800e022400489c9048a1e3c3e380b88267212c38b83650445041e17d802d0f8e1d648be881511c617f42fd88848117004c214808b211204cc0868299020e057c25889c905e5057e2148013211220cc08682990b5e005c17d802d02520d2451b8aff077234f47488887112e057c46088cd0f8e1572083c08b026619f40838755103a004c844810d053210a441985af002e0bec016812906922b8451985191a8a0ee47488973110e2334460855d848a3c6c36a4519885228cc1dc8e9102bd041e009808b2112042c3dc867d0266043414c8429106616bc00b82fb005a04a41a48107145a0d8469a888711360df445888e3102a1574061815e820f004c0459089085220cc351810b0a321ee4099810d0cbe19f41a185af002e0bec016823302520d241e782bd04fe02ec0af89a5147228ec6a282390eb2225c43e88150bf628d408f810682bf10a441985af002e0bec016812906920ee469e88871136385473788c111c608e48be8f1b02fd04ce009808b211210a441985af0d46005c17d802d046600d409483491aee2c4c33e81411a8a2ba444d88e30266297c1be8343102a15bc54a83cf058a0af402c827f19fa2c7484b82390f8e14648be80bb02bd15be00b802d085220cc2d782fb0252221c460801306b60fd466e80cd02fe252c68843f9879e15ba099c35b0532459a045c01700260fe4165801307f22904045813314be186c54a839f0ae9186e43883cf0c7515d61fc8013148210a41a48ae91d2234f40458133002e04a454a8cdd08e23bb411082f114be0d0c4ec82331812016415f8c9d0386144c3e88dfe8a2700b4443889706fa230443e88150bfe05fa1fcc08b02661c5c214884b10660d941fc85119a6a088a1fcc87106b60e64516863b17ed088e1a48129002e00b421488330b5e0df440a82fb1136238c38b8e1505e61a0c00489bf044645f21b2c01710960bec21488330b5e00b40948e1310020edc8588d351cde20ac402408b8e2e0d94425808b100220ea045c84b0026022c4d28a2905e6197c51b42f3802e0bec21488330b5e00b409484cf07f1022e00b884b05f610a441985af005a04a41a483b91a7a0bcc70a88970116133a1b2c017005a004c0948429069227640a08b0706ca297c3d5879f163a2c94120823912621d0c40a87d11b86364446f87c722f90d960098017059721cc57441418d26197c7808b1c826704cc38b83650a22004c4ec85bf014620b40a08b070a2605dc16587d11c09144e00b802d025210a41a484051b8a20dc23a8473044215d434442cb802e0bec00989d9005a04a41654511802627642df80a3002e00b40948429106616bc17d8141160e1ab4165cd97059622021b2c5bf002e00b400981290852212c41985af05f6050417989a5146e04243568e6f112e08fc26742f3802e212c17d8429106616bc3be802d002604a41a483b91a7a3854340847500b6365c239837d1b2626a43cf8c5c82831a4c01287ed021504ce4388717002e08cc09988a106861f742ed810b0282005c42582fb085220cc2d7802d02520d245198a510772200469e8ffb1c2904ce0098ae90026005c119813314be08fc58e85db028317b443888a10eca0d0428986c312760202099c5ed19dd))) (q (ReplayFast.packedGroup 6 0x2ac056814113ca192409489f50b56051a0a0c857015a02c40ec817b144a05fc39240898d9a1b5c5a04037820e27a41cc8089141a08744fc83bf074e27944f881410c7218f43238a05006e27f20a0c21d13f20e9c4f88141144a01dc1d989ed077e27940448a0d10ba088450280b713d6126c8278db7049205d2110c141168208744fc8089141a217405680b10d9a1c920a0c21d13f20224506885d015a02c411081411409088610e89f9076627b41d389f1077e27940448399020e27a404380850106018402e805f13d60a1c62e82210f0a25fc4fe42218106021402f808700ba018408389e9043a27e41d389f1077e27941d989ed13d60a1c62e8399128a0a0c13280b708b220d40448a0d10ba02b40588c0714322fd43928e4b14121b2c351895b13ae1a7210eca2100b627b41d089f1077227940448a0d10ae05ec512821d02ff05fc500421d8112283402d89ed077227941d089f110ae362c0ecc10713d2191c0ec87b313f9076608389e90c7a191c502821b13f905fe36586d71c1905ee08389e9068620d44338c191682107c258417990ae1a9c72541758112392c50640898732041c4f4808913e20eb41d389e513f208446758459144205d45c68a2482eb21c461c8c22811305d404489e482ef1eac5d2417582ea0e6402d89ed076627e4412810713d2021c042808300c2017402f834310e233ac631877b08b211fc5da841f144a27d445083490f561e7c32f812318ba28243a18d87080a1a1441e417580b627b41d989f910921dec512884b144102261dc808882c70cf413f90fa82831b5c39241079b0a287408383b7011104ce0038088821b27b400389f4820f020c042805f010e0174030810d18ba02bc0558d85143a1e1c0998a21055209bc4f8826510962e3441c86cb02c6184411e86e1141a282408389e502ea27e44388141235a12fc2b2417588b204c48f489ec820f020c042805f010e0174030810d18ba361450e8787026628840b18a85109620e405780ab055209a44ce80ad12a219140838147017a18745b3876d173224e43a187d482c72804041808500be021c02e8061021a317405780ab1b0a28743c3813314420aa413789f1140a212c41c86cb171a116413280ad1b6e27940b18955028d058e041808500be021c02e8061021a317405780ab1b0a28743c3813314420aa413789f1109620e436582651bba08cc31c864b0c5e18c44fe851f0a6e14ec0908b99023e274c50c82e1046104ce5108d85143a04cc42b8a0d10b227e44248a250106021402f808700ba01840868c5d0f0e02bc0558c4d13e20eac15c415f943a192c32289fd140a28042fa8beb0df2411c5d587e903b2274a099c089144a020c042805f010e0174030810d18ba361450e8787015e02ac1db800702660aa44fa89f104ca12541cb813113f2219c65c82b28267020c042805f010e0174030810d18ba02bc055839d057104c62198f7a821b017c0438061010a017404187d9021304c451087c71d41041e05580ad0782052207fc859144102ce40f810a811b040c0a3408b913e2d8a044c9ed00b720845004035889e1c8200ec209144d005e1ee8c62801714a4081839f012a333c290853d016608d2004c5c909e1001e01a800700262ccc0048e1b14c5002601a801305320074004808920c2088a004c01d053200d400980071666005c016812908520d2458b90a90f1e20cc17d85af110e0df4460881500b6002400582210951022601a8007068600740098b33002e04a41a4835b10e202241dc9093148a1e845da845911423bb4858865f04420bc4585817b020d022601a80070c4e00d40038429002e08cc009834906c2022405f88710686007409482410472041c0458a4507ca33ac45082bd08b22ed413283811531022e1a48129002600d400b8007003a08e42148361011202fc1208107046630241a1829913c204b402c82c5057e0f3c1328a99012a03fc046408988520d2400e8035000e004c5998017025210146e2845904420c4c1788ceb148a3a445768089020e3024104845919d60d0c016823315b6016416282bf079e2a64237808b15fa193470c826513c21e2c04a80f902122ca41408285202e18ca084c6791695041e4f0802d0cbe1eac3cf8109161502266758a4515da3a44438834313c200b426c83cf1532022458581070f561e7c084cb21165224c46f44107846630241a180591c322ccc3aa84190c42042a044c8710686197c45080888173198474c408b948a040c1198059057e099404a40898d6e291443883430466302402c82bf04ca327437a873b0c9a437c57e401d806a001c009842906920074424906121520d0c044836117fa066c52283550809022601a800700260074830834321522124599835b0772424c52287a108b22ed485888a102ee197c585401d806a001c0098b3308520d241ad88331ce6067c69a8b17080a0ee48c5909308b21e845224007811200742148013006a001c830883306b63fe46be810d06ca1442044c01d0852004c01a800720c220cc00b834907ea0a64044819f1a6a10146e283990772261c1d98459044228c455a89b91b4e2adc083881d228d02260098035000e418421488330b5e005c17d802d02520d24443837d1182205402d847508c226e4179800900161b5202dc4291066005c77690b104421a0c004401d8026) (q (ReplayFast.packedGroup 6 0x2a2099c0350a7e147c41280b5020e082c03b9053008e0f74099844b01020dc412c814181523fa45ac8c26826700d429f851f104a02d4083820b0cba414c02385f102661b2c31881530ca216cc2dd8ec2826701dc40f80a91fd23444613412980ee42a405a81070cba04a42f885790263054c31941298416197441083dd08961b24040812906e2093431981531ed6351c6b4857682531974086c14b0c65041e10280af020e348c05641078882011c1ee84810312105416a82e305be15f437180f502ba417a057c4410a6e14ec00c84810312105416f80f4815b197431740358112414c056882100ee011c1ee812d094e041c0578249021204340988459091a123c00c8a9f007e00dc2df8825166e25dc2a68c150fc63f4468586d9026632cc48b812900d6068c01a4129807e231c0948720826709ac13a8a5a826301dc086841f10ce135426982050676303a084c86700ee0f742208be5090a042444f84d3040a0d040cb801f01ca1b8a094cadf0d9a2b82086c24923c902be1ee80ae820f02b482983dd015e041a084c44105d5041e41080471cda25d408387e11cb5041e01b803f00f22fca056c821015a2bb441290a91ab102b643880ac81ff11646c440ad815a17bc5ee86c1042219bc39f86cb15d60c3457640ad8cde112c41080ff0422011c1ee85f51d3202b4363881f01d6041a07fc0ff2361041e1b8816b0b0241cc20d40ff87ba1bc437a872d003102c62408415062e1342044c82101120eac54340af90d2084439a91ac815b19bc10888711f561cb426a80ab0dfe31540f48714815717d47d5872d00790226410804714a101861088cda807f018401f89cc810f1fa400c403f93ba00fc4e887d90f8e2752042c6a31861020e663853080e31e9429f865d0a8901061ea8944807f38244ec803f0efe1dd201fc9bf007e01045a5872e80c320744df405f897e2b7202ecb9d14e5016e17282dd031a060c2c680808077028405181590945004e13180131c9100a601b802900762daa01bc0371b0a287201bc03700be01840418085010e0174084403780be01840418085010e017474f8123006e09943ec906f18b900de500881d00be01840418085010e0174091803700b627c40a08a0d1442212c5128b4102be27d41a780891bee2814326807081131d0c3f08a1480e300dc0a08a0d1096289442c89f910921be44b8862e806f28047008a21006e021c042808300c2017402f87d9031500de038821d015e27f401b864b13ca280431c8089141a041c4f483e504220d0c631808d1fde112c0868a20811b1b0475a4071815e27f401b864b13ca0224506805b13e2116408389e919d604cc4fc4037815e27f4041808500be021c02e806118ba1e140448a0d00b627c404680ff144a057c4fa803708b2116c05689f8806f016c4f88089141a03fc512815f13ea0d3c0388a050df202bc4fe8785016202ac01b855b0a3e326c1c140ff815e27f43c2817b13f221ec056c0af006e3af427b89fd016202ac2ad851f00e228140448a0d00b627c408389e9015a33ac1a1887113ca01640a482bf0586036411983db13da25bc20f8a0109ae193431787290c1d0236041808500be021c02e806118ba02bc4fe8785016202ac01b855b0a3e01c45028089141a016c4f8810713d202b43d5812301fe280436586f90c9a289431980f900c620f40a389f908b233ac4f24071815e27f43208611020e27a40558087010a020c030805d0162017c03881230f1615942ad851f188901c605789fd0c820224506810713d202ac058807113ca04a42ad8785142a1f84512883b02f611640464129820e27a428f852920622852044c089015e27f43238d8b0d963a8407fca05015e27f401b80ab015a02c43c5855b1402147c3178653025218da057c131141a03fc0578a15020e27a44708a05011318f40448d8a826302bc50a8531015e28543f08a2501fe04c4438817b13f104c608389e9015e28543f08a250bea03fc01b80ab015a05ec4fc817504122794098883900e2051c3658a0501f22dd2098c6390c8a1cfc37d8a0481ff02bc50a81d90fc22892057c0af0282283408389e9181203fa057c13113f202bc506817b1682289450081790c9218f44f28a050fd20e8a0bcca0d02f228820bdc05b13e2119c0bf40af815e27e20afc8650fd21f9c1fd40af80b627c401b80af015a12e4099c45908ce200c5124131820e27a40ba89e5026627d43b38037015602b40af80f90262051a0afc10713d205d44f280ad0162057c506817b0e4a01c43658a051a0628020afc9e5020e27a43d9882510e217d411186390c8a057c5008a05144a0c445f18220844727940388a050caa2f8c7e78a01144a0c44110c8390d9619ca0bac34302e904ce0998a20826305ec098421d82fe27e20ecc10713d221444298a0d181227e20bfc03721ad05ee08389e90686191c32489fd13ca05d61f28d6482633024506409b81360202046cceb13f101c602d89f1006e02ac056808c80b7016c03880ff81fe27e202dc07113f2016c4f68037026228820a0c857144101c674f8070825303e41f6407180e228940948a0d00b627b40ba847f028105d608389e9079e2884438810713d20d0c26c8209144e023a038c129141a041c4f4805b13da21a403886ff056605064fa8007144104a6510810713d20f3c02d89ed006e) (ReplayFast.packedGroup 6 0xf5410b808117a61414181827f16a60a3a181c2c106060b0a10bc50d0bce15ea002c825167e0e6c31c8b3713960fec02a83d5000a00642008216800b20944e5807715fa2cdc002820515422adc2308eef15f50fee35f80ed07f206b4101869d1c06154a1fcc3d5126d0fb63db8b0886f31ecc1bc439d847e0d1c1ce835e82cb01fc1a082dd02ca4352045c3d3110611fc045902e878b0ad407f43bb90322b7a1d4cf9f172d0e964d78f3c8747081c7d18168871b1bf400c438b814602842a48023052d0e0e1c18582870f01fc362438391de054a1bec8af02490dbe4038a7e86db2bec3268b14832b08ec21c896e830f3c9c0c44185965629e41d08a92800b0a4401181910142061c0028483168e0db42da400580ee146c0c388210522008c40e8191030a07a4249869d071a0654302862f192a01dc00241858322028418084170b6a061422b42918a36064403b829106de1a743b086a306020b740f28493090600ec64c841f0c0a18c4419898a86e32ccc590906f16510dbe14881e903ce0db63b1836d0e310a4640c80a30522207428d807722ad0016002898a86db064420b83010b1e47140c2808086cb1f3c3e680fe86ab2c4c57c907f0d9a01dc583433d9af6297c7308a94867305ac0a6433594de17e4538431d9a322b9218bc14b01fd040e7f784d2806f040c1d48386801700dc0054313806e39ba01fc03f006e158a17cc03f006e171209ec03f006e04f2179c037007e2922178c03f006e0ce2175c037007e13ea024c03700910b9601b803f0b9d0b8601f80370cf10b6e01b844885ab00dc01f83a4859700fc01b83ba857300dc17c4039807e00dc01c42b5807e2e4a159c03f204909ae01b8dc084d300dc01f82da84c700fc229425d806e00fc4544259806e00fc7fa41c9806e00fc0e44251807e3c0a126c03f006e372211ac0370879088e01b803f1fad04de01f8037026d088601f8dc2843b00dc6274215806e31a20ecc03f006e391a0ebc037007e365a0cbc0371c29062e01f80371171060e01f88c682ff00fc722417b807e00dc70f4011807e00420bcc03f10f105ae01f887c82bb00fc5b34153807e00dc5a4414d807e00dc63c414b806e00fc6594149807e00dc4444141807e00dc44c4093807e00dc0494133806e221a098c037113501b601b806c824b00dc44b410d806e2da207fc037112503a601b8c5e80872aec0218ab6816b1e241fe40b18bb61c52057c8631b722962056c393024a0e3a03cc037007e01e2055cb0f08422c92044d169165100d6044803507ba025e32e80aa8113025c220841f006a208405782490cba414c044804707ba209440f836d0152041c1a780e9015a05b405880f9003202d43f490a8816b20cc1c28a6104de2c9a056c41f0cba03a40588019015a054c31887e90e2102c605488251dc23b7c85486cb1066344459a40ad904a006409981310c5e42a40864097815e00d432e9053008e0f744128097015a0dc4058851f0a7e14ec40f80ff02ba05343188133095e1c3405a413380321c44098c867187103fe03e80ff0c6205bc10287110032219c19d88b681ff147c412811716c600643f48189016902c61ee80ad06e2025c01a88210cba03fc3178633029a02c4099881f1c1640a44c940b18a0641742b940ad812e01fc02386d301620dbc05780350cba0f7408380ad02531fa40634107840a045c0b540b1845a094404b807d015e00d4410865d20a6011c412862f03ae3b7c5ab851f003e006420d80b50a3e02c44078a5118e62b9205ad0a9028102c609487f3042902b62ed8710812f02bc01a865d016a041c05880ad012e081438881311ae5025e05880350cba18cc05680b1006a02bc05a81071042197402383dd022e1c446b985cd029a15c41b8809707ba0dc4057807b06060bfc5b184d108363152056c0b1015a00d2058c035015e041c32e9053008e0f7428f853f0a6e14ec0a480b104160204318814b1a8e09341b840b1904a42a41ee881f028218c408b80b1003105261ee87110c5a08140f4816b09a203ac5b9410787ba041c063848d02f2082c0408335029105e6063848d07ba219c26a4097903e025c12e41078cba18bc0eb817a816b00d432e80b504160814040810702f218bc0bdc53b010d05e6105808107ba031c19a848d0293219c2694107904a42a410280af006a414c02383dd0f3a1ea41a087fb09a6041c3888019015a1204086c51f0281041e29d85db015903fe0868370816b00d432e83dd016a14dc29d8567026605bc0b8811701d600640408335049a429426840b5806a19741ee8825016a2124854862f1872031a05ac0351042197431783dd0d9602d4063848d132502d607f8992815f0f7408380b5089600d432e882500ee42a4057814902f2006419d832909a105e632e87010c5d052608b87050c6902be03b803520a6011c28f853f103e050425a80ae816b041c4128077215202d2099c0e51a8e05aa05ac07f006a19741ee8825016a17c40998441096a02c40578d230ae216ec8e84133806a03a42f88825016a01dc01a865d20a6011c1ee813302d605242b8851f103e05020a4c07d1ed616cc2dd869e826717c441280b500ee197440f81410a3e15e40a6863282532aa455384251495041e4128077215200d432e9053008e02d408381290a3e14fc099814b103e3fa461386311856))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc8d140bd874e0d1c1b082f5193e2e2409280bd12d90a8e1d384671de6018a055c0ab02f70b6c59240ab85323fa458c835b094e3bac0558b270b5e0ebc11f86a3131210cc3e9835f1dba0d9c409834b069a1d7406c81a909ee0bac0928ae50c1e22bc0b5863901be13e426f8ad30546193c5878af5171226cc30f832d02f50b6e40c8ae48157129c41288530156057c59442c5903a2b92160c0f31b990ace2fa86610fd21bfc39f8209181d0a8e330881d163208fc2a683b913121f1c3e987d10416029c2b58b23021a01b407f8abf04a2234c47389090eba13fc00784e5068e2a4475882a323922ca2156c2171796006214bc3c70be617b45da8b8e85230d0c2d340f3903200c640b83d71c4e2b940798ab5052200c47fe8a86806321ac1eb8e27006218e4336865715922b744bb84cd17810a461eb8ae301e62b7c14886ab0d5a389c5728ab5109e25d45288f9b0fa60be407f42959d76052a148c3d71c4e30c455a42319eba0b6a0b8c6e10e8639d47cd8bc31f021a1c2968382804319c40798d0107d23ce41e6821102de05c40f3823100421742130c2e31fcd06f6513810a82e305c44c1873f0e4e06f46cf4247840e04540b7423190d619c41e6821107d205bc118824716e2079c26c880b1f55091e1f4821110d60e341f542318ce208441f4816f1e7221ac05185ed07d63eac3a085d30bae14740de84f50eee2d4a101c0190bda1bdc7b940218422046419d8c6309b240040dd8295064208c40108d4680cf3e4c03386f70405019e3d785f500ce3e4c17685d718a5080e37d831881170f4c23f808b07220e3c2228b63238a273c14941c187a611fc0458391071e110c2228b63083a0c7c63841398fd21f9c0638138836f0ea442341ad8fb2042a033c86f00cd05b6236814b23ad05a627f875c82c707a41bd415783622d8a0aac48f0e11054656785e1161d049e0738d4702d903b607681268257329429f870511f50026408834b069a1d74008911e800b0024412831b138a001431e8639167e2cdc4e5881d161a08fc3c683b7130204b42a689f3002a054410587d30fa2355c098810d025505463ed90a8825723ac4468e8a8013209459b881d001200544f94009801227ca093c3e502a1002600480050c7a18e459f8825166e295c0ab89cb00aa0c6c4e281270c1e03b4040812b02aa2c3c3d285f10af505560aa85e707b105563b380230a961ecc430412b8c1e03b4040881d161a0984073858d09ea1ccc28f8b0f0efe04ac1328b4a825703640958055048d04ae1cc83e507aa2aec3958a8c824f0024002863d0c722cfc4128b3714ae055c18d89c513961434282808101da058c0938055025605540b4412b825605560db8007154904ae1fc893720e604ac1f281c103ca1c1c228412781da066440e8b0d00aa260409682610176049c32d8b0f0e86080c5468347035a466c0aa893703820f9420f8abb102a17ec159415580aa0554123c7b3058106b60b481ad01ad080e1ea8b530725058e41289cb166e002459f850d010203b428280050c7a18e452b881d161a015418d89c502c6049c32d824707aa0caa093c0ed04063e8c09342478fbe0a5a0b1c2650c7a0a0413f8b0f151a1dfc1a383a1070a18545a54009800a18f452b89f3104a2cdc40e8015167e1ecc123807f104a272c59f8055166e18e40b18fc110c200242bc4163800a18f41238aff0bf22cfc4128b37103a2c3418d89c502c614143998b0f0f6a1d0c6c380a882c720944e58b3720b2039c31c8b3f104a272c002863d048e01ec02a81630fb22a344e5833f0fbe1f6c08890a905fe2aea123c07f02ae20944e58b3f00aa2cdc31c839b055a091c6b98894848f18e459f8825166e272c0ab807f07360ab403b8e2913e60c6c4e280050c7a18fc2cb82c5067e0e1c07382471e2a25e46d6829108a10e1e19f8825073601ec02a8163151a1f7c0888ffd15750b1632d8291000e02a2156c81d055a18fc2cd8cb109e62182156c05517a635cc156869882af20944e5815707ca0b1217fce291af2018a162c0050c7a2aec3518825063627145dd89f282af20944e58b3f00aa2cdc31c83fb02ae020428685b90f6615ea0abc401104a272c59f80550c721ecc162815701a10b16002863d08022cfc41289cb0f6640445868055058a0bfc1198639166e2c3c3a1877f13e60e1c682805510c22f4c2a58b6522d9100631c8b3f104a2cdc4e583fb00aa183477d42c58f660cfc16243fb81da06e449b431b904a208459b4005904a272c59b8b3f000a2bec544881d0636294c57983fb0f8e1f6457b43fb95e62bd4137906e866f04c4475431b86362a2440e8af315ea2bec085893315f605d455b8ffd0fb62bf218dc81d0fb2005457d4005904a2cdc4e58639000a20844e28a53076e20745798afb0f1a08fc3e38af704162adc181ccc7144d082e21983671dba03643ae84f71709001659f87b30009058e1ea816d1df6058c5a94005800a209459b89cb167e18e418182c2800b001441289cb167e2cdc31c80ed07f2208410589c5156e404c57d89e717c10b0e02a83d5042e006414182c3066e0c6c0a78efa860720944e58b3f00aa0f5459b863916e204545f68b8b02da2bd440e826504fe2bcc07385051e9615da002c82513962cfc02a83d5166e18e41fd839b10ee085c0028019051f04543ff421780aa) (q (ReplayFast.packedGroup 6 0x9c4164822900a60d2c07041b78712219424e8d4e82fb01543d983d500ee17d433786ff048e1cfc39b857b037216ec15686c6811708841594021891606dc423838f064e031a009cdcd0042004a033c077001900c6116875e804337340be8817056e373440c802106fe1f6401840219032092415b8dcd10321d9c010803180620c6a010c2b7103221ac5718a5101161d9c11a881b00ce29b40108ac9146601341f342b7903218ac6e687db1c4e30d43f5883884931f6457241c197fe2b72045c819011503ce11781571a41022e0458817035a3732045cdcd0c5639240458ab501e609246608ae081170adc315886d0116070215bc62b1b9a0dfc160901b04920adc55a42c1903629b429a82c08637206c53642ff9c4e2cca159c7c90249051e1d98f12819f04347b3400d87762c1c0068aff019e2ae442e832d14e22c245f083bb160e033c55c8b0906362c040a3800d15fe21744be86af1dde1f4c234825910710a3e42e8be10d621abc3e78eef021a046c234828e827308541a6813884ef16b4135422584ee08940078c0c849b118442e8ef31cf1051e56f81470565004600888a6828f2c245858147169907461a6816a828f1ee4497881d07762c1c0068aff019e2ae442e8cbe819f051c58183d916120934582832d14e20eec00687bf160e051c58181d1000e2a8c41a82ff107232345c68d791516116406787c716021e5429888d50242335c0c942ff801a2bfc1dd8b090f7e051c581832d14e209346a2897d160a1f343e7810d051e070c298428f90721b6c0a9424d828e0bfa0e8c6cb03a22c2c1dd800d16121efc41c41d1828e1f84581414796120cb4538837b077600343df828f160e0cb45388aff12fa09345858d4508260c6c58087d10fa60bcc08686dd1a82071c48c883d151611640e883210e4a178c66a8aef187628dc0a38551009a33246488a54875f0c5409e4321801a2bfc1dd8b070c92001461d8a36849b2b7c3ed881d125d03ee07d824c825304a44338f0b07110c3e4288c3283631f4c179401f8362007a006c00d16160cb45388321075d003656f800d1c59059629480b18296368c0e4408f8c961b7a02dc7910b5216b475c400d8eaa2c2404787d9161202c455c83bb160e0a3c0068acd0f161f4c429830f15461c5c4be8b030e861f440488a1b00b6107c4198165032e11ac0d48153029623e447283d7188e29c42238adf07762c1c38b80b115722c244be885300b6107c41987d30fa2065c0cc882108ad016e58483bb160e0a3c3e880b115721f4c1878aa310a61d540478adf0e2e25f41e988330d4605940cb84590332341c20b841505ba016c04085f30b7a14240c68a2687a70fe456f430f87a62b7a0b2cf6f053a16bc0cb400d95be02c455c800d16120594585885f1ddd05960b28b0910ca23b435183bb01621edc55c83f91065003656f8e2d02ca2b7c584828f07762c1c05883ed06e60fa458186610a9a2ae438b897d0efe1d0c1fd88330fa61f44351819711da0a740d282db10ca0c3c585870308d611840a68093120a23ac04c83eb04161d7427f800d001e227427243fb81622b7c5848ab907f310cc159408f8776023c58343eb904208fc53843e995be2c2440e81ac87b31f8458543d790a620cc3e887d30d660cc416d43d386420aca1d7c15f15450ace4108a7082b305640abc157083905960b28969161505960588ab907762c1c4298c20827317f440a40b99c82050a058c0b116120ebc5668c090bea21c41968a71000e2a8c56f86c30682110c40687a902ca042a058c3af159a21c4584832d14e2001c551813915be0acc05c88ed041202c209ccb0907762c1c1d78acd0bea21c432a813918c21cda1d7c3af16120eec5838b010f161c5c1e98b0b109620e41eb81ad16050f5e5c681d510961e2c3a18ecb14361c0c12e43d38fc21f6c58183d716090ebe43883bb160e0cb453883af0efa1e443c28a5516060d0c298880d161212f41bd43af875e2c220bbc34302ed0ebe1e98b0510e20eec583832d14e20f5c58187e10f2a14c45858209109620e43658007154612f439e880d06820eba1ebc74b07762c1c1968a710e2e001c5518d0d180e1db457785270272212c41c883b03aa0c5412e43d38eaa21c41dd8b07065a29c44be87b90fb6289c5848b0b0412212c41c86cb000e2a8c24184bd0e7a1a8c419841f087610e418984d509ae167c1a1834116fa020204dc7871f221d2c4258703194620ec41c81d50279016e17182dd00b600642c4859301350f36240879a875f1b0c56f439b8fee16943fa8018851f2b7c410828e871b33dc7f843878e861c0c17942c38d4616f2147c39907762c1c53883b307420ee451b8387071a29c2076c66901da0a3c16142ad8cd21ecc156428f840a0a3a1c6c3bb0f7e2a2c55c800715462fe41c68b0b1af220e21c6c883198e400a1c3c3bb160e0ee451b83a115160edc52a83b31572001c551847f19d50e0e01e8e8486f7001c551433f8686318a09ccb0b10ca04e2196c82115bd0cae0ab84148643001c584431b903a2b7a18cc8e506610bfe3ec8b0285eb2bac5f08ab48497092c3cc8f9885db079c47f413b82760722175c6a70f76006a12fc7431bed095e35582a0846b2064543417f99a61c7c419817f0b5208d20edcd511299043e2f685f310e2097c225825703b6083c1bd810e85b7) (ReplayFast.packedGroup 6 0x3d400644a38b22003224fc6bd0019127634a800c83230644006449b8e0a003224bc6f500191256378800c891f1bbc006448d8d760032245c6b90019121e35b800c890b1654006446f8e020032236c587001911962cb800c817b163c006403f805600fa024c85d0179000e00180488427216c10942a390aa0a8a231c859124509a63e88268825704ac6d542178cd2085a0f7c3b103dd116e41482be837f06fc5bc445788c609221cac395184d05660ac82ac811f0f0404744538f223ae2228c3b30f59113e1e5870a80771e9c01d411b90aa046a224c85313610de61e5837884371ecc10d40d18f4a034221ec4871f390c463278310884b0f1c6ed40418082307a210c7970a0d106e4338c4c81c71e5c07144198cb2127a20ac91f057d103e32a8fb2881b22cc60d440785f61de2202c40d045d100e6168288880339b415943fb985e09221fcc5c3056d0fde422822e87e715640ab43ef973e0a221f1d09305fd0f568c582fe80df01bc15f43959ac60bfa1c7c9e3045d0dde5fb831e83c314c41cc83ed1afa29a41dc81e11461058e7ee8163071d010e54d80071589009601283b3158a010c01283b315760fb40038a9b066a21348c543358fb60052021c02507660ee451883ed0d96010c6db8ab485171a6400640778d360032012cd7d07da0e645348a73077e28ac19a8a6f00ba0a2c1ea807714d6015401287a517f621dc4fb4077866a29bc1458076866b35f41f68a69077e28ac7db8fdc80ef29cc3238a6910ba0fb41cc861100ba0ddc53b86111afa0fb41cc8077140e188a03bcd7d07da0e6419a80772316269c41e43778c22335407c83951f8e116419a837717350a2e539861100ba35f41f68265050e2f541f18a6b0f0a14a414543e39afa0fb41438a69077e009451543d587da0ecc1df8a2b022a0e6481d839510ba0ecc1f6849306dd0c3e350800c82fb124c1c84025804a1f6c8c583d51afa0fb40be8a7313b626ac537417d87da35f43d98bcb02f90a0e83c800c82fb05f40128a69077e28ac1f683990fe21274662417d87da35f453483bf145600940798a6f07aa21648c5883b107231fc4c784590d96299c0068f211c7216541f18bc712b5009653483bf145635f41f6802502fa03ce742803d05060e3a012c025001a29cc53483d510b20fb40798dbd231503ce00a80f282fb00945378a6907aa2f546be83ed001a0efc5158859131e29fc53c8ad514d61ecc5e5886502f9009653c8a6907aa21641df8a2b17aa35f41f6807723160fbc537830f004a2b545354025804a0fc602a87930bea19bc2ec8ee4861f29bc1878a7287df04644b389db14d61e144868b9887ab29f415f83b315890e3e08c83d5072506161c783c7079e3662009c01303090fb600988a2867b004c19e437180260dc21aac01306a90fae0098e5c87d3004c23242d780260b5a1f3c01311ad0abe00982ae8537004c14d4025802600921ecc01316a10f5e0098de487a7004c42143bb802642a21d2c01322cd0e5e009917e8713004c88a437b8026449a1b4c013143d0d760098ed4865b004c741432b80262712190c01307e50c7e0098a5e8637004c56142e980262caa16fc01307dd0b2600983f0858f004c54a42c18026208a15fc01316610ade0098ad68567004c57c42ad80262cda150c0130ced097e009867a8493004c53d423580262902117c013163908b615f83e500b1073e605848717e23662065c6870d1a073c065422994fa1a9c539421383f21c820dccf6f0425056600982af13b644b20abc01315d103f60098b31155e2c7c61e8a6081e701dc00691790f1e2a941ae8a72818f345411040a59cda396c63684970819014e3d98bb2803f0d3c12f4015802a007c3f4849500ee055c07989ef06d208b200fc01f02160294009801502be03e424a807702ae03cc4f780c712d61f9c4338019022a048402983f2818f004c5988077001a1b2c06380051afe2bea00ac7e1002612541cb8265003e03f413f801481fb029424a839701fa0a4a052c0a1014a125403b8fd5064605620b9c013212d055e2da8229065503f624a8397050e007c0858b1f01fa2c9a00ad097196a3fa43b78015164d007e009801f1db212540ab8397063e00c469083f702e60e441cc8e7f00ee003441a881d103e057c1598d29050e3db41ea8a0b0eca0abc89381b9046a25ec6f282a115ce2b9457080010e96006c56e401f892a055c1cb801f045e0c7c20785b4803f107c0ab8e7f055a12541cb801f064e0aca00fc15f092a107403b801f03c625ac424824885671f8414942ad8026057c20f8a0b224e092640e823580ee34a441941b9818e18c431b85610fce30a20abc49500ee06e40ab8414837306e424a8077064608a62da82e900f62d8a0dcc49500ee08a416f81b8845341d400f41b9858e057c0dc8121181d06e673f81b912d6212411480770492279c11a424981f201dc0068d7f1e9a2c4411a867f0f821d2c3f08b0e846b20cc20f822d87ee1f9c0ef80188453004c40e8b368373079c0638b96803f105400f841c836f1d9440f83a481fb004c7648b30819f004c5988afb000a420c30f405380262cc414c8a43158a0efc57d8645132a01dc00685f9036e449c58a87a30f62312c35486a50202188c66690570e4a03f43f08b27178214b406785e3183a245c48c891d0296057445688910e9e))) (q (ReplayFast.packedGroup 6 0xf661ec8eef063516ae5438ffd1569169e3c58ac88b27123c73e4445888a164a2d2c87106860f3c2ca85308b3f06442cec5270602156226bc01d09ad13f61e68019041213521bec815047e1d143e5875d195a0d8c27e842706fa242a2cccdc704d5165e1248d8705111656104848909b1164e1e684d68af719842bd459194660ee453644fb89e613ea2c7c6a309511636080813c89f7034427d458b8c5e16264cd828a893b0b7424e4377a1ee0dda2c3c3491779160621e80188afb09cc7b4457796c2178a2baca87074e2ad2017c6db0dba00ba0f9cae1156a27fc543402d805a0784279402f812607cc47581b8805b27ac08c8265129e18da015c02f005600b47a38960881b10344b0457380be2b9456e893515910ff65378a7707fa29aa2b8c39901e235f45fd81150a6115be7da8a748ac3123c74244919fba12441c140f386360ec4196823501e60c7a2a9c0f101e635f21d7c1d5075d1546247862e8a8b123c318453383a20d7a28ec9cf0031141e24b801889f700640c884a889b70efc52880f3146507461a581d089a3001449a8af08817069c1af43f39fc61f5a1f6d1cb02a50e7e1cf8aba87d717e43708f6486df29bc370836e87c729ac3258a2a81e3010c1df80f08767124c0f543a18766010a1cfcb1708c22a921c5c4b7107640d4522436990261a321aac3bd14ae294c6ca8a4a867b2b1c1de8a62815b09fc056430784ca0da43c08c06857b3b2c0bd421f84221994046420588fe084462086651d5e02341a08c7d16b901860308cff18810556099892a81a312141454087891615642258341003a136a009c01301a205541aa808700ce0f8c19e83ed068613441d08a27108220e422c88490e11055600983ed07320cf4268833f0422021c67582bf0492087c438848b20e214841e6408780260afc068833d07da0fcc0098249068e134404383e302aa0a2410282bd0026134419e83ed07320cfc675839f08160f345b783ea857b0acc370884d1c69081600983f301a20acc2fc851c82ab004c2a8408786861f6c4338155010e1eac1f584fa81a3004c06881078fb60c5a068c0d1067a0fb4268839907421f640838204843f3fbc29e41078cb233ac19f8343144e1f7410f86fb0906041c31a8f7320e20c1c1c587fd0579081600983ed09a20e841f18249077638d415f8a270fba001c102811705120f3428381eb03221b4416b450787761b2c16b40d1867a0fb406884d0893b2dbc16e87b5079a127476744cf890a0f3223bc553057d114668a84510e9a05aa228cd150ede1db413a82e087bf19643f783de87f319641ef43a180260c5a1bac4850f6a1142133cd450219004e1ba83ed07e613441d0833d0026107c1a187e304ce3edc4a4437587e60e8453b84d1067a0fb41ba878501a20fe21bac3f3074229dc2b0833d07e60e842788a7f0026107c1cc84d107da0d0c6318a7310a232841ba883a87bf00f41ef401387e60e842788a7f1f52004c1f683f3074213c453f883b08b2133a009c3f3074229f41f983a109e229fc539885116b2299c4b08833171a20e46a086a304521ac423b86cb0db6052c1b284a90ac6004a089c545022618c2268c3f30b16141c124408790ce0d0c450808688a315641fbc485092a0a2a1f9c3f307320fdc1f6833d0686299454b8007150214cc268848308a114ce1f682c70a66162a2b3c6d1109914ce1028451837a2a5a1fbc2c707ee29942c583ed083e159c54684510a660f8c54b884b1e2221c42b786cb0dda2a1a2b7c2c710963192299c53307d9159e54b841f058e29941f688570f8e004c003883315021a8c3538fef0acb02f400685638322289a068c1750f660d0c19381110fc603422b0c3f707e720741f943b786b60edc1bb455f952e0054557455d879a105a2adc71301ad03d607a84a88ab3122c24680808aa70a242a8c007049114fe604805910ee347a29ec007051105de43881768a6b3c9415b45278322125c25445218bda125439e439f849221c4163833d073e1eac1a1823511420f34675451da276092228dc18d03d5146623b814a8a2717d463a45118f5621c41a18209174a15a2284c44b0be63dca283c39f046913ee6fb82b2864700642e583230a0d08b627d88d483bf064c2da854303be078c31b409d868608b404e43298f56347c1948cf084e31d2c6038d15178609c41124317862e00ec117450781ea1072281c6d102fd00ee40e815680630284018803a89f71f94279c49b08de006218bc75502e507ce0fc81f3062d116e22d8a4289e31f6c7d6418f8e96063a275c74b0121133e2c58ceb06790bae42b85f90f9a0baa266c35b0772100c0038a4287e31e742e34325851a171a166c40f003107864f58325016d010e534802507da35f41dc8a31099a00946be81e114d20ee4518861100862acc0e9c7b307e1010e0128a6903a6057c02141d3804a0fb4534832d0772078455f8d7d1462133c1ae87850e2e0b3456381d3101e1db2272c6eb195e33520e9c6410f0a2f0463b8f5b03a602c42d88772859b019c3ed85f902be0b32267c51f1c7e01cc2758ab6899b03cc55b401b90ae006a25fc7831cc5002e321800a80070d2c00140cb9026032a109c6b104250f561ea870e89730eec85941ef909e07ba25ac67d0e2112c633e86c6895f19f42cc44ab8cfa1672006c69f001912a634e800c81eb) (q (ReplayFast.packedGroup 6 0x3460a4893f0fae10bc197892300ea08ec09f82aa818329f45308b27227a38742d687b9011e2abc4ca84a705720d1c54b847f0ff2204c59387430e06298470e899515f603048cc8ad90c5208c2060cafb068e2a5c43884f7132a153433080610012015c52184dd09be300c3228d330a96344c24380d0811f265407e859880972c9c70e85ad0e862cd4381871d132a26f4596883910762e0c73187cb03aa200409e813901820972015c02b00962c7c202884b10b22c841cd8abc80971f64025406f955e129c4ca82f703420ae2025c7e10056012c425908c80972294596804b00560d748168b3514fa0eec42482c1152e0d1c1a1879f0e2e203429884bd155e453440a88411b3a1b2c07c861915f60db4318404b966a29f4015835d07760b0489e806f14c21f243e5861515b234044ca84a70e2e05540258161152e023c24380dd0bde192c5214161868e102c5f4412b902a361c1a3855e80571f8401540fd884e373a073c03d0c5d027637082188057066c15281ad005500be24b849500321f7c085402b813a00ac0b480e7162a427c3ec80af165a1f2c562899505321f2407e8a970bee018c646802e81fb0a1c29881910242126c2498a1703d5039e0b4802b015e0b0424385270a6102be5628c7f155d027615281ad02d200ac073809d058204ac05780f58bee20ea057c0af1072194c8c340e7805605a484f809d8582080404e848f155a1934317854301ce06b407e8ac481cf121c07a84a90322172a04ec1ad15f62b1410082c1090e1f64452809d152e17dc1a380632296327a04ed13d0582027489e806f15b23d74562899505822294596875d0f9213dc05786650c1e03641b1834d05c902be89e832108b60994507409d80de027427b875d0fb2229204ec79d0cc217d4493857b0c1e015c0b0832501cd00ae15281ad02d200ac10080af213e40b454b8b15067232346a083470f3e265414c84a70ece2d6455787d9165a1f245d682b9012608cc11c88d9013a09e41428281012a0e0427980f908b218dc2a18193202d0ce609582c0815f06b48168339152d00ae152802b015e06b41d282c1040201bc530913d155e265425387d9165a1f2415c812b15b23d7417bc995094e0d1c0e88a9711d230ec521804d18b60bdc744412b8f3a04aa057c1ad213e00ae16081690402121c43885e70056123c326862f0c62016e39b86ed0e76150c2f9820f0a2e1774307402b8582121c2f380af035a00ac24385e71a02129c530913d15f62b64320837d07be016c52143df90e2121c10885ef0dda148454b86cb092e25bc6888019083e155c557405b98b60bdc02d804a86fb037454b896f034e2fa206ec4870bde03745218c47009a143a1b4c6a7177505a61528169033706b459a4169835a05a410082c106d2182c0cd878b15b20df413dc98f15f5066e38b8ac50f3e066c4c78afb06da0df456c88390d9618bc08986310a3e290c07c864b184a09ec2d685a90aa90df63cf86610bea249c65e860486d340b454b860b06730d0c3cf8871101a14c425e8b59155d05a60b482a4847701a411d832f0a020d9c25d834d03fe3f3406f42a5835a2c7a0b4c169166a1f1c3ec8b2e83031f443e98625026623040928007047e3d7402681d1000631241af8221106206020b4c1ad02d208044ca806f14c244f456280fd07ea06840cd8dbd0181068603585ad0b5e168c3ae8f47101e1d243a381810d1a22fc05f816a83371f2c1be40c192be26540aa827b086238dc623835f0eba03040cd81a110260d2c1b484b70d12138423486e5067109ee4ca80ff13620be20aac995035605520b4c201058209ec0b481ad05490cce3e986250fa204c44758125120a2364086800f125a3aec0a942a5805644f43058a9717d225bc0d382fd14c2129c30a804b15b21f242d685a9131e2cb42298afb14862ab41ef427b835a01ba0b4c201058206b4299400f847e472419982a504f6003c001874918b605a2299c02b227a14cc3058a61094e183430a8ad91a02023c02582f7131e316c759408f81ba0d9c1b1819d0346204c344808f0dc23aca06ec0d901ba290c3328eae8c2b21c43ce85e70bea338a306c7c906fb1f64596404b84d604c4092874511d61d7474484f7009615ec56c8f5d009a07441be82b88af71e742fa857a8a6744f401585330c1736f458a4533835616bc35187170bce2b647ae86b502aa24a417e8532835706a40d5836682ab055435a4605978a04742984445841e1112070c64b009a03822f8cdbd14e517be43883d10422199437e8521048e00622f3c661208a14c2100c1ad14f903860868125118a22bc10080e0871b0e34817421b855e086c156438390e2084437e83828bc711fc14445e1876a1766604831e862b2e64603883b062a08522e9c77f102a3b4c1a680e88b1f189421d848f1066158c2c740e980da03fc48e815d0bca13e42918554809f1dfc4258a1b0e061f4c29485cd0bf617f45a5881309ca0bcc0a581c901d234dc44583b9009d174632280030569139e7698a1b10961f4c3e880070dc218945ff80ff05e604dc0ae84e70c51173e2fd85fd00da03fc484815d09fe26d22e6c77f1096286c40a8ed319860d342e4c2151741171e2b184a88b8b123c32a85f5233a1ce425488712349170e8ce85bf8fbe00f22dcc871068616d61e785b38b2a289a2d8c2ff057e) (ReplayFast.packedGroup 6 0x26244c78af50c9a009c3e8875901fe15ac1284027800e2aa44c487d1024a26241a1887101ce205400ec2210472009c3ae80d909ee183c360801c81cf0d1c2dc8a90818321c406040dd8c9a10f407340c18522087c7f740ab8216012a053cc090c11012e01f804b06ba02ac160802b014e2c9c3a1877f0eda147c06040cb890e123c2c480ae818319342df862e816b1d0c3bf89950292053449f81d1102a3f8c110823912ad029e0158b270efe029c4de40ab965a00ac59a804b06ba2c9c3bf8a7d007e0b044de851f014e02bc055864d0616039a055c77f015502be32685508157328413280af015613ac6048ad8815f1b9c420845908f22d3a055c7cb0e8626540a6815318122b6429181d1102a088401382270f92069c08640a780562c9c6049198809700ac59387430efe2cd453e803f05321c5c160871d0096029c56287b914fa265405a80ab15f60304243848f0b8e02ba060cac50e861dfc381871d14fa26544af814d044220541a3834d152e2e84170810115b102ae3bf871d12c602aa05ac7430efe26541a58239004e051c1af875d034e09da055c77f0e8604e45d040a78e2e0a64593877f0e862cd438e804b014e19346048ad903361ee459387430efe1c0c38e80ab0eba3d742d680b5132a05240a6893f03a20fca055c7b9164e1d0c4ca8239016a05040a680ab1182088403585af102a361c2d180ca816b24b42dc8a96815709041f640a78e2e0a64593877f0e862cd438e804b164e1dfc13d848700c246644de40618cc24114513404b964e2cd44ca8b2d137a20e441d851f0d96075410e88ef00962bec1b6862e80971c0c0a684b3131e09c409c403f80560b0402580c100c202ac4258a63047e2ca41ae8849000e1f4c70e8ab1105a20bc3e8816106be311c409834706960d3454c803f05e2029c3658a452362340410240ab80c20304025802b1fd21c5c1608bb70fa602ac5948a630e8608fc3e880b5158e10cc5f0820b06be06ac31c864d0cc2204c0cb8afd15b62ee42e940b59652298c11f8e1d1fd21f440038ab10fa62edc253887102c2189405a810d15fa239c32681691d122b6c513854f03e20e5205ac23f0e861f442fc80b5102902ae0258061018200ac3e98fe9176e001c16080dd015606041008a4b149a163c21981f7070d080632687d3000e08fc1058a9b0b1e0766348838683031f443a187030e3a1f4c38b81d9047e060431c86651aae0e1c0278ab703de28d2027c743009e173c2e641d98fa6294c526896318620bcc0a5831905b50606003823f04162a6c55b821902c102ae55f8a5b015630c206ecfe9176e21c40c080dd0e861c0c513864d0fa6070c10486fb05e61cec312848681bb06042538fe9176e001c52d8aa9047e472419980dc83033fa45db80070e2e08043a187030302292c529821903b2293c0e6c641009d06067f48bb704021f443a18703094e001c3dc823f04662a840e68acb1eba058411f87d30c4a03fc086891111ce160c0c08e88839b08fc70e87d10fa6001c2a682310c4a0e1c09286e7120a20f425f85a1039a088434742339fd22edc0038219090e01e4054423183b202a210cc7430bf220541a684e68403129c0038a5b155208fc8e4833302c3121c03cc527144d0186060804b00563fa41608c1714ee0584030807914dd066e243848f0b1504f642582f91c1e03fa080c64d03e20bbc5114079805629dc60b8fe903364272030ca6714fe212c3818a1b0fa625840308a6912c60bcc0cc8437053a20cc22c86a30d5a158c2b28301010101865338703148e258438b887100c2340453580790a52190453284e5040a00e4515406194ce25840ec8bff0bf220540308a6508ae33441a983510429018622c8871094e0dcc030813d1456191408041d990e2121c29388ed092a288a0e4c58d17fd058653f802b14ee291c060916114ca05840cdc7f9058105861fa804b005629dc7f48a7f0fa61f444258c1712c203043dc8717058229bc0b08a69235e45e41b784611926065a0b0ca4722c22994425870314361c5c0b08e1d09ee066c6808a6b0a52190449a84e5090e00e42f78a2a833721c4523916114ca19840cd8a2b00ae1914601851f1a6639d424381a18d9623b20b0d16114ca212c3818a1b0e2e08dc0b08a6b0a52190466484e5053e07220b0c87114361f44425896102c220540cd8a2b0c8a1d6c068419b90e246c484d806082c317e42fd85fd090e05e447681d9182503464098357198608540a481531a6624542c281788183042c025408f844223a2025c02b1fd20b0453e8b27227a2cd40258853011e03440b080c082d3170c36186c10682007600e8569144d05863268a61164e265470e85ad05720d1c3e28a9681832bec59380d110a629844ca8e1d0b5a0302068c7b901a229820aad1b100c2176c5da40d1932a38746e38cad0b5a109c135408f966a012c429835d227a00ac53e808f01a22abc5968a61132a3fa43e482b901fb2cb459387c91c3a26544de84df05ee0022068cb2d14c22c9c7f48afb132a1f24060c2b9016b1d0c05a8a850011023e5968b2714c226541a487431b0e38743e58cad06c6138c3e484270186049465b816a809700ac59a913d14c229f47f487170582012c3dc8b2714c244f470e85ad0e861c0c38e8a7d0e2e023c55780c1158a03444b1895f15f60376243848f0b8d)))) (q (q (ReplayFast.packedGroup 6 0x1f4c0088007004e2c5c5588d450fa2032457e908d01fe04943bf874301d217e42e782b50ac601bc0018b5d00162a62064c77f0fa235140038ab10fa62edc06680c91d2a298c06d80fd1531036e13a837081931f4c6a287d1026223f4471812501fe001c84687430efe20544578ab10f720b4c06d8a63020a2a6409984590702327c13980c91a3a05aa099c4a70d2211f41c08273044201b2082d1bf141503361a38a9908fe1dfc5db8743024a04340e884dd12ba298c84682a70efe1a440a9852b1741009e3bf87d300562edc00e80271a8a033206dc8131892036c485406d8ac601bc4cb40278efe1f4c3e38b11004e01b469b81d881b708fc2088e1d0ad6138c0ae406d800e2a943e98347151a01b421d86251066158c35189cf09f501b63bf81d8804f1d0c3bf800515e2009c2e688131a6d0046004800f0efe1d0c00e83bb0fa600ac5db84a714fe29cc3e8870314360044409805d0c22036c73986b114ce1f1c0858833083e06740d1806d0ac640bc4a18a651df2054c0a081051196240c6fc829904861d7427184ff0c06191c05d817f024f1194088c6cb061d04165328813148e115c137838509d20324301406d8d621b442ff868b19a61c8c2c186470aed01763bf87430e061f4453987d300ba0cac5378cd3070e01b40e384e5123a3d4a008c01d14e629fc007877f00560eec5db80090022036c73986b114ce042c419841f1e8a04062b1841703120f3427980f9890a0c3a06dca7314fe1dfc1dd80cf8fa60336158838680a313ec2b189ce802329cc3bf87d300ba0cac5378cd319860e1a007c009003a0eec0158b29058200ac00e8a7700222c3c028800f0c12193c7f480071552033441c80cf191a2a42067c3cf08fe342429b8674819b00ac00e8a770fa62c3c3e88d45056200a2007c9890fa21f4c6a28125120a22bc08688e711a604cc0038aa90c22129c0078a5b1b7a03346468a91079e11fc61d8675147a282c26e864901f2180c0618e910286107c0f68ff0819b0ac43e987d11a8a00a65d68c5c801f204c11f800f1d1231244b791c9056200a4418890b0c92374a028c02b003a29dc0088051161d02d6088827d024d01460288fe91312001c3e88d450fa62aa409280b50eae2052028c989094e001c3e88d450fa62aa4092805114b636f405a8815196a158c15888390d961b6c1878c5d017a32345ae8a90816b26241a381d1152213741e7847f0ce901463e887d31a8a0494482810d11ce234c44680ff047e003c74491c917d20ac41a3881504a2036c0c5864700a1004684088388013129c00e83bb00560b0453e8b27166a1dfc3a187030e3a002406786110202204c7f180b507ea182c0668a971df205040a480931bf2245447182cf020a1ee43bf87430e061c744098ef9029224fc0a08df911ee3f8c4ca87d700d610fc1b080c3002213a45d04105965a26f42748c0c819b03f459340b5955e1134593877f0e861c0c38e8b151e36024c47181410202204c7f1861105320dcc08287b9016a37e45d082d10a3e13a462c86031486105406180cd01923a440a18409083e07b422c8ff0816b17fc05a4105964e1c0c0a684b3029224545968dbd044a301a080cb270e86361c40a8aaf068e2a5c07ec3cf12663fb2067cb3507762c54027cc3315f5002659a802b164e1dfc00e83bb0e3a1d0c3818b1514fa265425382c114c244f41d284b9167a16b415c8813068e0d2c1a68a97009e03f400480ab8ac62d74037c49f0ac900264ca84a70b5a0ae41a688130da22fd409b84e100de0022027cb35132a0eec57d8005019e330c10a404b88b2327a00ec01d0fb6042c00e8865058200ac278803f020a1f6c3a1806715f617e4095403f860a2c9a013c7d10e861f4c1c380ff024a013c2e888150c5214b40e8401d809600fc01582c1003a0d74013877f176e02ac53f8ac7000e42345f08ab10d4601e43bf87d10e861f4c312812502022bf4326820b0472088440a83470f8a2a62080c77f0e8617e4074c81503a214b43b640ab853202ac24380cb14d2001c3e38a9b1582149c2b184a90d96125441e82610031032e3bf871d0fa21f4c05c81c708d60a7419b81b881731dfc3a187030e3a0e1c049843711d6250441940ab8efe1d0c381871d0fa21f4c09e8a690f8e18940808ac0804f00741ae804b00562ca40158a77157e001c3e38c3115522c8c3518079005629dc55f87d30fa218942198eef03ee11a475d8c5c803b00ac16080ab004e02e400e848700c22b6c0658ecb15f9007605c8a7f004e02ac01f804b058226643bf8343000e2ac40608a4502722bf43268c0915b61f4432580e90fa60072074ca451a7a0d1c2dc8a98803b1d0c38b8125003a3b4c40a834d03a203a427c85230afe13b200ec871003904e63a1834310e217e440a83470b6a2a6205cc0270efe02ac01f804b0e2e00ac1608c09176e02e424380cb0272001c03c87431542073454e4139981229ac7658a6e81731dfc3a1884b0fa61c0c05c8625020102e6073877f10961d0c3818c0914d6299c1f580c114de0f8c51580b902031a4417940b98c9a1ab441981a7034616fc05c40e79096029e053842d1c0d029e42587d30efe1d0c38187d105e6075c33340278156012c01582c114ee001c01381611551009e025802b165229dc055803f0582029c0038aa9018228f442586250fa6) (q (ReplayFast.packedGroup 6 0xd7415f8249000e01a403082b305120074160898f00c901be78882be80db17d40328a270146124c17685c10c1e141428684af178e063406b40538bea1ecc02a8053042e35cc106406b8566019417f86e106ba0b5a032c48700c901a6001831680cb149c2b183f70a390186001800b003a0b0432685b103e2289c18b405b9ffa0b1a005c00300a2000c00583168023037423f80270a822572005c003045e05ec17f800b00220afc424801d04920b0402d831f00ca26ec144806b058e11fc034806d00c101a615f831f13760a24680820500d101ae417839c80d30acc15b85f90dc23c9411a4065909219340328289144e082437d848300da1cea032c64d063e08bc15f8429073a1f14163405b800605ec17f801100b60acc370806b00c9016e00e82c10c9a01943ee83cd144e12f403685248023000c0088316801f0b0402d800e80cb000c23b400b80060c5c001800b05fe1f64001822f02f61d0c159801d04920afc16087d30fa2004437085f900ca01ac40a831f047e0afc60d8347058e11fc036806903a21894092406d90e21b0c1a0844309ad01ae00182b30bf2007416080c1181214d411a406980c23d7415b40658bf21d0c2cb401180060afc00e82490582121c008853c8017000c005831680b721c4160864d090e123c2c9855100b61512005c00305fe1f64160801d00060afc11780650fa21f4c124806900d61fe416383f502f61ee411782bf1836189464683470e86002a035c389057d01a6117817b0e860afc3e887d30f72306c35680070ff20b1c1a38c8d0017002c40a406590e21934243848f00121cec2548c670c61007600181070039013e15982ff1c6a26ac15f401d803a000c1dd804f1c6901463ec8316809f000c1178477062e092418d82ff057e306c02786cb0da2158c04284a8809f046c209883f02a61f4c3e88266803b000c00e82b307760bfc71a822f0582092423b82bf0fa21f4c18b8c1b1a8a03fc02782c7191a104c668814a809f11fc025cdbd00d901263e382e8807f350441c883b0db61462015c007057d009e505843d2205007600182c1062e11dc0048e3505fe0eec6de400980da158c1e6846f01f1000e0018b1f060a000c58f810b0f72000c0138af3003a2af40048717163e2c8453a8029977616bc003884b1dde37ac4b1844902a6052c47788f91226230c3ea806912460bec35981ff0ad6191416a402780062c7c0858003163e007455e8b21058200243268ffd0f8a2a3a00ec003163e00740138af303ba2c82013c003163e042c004802b00062c64013801d001221c40018b1f1642212c0158b1914ea261416080070c4a2a9c75d816915a200a437387f9151e0d147c18153029a232c2288601102a181c0918257017e03141b1876b1fa6101a014c30d163d0076004800300562c6453a82c1001e0074013cfe91812323a00ec48710e22c7c590884b000e2a9c00890a1034220e2008c56300da133c006400f890e21c432680af091e1cec39b86ed11da083c2f68c290a92284c307400980062c7c590884b14ea2c340048abd00ca000c58f800921922c34590800f157a2c3458f8b21109620cc0fa86a3049a0a8c5538051151d00260018b0d163e2c84004800f847a2bca004c003161a2c7c590884b1b7a000c5908b1f109600ac58c8b0d058200243be8fe9191e00442098a75000e2a9c51d87870c2226140fa800f0156203c4088769151e3d3c07d83848023193c1a1805507ca05d4076826d0169003e0018b0d163e29d41608007154e01bc2b180ab1fde2a3c1a288150a8e2c7c4258d4508263e0c77c81530282048c45688cb1bf209145f480c301be1924331812f0096105a004c003163e2c844258dbd00062c8458f884b00562c642098a75000e2a9c1608611130a07d4037856301563fbc4a18a8f068a00247c18ef90e9a1d3c0a981790176049c41c400980062c7c0158b1914ea2a3c1a2856d163e205442584131f063be40a08df902a6232c1b5824517d2030c68e8602800700ac0018009007d002e1a38743024a04c411088e3047215f2004c00309e2002400e802b001633b41a4837b0e86019c40a85f902521002005c37b00ce04a419a80a48013000c3ed87430efe13c4033801d00562edc0858b15165a04ac3e5881300122b14005843103f2063c1af84bb047e08e404783308017019c3bf87430fb604ac59687cb00162abc00a8a970f92031c092400b97de08e404540098006019c27887db02161d0c09585f902522bea001c01d077600ac001800914ee2ca45938abf08662c3c3e888330d623bbc3e9811b08d200a2004c003003a0eec01582c10efe2edc0048b3514fe2c5c56380071a8a1f44660908d15621a8c3538563001a12a42328485001613cc00c830903d247142ad400b966a001c5588433139e0b8c54c841d08b20122004c3bb0efe002453e8a7314d21f4c08d900d070d00261dd8009162a2b14007800b009d003e3bf871d0e861c0c08d814b11ca054c489814d00d201ac21881f9013208fc70e835f0fae074426f8b9880171dfc38e87430e06046c0a988ad00163f8c03a834d1cca248a005c77f0e3a1d0c381811b02a604347ff8a430efe234454b8e5f174100260048d4508762aec41980cb047e06aa004c77f0fa60e1c00481c5157500263bf80ce800700741dd802b05820024007877f176e) (ReplayFast.packedGroup 6 0x26e1ae811d031a035c06c80f7036a0f5443d81ea810b124c0d7407b800600fc0188053103a0d74298803d0f2a1bec73e8aed153e021446a832100f61bcc090839280f7021419082650bd22a1c090828d0722441c07b807d00f6145412d8764810b2bb41ae86f3190620ea029c003103a055c001803f005200c440e8aed0006207453680030a621bec10480a1103a21c43ca87e300a60f3428880bf11aa1f642558085059213f420f8fef0be616dc1618aeb109620ca042c12119ae146a01ec0a10fc60fe2018c075006200a4001881d15da207404d8aea807304840be4031800638c40428003058a030c01e8031005200fc0018e7f011e0d7438b80b50c4a3aec40e83e7000229440578ab515920bd4219844912be00e43558fdb02a6148c11140c380060b1401e803106ba0184014803f000639fc38b80030eaa030c00e83e71d7600045198ab515920bd40f7843308921e14355814b027a240448b846305f617941b3813f1a91030e0018491103a16aa01ec003103a29b401f800300620d74014881d15d617d440e8655156a25d43128bbb08920be435186ab06ca03fc57389230fbe07b401e8738816b04b440e835d0e2e02be55a897514a210cc41986ab0892257c11d813c811b0d742d580f48117022c1b24031806238c40014031810a00a4018808d003a15ca046c03100c200a401f80af09061bec04680bf15d60f9c0018511041221c425383f50eaa212c312800115ca02d43dc80c3097a310a061c3e7159229445198785106610e418985ad0b52374205fc6fb041221c432c81171ee61cec0f585f3036612c2046c6fb041221c4326808d0e7633fc2b440af80c200745728a27015d00c6001881d15d600fc0018061005200c401f80990006026e425881d012f263c56e4031903a2b940188a271096129c1fa8c09131e2bdc04d8a5280631ea44388031017e031402b809701863fbc2618fca818b00c432a881d0f5217d4438857909de14ec258801906761112061c871236208442ab803c817f00c432a881d10e205dc1a184b1041e117c22240af894e0fd41bf80b48133082443885f50df6195439f409395522a841f58a9c806319542fa88710e6e00f419d85128053000c0148795007e0184049835d013214c424b8191015e149c18786a3090e434c57588330eca107c01840af8322125c05180030bea149c2458559061e02bc02b87d901c6166a057c79504aa1f6465887648133024c3ca881d0a62125c0c880990a4e0c3c24690d30eca1cc4018c7d9006102661038191092e028c2fa866f08421ce424587d90b360c3a049c5310906167a042ce69000500a601f806100520afc17f808506363ff416383170ac60dd43ef829b0b3a0062042c02900c200fc057831680530074576801d14da007401f808506ba00a405f8ae515d61c5c4ba8ab515ba2b9c2198be10f9e37ac22489630b5e024c0cb88eb035206941b0809906960d343c38314817f0074572801d15d600fc014808500c20074001861106ba1c5c55a90ad086602fc56487851072024422481f704b902fe24786551076119c5438e6703e215442a285c5081e14dc2ac811f049e46f2014c03f0006018404280bf003a2bac3dc87550e2e2ad40148adc8183273c00c8497040e04541d940bf86ea158c24784a9061e156423282dd144e41d43394085803a021457240bb88fe21c410883d10cd61bf40b384d5052606ec3bb4085803a01841fa84a7000600fc0578085016b2bac528809b15cd02be5138527091612742ac40a590e20d0c2d94095891e0fdc145899b08ca18dc0908697023d014e00e8052811f1e1c3c28a4e810b0d0c0bb88711fde0ca201fc03f00eb00740ab403f810a0074576801d15d601d400e803f14da1f645738975051e2ad2045cc8d125a0a5201fc03f010b0074570403f807e0074575403f803a00fc2b38aec807f000c03a803f011600743ca808515da08f456e40858fc608b41e683230142126c042408b877600fc6cc80a8807f01d41dd801d15da000c3ec837f007d02163f183cd0032064418784a9037e431201fc253081a00fc71e8a66807f001c540803f155501d600e8157003a2bb403a83bb003a000c3aa808b15c101d600e8aed077602146cc801d094e29b4575897515c22b9454f8a510f0e351404d841315ce023c03a8a8723be3e0c4968195012a052c07f826311860aa4331813503f901d66de8074811f2b842098a510f0e2bac25382ad055e19243238c3b150e477c7c1892d032a052c131899e810b00740ab801d15da00745708003003a02141dd8755011729b45758975156a0bd46a2841308660a3c224811b0d5e052c18988ab08c60bec0fd89fa810b00741bf806080eb11fc2b1841d0f86044441c406f8d960192036c02700d225747f784a30a82142c27a406988fe30ec1c640658ac60c3c242855c80c3007402dca6d00a702a40038aea807f35143e787cd007e03fa00ec81d0005002e41d8839075e301a001c00300161f6c0b9400b80b6002c001801d045e05ec3c08783056e0c7c0298c0906b9014e00182ff057e014c1ec8003001605ec00e822f0f020adc3c185d880a700741608003001608bc0bd8781056e1e0c18f8c09062e0afc1eb8249063e198401582890ff201bc029806c80b7000c028400b8006002c18d82ff057e016c00182ff0016))) (q (q (ReplayFast.packedGroup 6 0x8414c800115ca2b8c3bf83bb15c62b945db8aed0fa6032c54d803f157500060018021094e10f401c86090436015c0238001004203bc013810b09e646fc31b403980422bb40108ae300422a7c5db8ae507761f4c019c03f15c100c63e9803f14ae4584546402b833e3372014c3bb20de20ec13284590309009e00983bb16422c341c780258d4e140a010c821000500763e9803e80270d6c0014011888634ea005c48f0505002629383f70031001e37584751079000e0038051000600240098571000d002600483170fb2001a004c003000e004c816808306ed001e00180070fb613c400483a1062d002600480070006106c00940098006001c3ed8009004a0c5a004c0070006004c1cc88670041001e00180130732002c0138249000e08d41da83b1063e0c6c1a188710022002c013800700120acc117801d057a0ada00ec249000608d41d885e10635001e013803b004e0afc1178049004e002400180130016092400e82c1057e001c0358288803b009c12482bf0016000c0098399003a00a4680802b000e0a2418b80030026007405d8115144d00ae43882110dfa19941238c048053000c00983990016009c18b91b11f3e289a013c00b0006004c1cc802714fe29f4425802b06ee03c41a18871006205dc3d580291076116426c84d3041e1154604815a8063000c005802b01e221c41bb8009004e29bc5158a7f14fa29dc1608a75182e15bc50d8bc300621b2c370848711da0ff2018c64514fa212c38b8003181229ac29484e502763352015c02714fe29f4425800914de29dc0058717000604b401580431afa0ef40e98a6b0a521e1432084e500621ba422480b08057009c734800b10e200240138a6f14fe0b0401586cb0dc2121c376402b804e0b0453b8003001600245378013006200ac53540318c822022015c87102a9009e0058003076e0e8400e88710686004c1cc802702ee1334014c47f0205009e00183b9076e0e8400e801314760ee4521839910e20edc1a185950f8e00c200ec8710686000c0098ceb04222ed445087ab0582199422f400b8012013c004800b14ee0eec53f8e6b14fa258402e400b80060edc012800b103a0dfc02d400b80060edc1dc8009004a0eec00982c1003a002c51a8a39148a290c36b883d08b21334025810a803b007459a8b29162e2b6c57e800700662ac4055908c803b0eec013801d0215009e002908318dd0076003801d15522bd44c780aa803b003c0558dbd09a22b3a007c005154246344048a9c80171ecc07640098006004c004800b049203cc124800300260e641c18235076a0c7c05283168017002400180130732002c438838306ee0d0c00e8a77001e00463d580a50a7d003e53f8a7d10962584001839900260e0c1bb82c1001e29d400880a70805007600183990012002c0098383003a20742c8401d8012000c1cc801300160e0c1bb82c100221332005c5530025002600580090075002e0048e3504920eec001801307320b04117801d046a0ed41d8831f0636009c014800b056e00ac7f68039060e289c174402b857e1a9c1c4400b8f66015c3278311175e18bc2f5800a8053257401585e2804f0924001823507620c6c1da831f057e004c003828908fe009c034895d08de128c7f7849f051500761cc8db718b2175c00e84b503d2369a00ecdb718b2175c279801d065a058c18f401d82320eec61d81cf051100261dd8009003a17c453f401d8012000c01483bb077229146de8a388013000c1cc8013001200a41bb80250686019c3d5881d003a016412f887709e618bc318812121c900760018013004a0ddc03083990686019c02b801d0242047c01e84a30b01019e13f82ba803b0074279863680c311fc03640578a6e14ec5da895c805300a453680030026009461d8119003a00a41cc805715c22bac1dd80071b7a2ac202bc11909e618dc1158da68013000c01284a707760b04014800900ae258453f8a7d14e608a41fd850280af000c1608029004a004c1cc83b9147628f43bf84cd00723fb41328c070063289c51f400b824212d2004c2c10006009425383bb00260dcc018896114fe29d453e856f14e629dc3e98413007e299c005800914f100fe7398f1b070d00c61608029000600941dc8a43099a002408540298006009400983990bbd007601283bb0026302c0e783b714cd000e03a80290006057c03040158d4e2b82001c0031cfe005401484f100ce007455a836915c1005601487e1007e005401484f10fb6019c00e8ae5098a2b9c5de8347150d005601487db062e00a43f0802900ce007401f84c50fb600542788031164e2abc2c38b2c8063106c3ed80150062019a01fc129005100f629b84ca8063001c5e78aa515562a8436682ea80530074576803d0052007401887d9062e2bac425840d14da2b9c5438625011500f601f835d003a00f40148053812e2bb201fc01d007a000c0188795005200fc43885a5010614c4104848900a60a840308057037e12c42f985bb0e7e06dc0f38cd680af08244388eb507d2078c5ae4053800600fc018803d10e2020c29884890b4a015c3ca85f501c601843ec819319ae0c94263902f1d1a2d7201ec003007e00c4029881d0a6200f4042807b064200e40468aec810b000c01f803100a62074298803d0df639f403d8059010a0b7c12580a10fb2026c2a1809f03bd) (ReplayFast.packedGroup 6 0x4410837e803b000c00083bb0882158c5ad8aed08b201bc41e401b8006110408040018006008400087db08b9006652883c114650006000802100922baa007c02515c100060078019000200842ba4019801e00640108001156a0ef45284019801e008400c8003003a008414c801b001e04b41bc80070c122b941ae8aed156a2b8c224805f0e861c0c5648add0e2e258c0b2401d801e006c010801c8033000400c8ab4803b000414c84db1569006e000800f00360cf41ae801d004200041aa8ab4803b000c00081db089e078405b8023138e332c721401b801e0d7400d8b3522820074841883c803b000c00d8001001e2b141df8a43164e276c0f089eb016e2b6413284a10f0a027c28f8b4b1d01006e010801b000e051200dc003001e0d745728aed01aa25d43e9803280330efc519400f804e000400d800f0056212c00c80071fd200845db8a330782296c52c80a71495003e0018019003a2084007857315d9003e001800f10422bb4108887118c2209a00cc00300360074007887100020e6400c8d6b0d9e00d4108884b1a02010c014c00310420cec1a0801f0ab2015474e83d28033000400d8399001e007400380210052000c017803b10e20cec1a0801f0ab202041f4804b099200642368077007a034c371402f80060a5c43882110dfa007c39e848b0ab2112c1a08016803f1254283401b800600740078001103e006c017801f0c2e00e487e8c090efe212c0498bb7014d007e001802f0036207c00e800f104233ac22c803116522ac454c8afd003e2c82018c84b038100be001881f001e00c40174039947a0eb4548402f9812016401780388063000c00d881f003a003c0008399006a208419f844b091617cc01783d2803b000c007887100020e6400e80311ad61b3c01a86590422212c680816f022e080c19d804390f61362018c01d001e00040038c6b00520cec3ee80568057298c1e08a44803b003c0008399003600740108a87075a28ca00ecceb003a07a439684a4803b000c284833e8037000c40f83430052003e02d801b003a001c00183bb00021b3c6b580350056010c1f7800f176e0eac0188a8e803b000c00d805b07760a6440f801d006a18240078adb176e2ca45588b1715322bf459085291ce60d3c3a18771102a1f4c3e882730789003e0018035001e054200ec00100ce28bc1d68a80801f000c00983bb0086104c00284a7000204b401a8609176e003c7398fa51e36052c0c188f10cc60f0c0c5834f08e210aa00dc003003a016c40f80451652266458b8afd16421d0c3e8801a808b000c02d801d103e0eec6de8b0f161a2a944c08af10e861dfc2fc86e1102a20f42ea835708ea11cc2e4401d807e000c40f8045077600047f48bb700ba01840108a9f00d20f0452d801d14b10176181810a808b01140108ae0808b00fc001805b0776207c02e80010732011408580bd00fe02b417340458006016c40f83bb00ba00041cc810b004201ac2328485000610f40568045084901ae001806b001a0a2c26385db084901ae36481b307520c3a02ec01305320dcc2538001025a0f0c4788021153e3c6c5d68fa50295016e001805b0152000440f805d00cf0eec30b8067151a0eb451c40679ce63c6c03483ad152225940338a8e80d33c6c7398a3d12b228ec033c413036101760108ae100422bb4001881f00b600d430483bb176e0084054805d0db636a4134883a80bb3444543405b8006207c001805b00b9018652b83c1147101765da8057064e1c6a02dc7dd0215015e001910308490006000802680ab000c43883dd002e084419d83410a42135400c81e5092e059c1e980eb1b3d0146001879d0cde0f8402a807320b614e429880e50745013e001828707920fc2025c8710412125c1f44001800600043ec80b28093001c0d64001804e001c1828003103e0002023c00304220f7432c816e807b028c24a8bb100ed00ee0018871078e01f4107848d171e14845da402b811e2b4c3c88a5a804b004c0124007903e000a000c027007e00ac1ae8001228e20ea000c02b06ba00048cb883a800300ac1ae80010efe2edc3e98021153e00ec0038387156a118414e403b98fe2ada015c0270076000c8dc803f00422b94010803d00021d0c3bf8bb70fa61c0c54f8047000e0bcc216883300562a1a019c033153d011e5ac8a8880874204044403d807a0084571403d807a0084572403d807a00fe0108aec807b1dfc5db80a900020084001877f0fa600fc57080e702160f1c0148871052e0d0c1a0808701ce1dfc3e887430fa61f1c3818a1b15ba294400382f302a6066421688dd010220cc05e819f0b7a13dc5d088391cc6184c068917c80030084575800100770084885402780422baa000c02115da000401080268073000c438810b07b6043c04384c10379009e297883a80030084575802115c60084576802115ca009c1ae800100421dfc5db80a901ce15843a1877f0e061f4c3e88ab51466108c23080cb03ee0b2a013c02115c600840138ae4805b026416640278042009c5764029800621c41e385950379009e3bf8bb7000202a4073800302160f1c4388027010e170a013c00310e20f1c0858087012900060108aeb004200047f48bb7004e2b945718aed00061f4c1dd8a9f007e039c55d839f005a108c1c5402780422b8c0108aed00422a7c0148ae48003)) (q (ReplayFast.packedGroup 5 0x158c002802100160074004800300ca40bc00b86cb003e11641dd883d150e298c5948a4515fa09bc01b400b80420074007835d176e002c006883305fa2ad421b8ae315ca008c576400d801a2bb2005c0010ac6004c00580118022325a009c02f001f00848858bb70002007401084a70036003c009800310660bf4016801d004200141f38a33144e00645768ae315ca294456481c31d76013428782f2801f00141578975001d004e000801b094e001435180150d4e1aac3568975146600645768ae314a221c42e180131591008e4af838680271f4c009401d82161f6c011802105322edc0028a3306ba2ad45768ae3003a2b92001c48105c6000a00ec3bf0195004e00980e080073c7c001401796b6000a008c447000500262208002800b000c40f800308f60c14003802700422bb4010801106ba00140088ab511a22a1a002c0050012000c008835d00420f2c20c8052801b2ad4355897514a22b8c57287d31f3604f2004c001000a042c2b180c1092a03e2002c01106ba0014010810b004a2bb2002c03f002200241ae801d000a008400881f2800b000c0008021002e00447f4800d00060f2c00081cb0009007600880210039005e2988493086900365db8ab514a22b8c5708ae502363e6c3e987d100520e1a004c02700060024008835d002e20840188aed0006208401a800310420a64019802b00061e7c4108011156a2a1c233806317fe1b2c0068adc8067000c4108041006615ca018c003002e2084004801106ba00e40188aec8073000c0288821028900c6001882100a20de414c802b80222edc55a8ae3150e2b944af87d3074e02e200bc00305b2005c010801106ba042c012c7d90055005e001801106ba208400b802515d9002601380310002002408540358b4e2b8a006c6590225002600183590ac615640068009017a061a019c00307c22d12018c011005f0084576801d821600042b1801d1f0e105a015c609225a2edc55a8ae315922b8418e8ae50fa61f44048811b0e3a0bcc014c25904250096001801110420a6455a897515c62b8454383a701962b9403883ff15b9005e00180111042153414c89db02b2013c00b401d8006000420f8f27093241043518564802f0d7455a897515da2b8c5708add15ca1b5c065883d0fa212b4235846902da1c92008c003103e000c4108aeb00060004011810910420f7422080111a02009400e821110e2005c2ab84d508b2120c101802900622bb200ec4a7021600744ba83bb001f003c5764025800600044108441225a017c1088871008e155c08b82028023000c000802307ba110401a847f0106042c0088d070dc6223c0a740238006) (ReplayFast.packedGroup 2 0x401081568003009c003810b0fb2001c000802102890006003802702161f64182810b0f720074002802100160e5c00184c515da212c0008a3315c62b945288add094e1f440068170800300141cb800107ea28cc5768ae3063a2b9456e8bc30e3a02740e440038002158c001807900221562001c02f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h42 h54 h58 h59 h61 h119 h120 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 (R u119 Z2893 119) 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z763,(R Z3993 u42 42),Z763,Z763⟩,Z1445,(R u57 Z2083 57)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3323,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z928,Z4063,Z928,Z928⟩,Z1562,Z2280⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,⟨(R u70 Z1091 70),Z4133,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1718 u42 42),Z2419⟩,⟨⟨(R Z604 u5 5),Z3923,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1344 u59 59) u155 155),(R Z1874 u5 5),Z2650⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2982 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z798 1),(R Z4011 u126 126),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,(R Z2192 u171 171)⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z958,Z4080,Z958,Z958⟩,Z1584,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z519,Z3703,Z519,Z519⟩,⟨(R u71 Z1150 71),Z4152,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,(R Z2458 u176 176)⟩,⟨⟨(R u6 Z644 6),Z3941,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1379,(R u6 Z1912 6),Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z863,Z4029,Z863,Z863⟩,Z1508,Z2231⟩,⟨⟨(R u1 Z376 1),Z3446,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,Z4097,Z1001,Z1001⟩,Z1623,Z2366⟩,⟨⟨Z543,Z3823,Z543,Z543⟩,(R u120 Z1204 120),Z1783,Z2487⟩,⟨⟨Z682,(R Z3958 u42 42),Z682,Z682⟩,Z1395,(R u7 Z1965 7),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3296,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z896,(R Z4046 u126 126),Z896,Z896⟩,Z1538,Z2260⟩,⟨⟨(R Z446 u42 42),Z3522,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨Z1043,(R Z4115 u42 42),Z1043,Z1043⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨Z567,Z3907,Z567,Z567⟩,(R (R Z1292 u58 58) u154 154),Z1827,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z726 71),Z3977,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,Z2022,(R u120 (R u119 Z2837 119) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2903 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z775,Z3997,Z775,Z775⟩,(R (R Z1454 u61 61) u157 157),(R u122 Z2157 122)⟩,⟨⟨(R u7 Z292 7),Z3328,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z935,Z4067,Z935,Z935⟩,Z1566,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z493,Z3641,Z493,Z493⟩,⟨(R Z1105 u118 118),(R Z4138 u126 126),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1724,Z2424⟩,⟨⟨Z613,Z3927,Z613,Z613⟩,Z1356,Z1881,Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3094 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z814 u145 145),Z4015,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1488,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨(R Z976 u148 148),Z4084,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1589,Z2333⟩,⟨⟨Z525,Z3745,Z525,Z525⟩,⟨(R u119 (R u71 Z1156 71) 119),Z4157,(R u119 (R u71 Z1156 71) 119),(R u119 (R u71 Z1156 71) 119)⟩,Z1754,Z2465⟩,⟨⟨(R u6 Z651 6),Z3945,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1383,(R u54 (R u6 Z1921 6) 54),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3264,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,Z4033,Z873,Z873⟩,Z1513,Z2242⟩,⟨⟨(R u1 Z383 1),Z3488,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1005,(R Z4102 u42 42),Z1005,Z1005⟩,Z1627,(R Z2381 u126 126)⟩,⟨⟨(R Z553 u140 140),Z3895,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1223 57),Z1795,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z695 7),Z3963,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R u71 Z1988 71),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3300,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z902,Z4050,Z902,Z902⟩,Z1543,Z2264⟩,⟨⟨Z457,Z3547,Z457,Z457⟩,⟨(R Z1053 u69 69),(R Z4120 u42 42),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),Z2399⟩,⟨⟨Z575,Z3911,Z575,Z575⟩,(R u122 Z1308 122),Z1837,Z2598⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1420,Z2042,(R u120 (R u119 Z2841 119) 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2927 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z784,Z4001,Z784,Z784⟩,Z1468,Z2170⟩,⟨⟨(R u7 Z297 7),Z3359,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z945,Z4071,Z945,Z945⟩,Z1571,Z2304⟩,⟨⟨Z503,Z3661,Z503,Z503⟩,⟨(R u7 Z1122 7),Z4142,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1733,Z2432⟩,⟨⟨Z622,Z3933,Z622,Z622⟩,(R (R Z1371 u89 89) u123 123),Z1889,Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u54 Z3178 54),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z4019,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1493,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3417,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z984,Z4089,Z984,Z984⟩,Z1601,Z2345⟩,⟨⟨Z529,Z3755,Z529,Z529⟩,⟨(R Z1186 u56 56),(R Z4165 u126 126),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1768,Z2473⟩,⟨⟨(R u70 Z667 70),Z3949,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u70 Z1935 70),(R u120 Z2691 120)⟩⟩,⟨⟨⟨Z163,Z3270,Z163,Z163⟩,⟨Z880,(R Z4037 u42 42),Z880,Z880⟩,(R Z1529 u126 126),Z2252⟩,⟨⟨(R u65 Z396 65),Z3498,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1027 u5 5),Z4106,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2385⟩,⟨⟨Z557,Z3899,Z557,Z557⟩,(R u57 Z1231 57),Z1806,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z703 7),Z3967,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,(R u71 Z1997 71),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3310 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z911,Z4054,Z911,Z911⟩,Z1547,Z2268⟩,⟨⟨Z468,Z3581,Z468,Z468⟩,⟨(R u6 Z1063 6),Z4124,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨Z579,Z3915,Z579,Z579⟩,(R Z1316 u89 89),Z1846,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z746,Z3985,Z746,Z746⟩,Z1425,(R u120 Z2049 120),(R u119 Z2846 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R u121 Z2975 121) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,Z4005,Z790,Z790⟩,(R Z1478 u125 125),Z2183⟩,⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z951,Z4076,Z951,Z951⟩,Z1576,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z510,Z3690,Z510,Z510⟩,⟨(R u71 Z1142 71),Z4147,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1743,Z2436⟩,⟨⟨Z633,Z3937,Z633,Z633⟩,Z1375,(R Z1900 u69 69),Z2677⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3232 u55 55) u59 59) u61 61) u191 191),Z88,Z88⟩,⟨Z854,Z4024,Z854,Z854⟩,Z1499,Z2223⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z992,Z4093,Z992,Z992⟩,(R Z1612 u160 160),Z2357⟩,⟨⟨Z534,Z3810,Z534,Z534⟩,(R u120 Z1196 120),Z1775,Z2483⟩,⟨⟨(R u70 Z674 70),Z3953,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u70 Z1946 70),Z2700⟩⟩,⟨⟨⟨Z189,Z3277,Z189,Z189⟩,⟨Z889,Z4041,Z889,Z889⟩,Z1534,Z2256⟩,⟨⟨Z421,Z3505,Z421,Z421⟩,⟨Z1035,(R Z4111 u126 126),Z1035,Z1035⟩,Z1638,Z2389⟩,⟨⟨Z561,Z3903,Z561,Z561⟩,Z1237,(R Z1823 u164 164),(R u54 Z2548 54)⟩,⟨⟨(R u71 Z717 71),Z3973,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,(R u119 (R u71 Z2003 71) 119),(R u120 (R u119 Z2833 119) 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z921,Z4058,Z921,Z921⟩,Z1553,Z2274⟩,⟨⟨Z474,Z3606,Z474,Z474⟩,⟨(R u6 Z1074 6),Z4129,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,Z2414⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,Z1333,Z1850,(R u119 Z2639 119)⟩,⟨⟨Z755,Z3989,Z755,Z755⟩,Z1434,(R u57 Z2076 57),(R u119 Z2858 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 (R u119 Z2894 119) 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z766,(R Z3994 u42 42),Z766,Z766⟩,(R (R Z1450 u61 61) u157 157),(R Z2086 u42 42)⟩,⟨⟨(R u7 Z285 7),Z3324,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z929,Z4064,Z929,Z929⟩,Z1563,Z2283⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,⟨(R u70 Z1095 70),Z4134,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,Z2420⟩,⟨⟨Z609,Z3924,Z609,Z609⟩,(R (R Z1345 u59 59) u155 155),(R Z1875 u5 5),Z2651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u122 Z2998 122) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z802 1),(R Z4012 u126 126),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z972 u148 148),Z4081,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1585,Z2329⟩,⟨⟨Z521,Z3706,Z521,Z521⟩,⟨(R u119 (R u71 Z1152 71) 119),Z4153,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,Z1749,(R Z2459 u176 176)⟩,⟨⟨(R u6 Z647 6),Z3942,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1380,(R u54 (R u6 Z1915 6) 54),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u119 Z3245 119),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,(R Z4030 u126 126),Z866,Z866⟩,Z1509,Z2232⟩,⟨⟨(R u1 Z377 1),Z3469,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1002,Z4099,Z1002,Z1002⟩,Z1624,Z2368⟩,⟨⟨(R Z550 u140 140),Z3854,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u120 Z1207 120),Z1786,(R u57 Z2490 57)⟩,⟨⟨Z686,Z3959,Z686,Z686⟩,Z1396,(R u7 Z1967 7),(R u119 Z2742 119)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3297,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z897,Z4047,Z897,Z897⟩,Z1539,Z2261⟩,⟨⟨Z448,Z3524,Z448,Z448⟩,⟨Z1045,(R Z4116 u42 42),Z1045,Z1045⟩,(R u1 Z1649 1),Z2395⟩,⟨⟨Z568,Z3908,Z568,Z568⟩,(R (R Z1293 u58 58) u154 154),Z1828,Z2583⟩,⟨⟨(R u71 Z727 71),Z3978,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1417,(R Z2034 u56 56),(R u120 (R u119 Z2838 119) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2904 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,Z3998,Z777,Z777⟩,Z1456,(R u122 Z2160 122)⟩,⟨⟨(R u7 Z294 7),Z3351,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z937,Z4068,Z937,Z937⟩,Z1567,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z495,Z3644,Z495,Z495⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,Z1725,Z2425⟩,⟨⟨Z616,Z3928,Z616,Z616⟩,Z1365,Z1883,Z2661⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z821 65),Z4016,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,Z2203⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3412,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z977 u148 148),Z4085,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1590,Z2337⟩,⟨⟨Z526,Z3746,Z526,Z526⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,Z1758,Z2467⟩,⟨⟨(R u6 Z653 6),Z3946,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,(R u6 Z1923 6),(R u120 Z2686 120)⟩⟩,⟨⟨⟨Z141,Z3265,Z141,Z141⟩,⟨Z875,Z4034,Z875,Z875⟩,Z1518,Z2243⟩,⟨⟨(R u1 Z385 1),Z3489,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1019,Z4103,Z1019,Z1019⟩,Z1628,Z2382⟩,⟨⟨Z554,Z3896,Z554,Z554⟩,(R u57 Z1225 57),Z1798,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z697 7),Z3964,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R u71 Z1991 71),(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z3307 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z903,Z4051,Z903,Z903⟩,Z1544,Z2265⟩,⟨⟨Z459,Z3550,Z459,Z459⟩,⟨(R Z1054 u69 69),(R (R Z4121 u42 42) u126 126),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1658 1),Z2401⟩,⟨⟨Z576,Z3912,Z576,Z576⟩,Z1312,Z1839,Z2610⟩,⟨⟨Z735,Z3982,Z735,Z735⟩,Z1421,(R u120 Z2043 120),(R u119 Z2843 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2928 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z786,Z4002,Z786,Z786⟩,(R Z1475 u89 89),Z2175⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z947,Z4072,Z947,Z947⟩,Z1572,Z2306⟩,⟨⟨Z504,Z3663,Z504,Z504⟩,⟨(R u7 Z1124 7),Z4144,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1736,Z2433⟩,⟨⟨Z625,Z3934,Z625,Z625⟩,(R (R Z1372 u89 89) u123 123),Z1890,(R Z2670 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,(R Z4021 u42 42),Z845,Z845⟩,Z1494,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3422,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z986,Z4090,Z986,Z986⟩,Z1607,(R Z2351 u42 42)⟩,⟨⟨Z530,Z3756,Z530,Z530⟩,⟨(R Z1187 u56 56),Z4166,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1772,Z2474⟩,⟨⟨(R u70 Z668 70),Z3950,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u70 Z1938 70),(R u120 Z2692 120)⟩⟩,⟨⟨⟨Z164,Z3271,Z164,Z164⟩,⟨Z882,Z4038,Z882,Z882⟩,(R Z1530 u126 126),Z2253⟩,⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1028 u5 5),Z4107,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1635,Z2386⟩,⟨⟨Z558,Z3900,Z558,Z558⟩,(R u57 Z1232 57),Z1812,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z704 7),Z3968,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1408,(R u71 Z1999 71),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3313 u126 126),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z913,Z4055,Z913,Z913⟩,Z1549,Z2269⟩,⟨⟨Z469,Z3582,Z469,Z469⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4125,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨Z580,Z3916,Z580,Z580⟩,Z1322,Z1847,(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,Z1427,(R u120 Z2051 120),(R u119 Z2847 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z791,Z4006,Z791,Z791⟩,(R (R Z1479 u89 89) u125 125),Z2185⟩,⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z952,Z4077,Z952,Z952⟩,Z1578,(R Z2324 u105 105)⟩,⟨⟨Z512,Z3694,Z512,Z512⟩,⟨(R u71 Z1144 71),Z4148,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1744,Z2439⟩,⟨⟨(R u6 Z638 6),Z3938,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1376,(R Z1901 u69 69),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z856,Z4025,Z856,Z856⟩,Z1500,Z2228⟩,⟨⟨Z368,Z3441,Z368,Z368⟩,⟨Z998,Z4094,Z998,Z998⟩,(R Z1613 u160 160),Z2359⟩,⟨⟨Z535,Z3811,Z535,Z535⟩,(R u120 Z1198 120),Z1777,Z2484⟩,⟨⟨(R u70 Z676 70),Z3954,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u70 Z1949 70),(R u54 Z2706 54)⟩⟩,⟨⟨⟨Z190,Z3280,Z190,Z190⟩,⟨Z892,Z4042,Z892,Z892⟩,Z1535,Z2257⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,⟨Z1037,Z4112,Z1037,Z1037⟩,Z1639,Z2390⟩,⟨⟨Z563,Z3904,Z563,Z563⟩,Z1269,(R Z1824 u164 164),(R u54 Z2560 54)⟩,⟨⟨(R u71 Z720 71),Z3974,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R u119 (R u71 Z2004 71) 119),(R u120 (R u119 Z2834 119) 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z924,Z4060,Z924,Z924⟩,Z1555,Z2275⟩,⟨⟨Z477,Z3610,Z477,Z477⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4130 u126 126),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1699,Z2415⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,Z1334,Z1851,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z758,Z3990,Z758,Z758⟩,Z1439,(R u57 Z2078 57),(R u120 (R u119 Z2890 119) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 (R u119 Z2895 119) 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,Z3995,Z771,Z771⟩,(R (R Z1451 u61 61) u157 157),(R u122 Z2155 122)⟩,⟨⟨(R u7 Z286 7),Z3325,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z931,Z4065,Z931,Z931⟩,Z1564,Z2289⟩,⟨⟨Z486,Z3635,Z486,Z486⟩,⟨(R u70 Z1097 70),Z4135,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2421⟩,⟨⟨Z610,Z3925,Z610,Z610⟩,(R (R Z1346 u59 59) u155 155),(R Z1876 u5 5),Z2655⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z804 1),Z4013,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z973 u148 148),Z4082,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1586,Z2331⟩,⟨⟨Z522,Z3742,Z522,Z522⟩,⟨(R u71 Z1153 71),Z4155,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,(R Z2460 u176 176)⟩,⟨⟨(R u6 Z648 6),Z3943,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1381,(R u6 Z1918 6),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u119 Z3257 119),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z868,Z4031,Z868,Z868⟩,Z1510,Z2233⟩,⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,(R Z4100 u126 126),Z1003,Z1003⟩,Z1625,(R Z2379 u126 126)⟩,⟨⟨(R Z551 u140 140),Z3866,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1210,Z1789,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z691 7),Z3960,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1400,(R u7 Z1973 7),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z3298 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z898,Z4048,Z898,Z898⟩,Z1540,Z2262⟩,⟨⟨Z450,Z3545,Z450,Z450⟩,⟨Z1048,(R Z4117 u42 42),Z1048,Z1048⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨Z570,Z3909,Z570,Z570⟩,(R (R Z1294 u58 58) u154 154),Z1833,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z729 71),Z3979,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,(R Z2035 u56 56),(R u120 (R u119 Z2839 119) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 (R Z2911 u118 118) 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z3999,Z778,Z778⟩,Z1457,(R u122 Z2162 122)⟩,⟨⟨(R u7 Z295 7),Z3352,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z939,Z4069,Z939,Z939⟩,Z1569,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z500,Z3645,Z500,Z500⟩,⟨(R u7 Z1116 7),Z4140,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,Z2427⟩,⟨⟨Z618,Z3929,Z618,Z618⟩,(R Z1369 u89 89),Z1884,Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z3172 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z824 65),Z4017,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,Z2214⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3413,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z978,Z4087,Z978,Z978⟩,Z1593,Z2339⟩,⟨⟨Z527,Z3749,Z527,Z527⟩,⟨Z1168,(R Z4160 u126 126),Z1168,Z1168⟩,Z1760,Z2468⟩,⟨⟨(R u70 Z661 70),Z3947,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,(R u54 (R u6 Z1924 6) 54),Z2689⟩⟩,⟨⟨⟨Z161,Z3267,Z161,Z161⟩,⟨Z876,Z4035,Z876,Z876⟩,Z1519,Z2250⟩,⟨⟨(R u1 Z386 1),Z3491,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1022,Z4104,Z1022,Z1022⟩,Z1629,Z2383⟩,⟨⟨Z555,Z3897,Z555,Z555⟩,(R u57 Z1226 57),Z1799,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z700 7),Z3965,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R u71 Z1993 71),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z3308 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z905,(R Z4052 u42 42),Z905,Z905⟩,Z1545,Z2266⟩,⟨⟨Z460,Z3555,Z460,Z460⟩,⟨(R Z1056 u69 69),(R Z4122 u42 42),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1661 u161 161),Z2404⟩,⟨⟨Z577,Z3913,Z577,Z577⟩,(R u122 Z1314 122),Z1842,(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨Z739,Z3983,Z739,Z739⟩,Z1423,(R u120 Z2045 120),(R u119 Z2844 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z4003,Z787,Z787⟩,(R (R Z1476 u89 89) u125 125),Z2179⟩,⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z949,Z4074,Z949,Z949⟩,Z1573,Z2311⟩,⟨⟨Z506,Z3670,Z506,Z506⟩,⟨(R u7 Z1127 7),(R Z4145 u126 126),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1741,Z2434⟩,⟨⟨(R Z627 u69 69),(R Z3935 u126 126),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),Z1892,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3211,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z4022,Z847,Z847⟩,Z1496,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z987,(R Z4091 u42 42),Z987,Z987⟩,(R Z1609 u160 160),(R Z2355 u42 42)⟩,⟨⟨Z532,Z3757,Z532,Z532⟩,⟨Z1191,(R Z4167 u126 126),Z1191,Z1191⟩,Z1773,Z2479⟩,⟨⟨(R u70 Z670 70),Z3951,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u70 Z1940 70),Z2693⟩⟩,⟨⟨⟨Z187,Z3274,Z187,Z187⟩,⟨Z884,Z4039,Z884,Z884⟩,(R Z1532 u126 126),Z2254⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z4108,Z1032,Z1032⟩,Z1636,Z2387⟩,⟨⟨Z559,Z3901,Z559,Z559⟩,(R u57 Z1234 57),(R Z1820 u164 164),Z2541⟩,⟨⟨(R u7 Z706 7),Z3969,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u119 (R u71 Z2000 71) 119),(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z916,Z4056,Z916,Z916⟩,Z1550,Z2271⟩,⟨⟨Z472,Z3585,Z472,Z472⟩,⟨(R u6 Z1069 6),Z4126,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨Z586,(R Z3917 u42 42),Z586,Z586⟩,Z1327,Z1848,(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨Z751,Z3987,Z751,Z751⟩,Z1428,(R u120 Z2054 120),(R u119 Z2849 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R u121 Z2980 121) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z792,Z4009,Z792,Z792⟩,(R (R Z1480 u89 89) u125 125),Z2188⟩,⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z953,Z4078,Z953,Z953⟩,Z1579,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z513,Z3696,Z513,Z513⟩,⟨(R u119 (R u71 Z1146 71) 119),Z4150,(R u119 (R u71 Z1146 71) 119),(R u119 (R u71 Z1146 71) 119)⟩,Z1745,Z2444⟩,⟨⟨(R u6 Z641 6),Z3939,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1377,(R Z1904 u69 69),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3234 u59 59) u61 61) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z858,Z4026,Z858,Z858⟩,Z1502,Z2229⟩,⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z4095,Z999,Z999⟩,Z1619,Z2360⟩,⟨⟨Z537,Z3816,Z537,Z537⟩,Z1200,Z1778,Z2485⟩,⟨⟨(R u70 Z677 70),Z3956,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R Z1952 u118 118),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3283,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z894,Z4043,Z894,Z894⟩,Z1536,Z2258⟩,⟨⟨Z433,Z3519,Z433,Z433⟩,⟨Z1039,(R Z4113 u42 42),Z1039,Z1039⟩,Z1640,Z2392⟩,⟨⟨Z564,Z3905,Z564,Z564⟩,(R Z1290 u154 154),(R Z1825 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),(R Z3975 u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,Z2011,(R u120 (R u119 Z2835 119) 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z925,(R Z4061 u126 126),Z925,Z925⟩,Z1558,Z2276⟩,⟨⟨Z478,Z3611,Z478,Z478⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4131,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1705,Z2416⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1336,Z1852,Z2647⟩,⟨⟨Z760,Z3991,Z760,Z760⟩,Z1440,(R u57 Z2080 57),(R u120 (R u119 Z2891 119) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2902 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z772,Z3996,Z772,Z772⟩,(R (R Z1453 u61 61) u157 157),Z2156⟩,⟨⟨(R u7 Z287 7),Z3327,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z933,(R Z4066 u42 42),Z933,Z933⟩,Z1565,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z490,Z3637,Z490,Z490⟩,⟨(R u70 Z1100 70),Z4137,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2422⟩,⟨⟨Z612,Z3926,Z612,Z612⟩,(R (R Z1347 u59 59) u155 155),Z1880,Z2656⟩⟩,⟨⟨⟨Z35,Z3071,Z35,Z35⟩,⟨(R u1 Z806 1),Z4014,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z975 u148 148),Z4083,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1587,Z2332⟩,⟨⟨Z524,Z3743,Z524,Z524⟩,⟨(R u119 (R u71 Z1155 71) 119),(R Z4156 u126 126),(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,Z1752,(R Z2461 u176 176)⟩,⟨⟨(R u6 Z650 6),Z3944,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1382,(R u6 Z1920 6),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z872,Z4032,Z872,Z872⟩,Z1512,Z2240⟩,⟨⟨(R u1 Z382 1),Z3472,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,Z4101,Z1004,Z1004⟩,Z1626,(R Z2380 u126 126)⟩,⟨⟨(R Z552 u140 140),Z3868,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1220 57),Z1794,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1402,(R u7 Z1976 7),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z3299 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z900,Z4049,Z900,Z900⟩,Z1541,Z2263⟩,⟨⟨Z451,Z3546,Z451,Z451⟩,⟨(R Z1051 u69 69),(R Z4118 u42 42),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z574,Z3910,Z574,Z574⟩,(R (R Z1295 u58 58) u154 154),Z1835,Z2594⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,Z2038,(R u120 (R u119 Z2840 119) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2926 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z781,Z4000,Z781,Z781⟩,Z1462,(R Z2165 u105 105)⟩,⟨⟨(R u7 Z296 7),Z3355,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z942,Z4070,Z942,Z942⟩,Z1570,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z501,Z3651,Z501,Z501⟩,⟨(R u7 Z1118 7),Z4141,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2430⟩,⟨⟨Z619,Z3930,Z619,Z619⟩,(R (R Z1370 u89 89) u123 123),Z1886,Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u54 Z3173 54),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z830 65),Z4018,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3415,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z979,(R Z4088 u126 126),Z979,Z979⟩,Z1595,Z2343⟩,⟨⟨Z528,Z3754,Z528,Z528⟩,⟨Z1174,Z4161,Z1174,Z1174⟩,Z1763,Z2471⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u54 (R u6 Z1925 6) 54),(R u120 Z2690 120)⟩⟩,⟨⟨⟨Z162,Z3268,Z162,Z162⟩,⟨Z878,Z4036,Z878,Z878⟩,Z1528,Z2251⟩,⟨⟨(R Z391 u137 137),Z3495,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1025 u5 5),Z4105,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1633,Z2384⟩,⟨⟨Z556,Z3898,Z556,Z556⟩,(R u57 Z1229 57),Z1803,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z701 7),Z3966,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,(R u119 (R u71 Z1994 71) 119),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3309,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z907,Z4053,Z907,Z907⟩,Z1546,Z2267⟩,⟨⟨Z463,Z3560,Z463,Z463⟩,⟨Z1057,Z4123,Z1057,Z1057⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨Z578,Z3914,Z578,Z578⟩,(R u122 Z1315 122),Z1844,(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨Z745,Z3984,Z745,Z745⟩,Z1424,Z2048,(R u119 Z2845 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,Z4004,Z789,Z789⟩,(R (R Z1477 u89 89) u125 125),Z2181⟩,⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z950,(R Z4075 u126 126),Z950,Z950⟩,Z1575,Z2317⟩,⟨⟨Z507,Z3689,Z507,Z507⟩,⟨(R u71 Z1139 71),Z4146,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1742,Z2435⟩,⟨⟨(R Z628 u69 69),(R Z3936 u126 126),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1374 u89 89) u123 123),Z1895,Z2676⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3221,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z849,Z4023,Z849,Z849⟩,Z1497,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z988,Z4092,Z988,Z988⟩,(R Z1610 u160 160),Z2356⟩,⟨⟨Z533,Z3793,Z533,Z533⟩,Z1194,Z1774,Z2482⟩,⟨⟨(R u70 Z673 70),Z3952,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u70 Z1944 70),Z2697⟩⟩,⟨⟨⟨Z188,Z3276,Z188,Z188⟩,⟨Z886,Z4040,Z886,Z886⟩,(R Z1533 u126 126),Z2255⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3503,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1034,Z4110,Z1034,Z1034⟩,Z1637,Z2388⟩,⟨⟨Z560,Z3902,Z560,Z560⟩,(R u57 Z1235 57),(R Z1821 u164 164),(R u54 Z2542 54)⟩,⟨⟨(R u71 Z714 71),Z3970,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,(R u71 Z2002 71),(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z919,Z4057,Z919,Z919⟩,Z1552,Z2273⟩,⟨⟨Z473,Z3602,Z473,Z473⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4127,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1693,Z2413⟩,⟨⟨Z590,(R Z3918 u42 42),Z590,Z590⟩,Z1328,Z1849,Z2630⟩,⟨⟨Z752,Z3988,Z752,Z752⟩,Z1431,Z2059,(R u119 Z2850 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z795 1),Z4010,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z954,(R Z4079 u42 42),Z954,Z954⟩,Z1581,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z516,Z3701,Z516,Z516⟩,⟨(R u71 Z1148 71),(R Z4151 u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,(R Z2456 u176 176)⟩,⟨⟨(R u6 Z642 6),Z3940,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1378,Z1905,(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3236 u55 55) u59 59) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z860,Z4027,Z860,Z860⟩,Z1505,Z2230⟩,⟨⟨(R u1 Z373 1),Z3445,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z4096,Z1000,Z1000⟩,Z1620,Z2362⟩,⟨⟨Z538,Z3817,Z538,Z538⟩,(R u120 Z1202 120),Z1780,Z2486⟩,⟨⟨(R u70 Z679 70),(R Z3957 u42 42),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,Z1958,(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z3295 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z895,Z4045,Z895,Z895⟩,Z1537,Z2259⟩,⟨⟨(R Z443 u42 42),Z3521,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1041,(R Z4114 u42 42),Z1041,Z1041⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨Z566,Z3906,Z566,Z566⟩,(R (R Z1291 u58 58) u154 154),Z1826,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z723 71),(R Z3976 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,Z2016,(R u120 (R u119 Z2836 119) 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3322,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z926,Z4062,Z926,Z926⟩,Z1561,Z2278⟩,⟨⟨Z480,Z3613,Z480,Z480⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1715 u42 42),Z2418⟩,⟨⟨(R Z602 u5 5),Z3922,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1339,Z1863,Z2649⟩,⟨⟨Z761,Z3992,Z761,Z761⟩,Z1442,(R u57 Z2081 57),(R u120 (R u119 Z2892 119) 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
